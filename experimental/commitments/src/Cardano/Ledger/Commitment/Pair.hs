{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE OverloadedStrings #-}

-- | Two-subtree research format. The transaction trie follows CIP-0178's
-- index and value rules. Its node encodings are local experiment choices.
module Cardano.Ledger.Commitment.Pair
  ( Trie, transactions, txRoot, transactionRoot, proveTx, verifyTx, indexKey
  , Stake, stake, advance, stakeRoot, provePool
  , combine, verifyTxAt, verifyPoolAt
  ) where

import Cardano.Ledger.Commitment (Context (..), Digest, hashBytes, u64)
import qualified Cardano.Ledger.Commitment as C
import Data.Bits ((.&.), (.|.), shiftR)
import qualified Data.ByteString as B
import Data.ByteString (ByteString)
import Data.List (groupBy)
import qualified Data.IntMap.Strict as IM
import Data.Word (Word64)

-- | Canonical CBOR unsigned integer, before nibble expansion.
indexKey :: Word64 -> ByteString
indexKey i
  | i < 24 = B.singleton (fromIntegral i)
  | i < 256 = B.pack [24,fromIntegral i]
  | i < 65536 = B.cons 25 (B.drop 6 $ u64 i)
  | i < 4294967296 = B.cons 26 (B.drop 4 $ u64 i)
  | otherwise = B.cons 27 (u64 i)

key :: Word64 -> ByteString
key = B.concatMap (\w -> B.pack [w `shiftR` 4,w .&. 15]) . indexKey

data Trie = Empty | Node !Digest !ByteString !Children
data Children = Leaf | Extension !ByteString !Trie | Branch !(IM.IntMap Trie)

txRoot :: Trie -> Digest
txRoot Empty = hashBytes "\x80"
txRoot (Node h _ _) = h

hashField :: Digest -> ByteString
hashField h = "\x58\x20" <> h

pathField :: ByteString -> ByteString
pathField p = B.cons (64 + fromIntegral (B.length p)) p

leaf :: ByteString -> ByteString -> ByteString
leaf p tx = B.concat ["\x83\x02",pathField p,hashField tx]

-- Canonical unsigned integer keys are prefix-free and sort by index. At
-- most 18 nibbles remain at any level. Consecutive equal digits share a child.
transactions :: [ByteString] -> Trie
transactions = build . zipWith (\i tx -> (key i,tx)) [0..]
  where
    node bytes = Node (hashBytes bytes) bytes
    build [] = Empty
    build [(p,tx)]
      | B.length tx == 32 = node (leaf p tx) Leaf
      | otherwise = error "expected 32-byte transaction ID"
    build entries@((first,_):_)
      | B.null common =
          let digit = fromIntegral . B.head . fst
              groups = groupBy (\a b -> digit a == digit b) entries
              kids = IM.fromDistinctAscList [(digit (head g),build (strip 1 g)) | g <- groups]
              field i = maybe "\xf6" (hashField . txRoot) (IM.lookup i kids)
           in node (B.concat ("\x82\x00\x90" : map field [0..15])) (Branch kids)
      | otherwise =
          let child = build (strip (B.length common) entries)
           in node (B.concat ["\x83\x01",pathField common,hashField (txRoot child)]) (Extension common child)
      where
        common = B.take (prefix 0) first
        final = fst (last entries)
        prefix i
          | i < min (B.length first) (B.length final), B.index first i == B.index final i = prefix (i+1)
          | otherwise = i
    strip n = map (\(p,v) -> (B.drop n p,v))

-- | Hash consecutive transaction IDs in order. A prefix of canonical unsigned
-- CBOR keys covers a contiguous range of indices. Track its bounds instead of
-- allocating a key and a list cell for each digit of every transaction.
transactionRoot :: [ByteString] -> Digest
transactionRoot [] = txRoot Empty
-- A singleton is the leaf at index zero with both key nibbles intact.
-- Share the encoded path and length fields, never the transaction ID.
transactionRoot [tx]
  | B.length tx /= 32 = error "expected 32-byte transaction ID"
  | otherwise = hashBytes (singlePrefix <> tx)
  where singlePrefix = B.concat ["\x83\x02",pathField (key 0),"\x58\x20"]
transactionRoot ids = case build 0 0 (fromIntegral (length ids) - 1) ids of
  (root,[]) -> root
  _ -> error "unconsumed transaction IDs"
  where
    padding 0 xs = xs
    padding n xs = B.replicate n 246 : xs

    tip tx
      | B.length tx /= 32 = error "expected 32-byte transaction ID"
      | otherwise = hashBytes ("\x83\x02\x40\x58\x20" <> tx)

    build !depth !lo !hi input
      | lo == hi = case input of
          tx:rest
            | B.length tx /= 32 -> error "expected 32-byte transaction ID"
            | depth == digits lo -> (tip tx,rest)
            | otherwise -> (hashBytes (leaf (B.drop depth (key lo)) tx),rest)
          [] -> error "missing transaction ID"
      | otherwise =
          let (!parts,remaining)
                | next + 1 == digits hi =
                    let start = nibble lo next
                        (children,rest) = leaves start (nibble hi next) input
                     in (padding start children,rest)
                | otherwise = fields 0 lo input
              branch = hashBytes (B.concat ("\x82\x00\x90" : parts))
              path = B.take (next-depth) (B.drop depth (key lo))
              root | next == depth = branch
                   | otherwise = hashBytes (B.concat ["\x83\x01",pathField path,"\x58\x20",branch])
           in (root,remaining)
      where
        -- Skip the common path until a child boundary falls inside [lo,hi].
        next = split depth
        split d | lastIndex lo d >= hi = split (d+1)
                | otherwise = d
        -- CBOR key widths never decrease. If even the last key ends
        -- here, all remaining children are consecutive leaves.
        leaves !i !end xs
          | i > end = (padding (16-i) [],xs)
          | tx:rest <- xs =
              let (more,remaining) = leaves (i+1) end rest
               in ("\x58\x20" : tip tx : more,remaining)
          | otherwise = error "missing transaction ID"

        fields !i !start txs =
          let d = nibble start next
              end = min hi (lastIndex start next)
              (!child,rest) = build (next+1) start end txs
              (more,remaining)
                | end == hi = (padding (15-d) [],rest)
                | otherwise = fields (d+1) (end+1) rest
              fields' = "\x58\x20" : child : more
           in (padding (d-i) fields',remaining)

-- The two nibbles of the first byte identify a small integer or its
-- payload width. Each following digit fixes four more high bits.
digits :: Word64 -> Int
digits i
  | i < 24 = 2
  | i < 256 = 4
  | i < 65536 = 6
  | i < 4294967296 = 10
  | otherwise = 18

nibble :: Word64 -> Int -> Int
nibble i 0 = if i < 16 then 0 else 1
nibble i 1
  | i < 24 = fromIntegral i .&. 15
  | otherwise = fromIntegral (B.head (indexKey i)) .&. 15
nibble i depth = fromIntegral (i `shiftR` (4 * (digits i - depth - 1))) .&. 15

-- Inclusive ends avoid wrapping around at the widest CBOR integer.
lastIndex :: Word64 -> Int -> Word64
lastIndex i 0 = if i < 16 then 15 else maxBound
lastIndex i depth = i .|. (maxBound `shiftR` (64 - 4 * (digits i - depth - 1)))

-- | Root-to-leaf CBOR nodes. The proof includes the leaf transaction ID.
proveTx :: Trie -> Word64 -> Maybe [ByteString]
proveTx trie i = walk (key i) trie
  where
    walk _ Empty = Nothing
    walk k (Node _ bytes kids) = (bytes:) <$> case kids of
      Leaf -> if pathField k `B.isPrefixOf` B.drop 2 bytes then Just [] else Nothing
      Extension p next -> B.stripPrefix p k >>= flip walk next
      Branch children -> do
        (w,rest) <- B.uncons k
        IM.lookup (fromIntegral w) children >>= walk rest

-- Accept exactly 16 fields. Require at least two children on a branch.
branchChild :: Int -> ByteString -> Maybe Digest
branchChild wanted = go 0 0 Nothing
  where
    go :: Int -> Int -> Maybe Digest -> ByteString -> Maybe Digest
    go 16 n found rest | n >= 2 && B.null rest = found
                       | otherwise = Nothing
    go j n found rest
      | Just more <- B.stripPrefix "\xf6" rest = go (j+1) n found more
      | Just bytes <- B.stripPrefix "\x58\x20" rest, B.length bytes >= 32 =
          let (h,more) = B.splitAt 32 bytes
           in go (j+1) (n+1) (if j == wanted then Just h else found) more
      | otherwise = Nothing

verifyTx :: Digest -> Word64 -> ByteString -> [ByteString] -> Bool
verifyTx expected i tx = walk expected (key i) False
  where
    walk _ _ _ [] = False
    walk h k afterExt (b:rest)
      | B.length tx /= 32 || B.length b > 547 || hashBytes b /= h = False
      | Just fields <- B.stripPrefix "\x82\x00\x90" b
      , Just (w,ks) <- B.uncons k
      , Just next <- branchChild (fromIntegral w) fields = walk next ks False rest
      | afterExt = False
      | Just ext <- B.stripPrefix "\x83\x01" b
      , Just (width,body) <- B.uncons ext
      , let n = fromIntegral width - 64
      , n > 0, n < B.length k
      , Just suffix <- B.stripPrefix (B.take n k <> "\x58\x20") body
      , B.length suffix == 32 = walk suffix (B.drop n k) True rest
      | otherwise = null rest && b == leaf k tx

-- | Keep this value with the corresponding ledger version. On a fork
-- restore the common ancestor's cache before applying the competing branch.
data Stake = Stake !Word64 !C.Rows

stake :: Word64 -> (Word64,[(ByteString,Word64)]) -> Stake
stake epoch = Stake epoch . uncurry C.pools

advance :: Stake -> Word64 -> (Word64,[(ByteString,Word64)]) -> Stake
advance cached@(Stake epoch _) next weights
  | epoch == next = cached
  | next > epoch = stake next weights
  | otherwise = error "restore the ancestor stake cache before rollback"

stakeRoot :: Stake -> Digest
stakeRoot (Stake _ rows) = C.rowsRoot rows

provePool :: Stake -> Word64 -> Maybe ByteString
provePool (Stake _ rows) = C.opening rows

combine :: Context -> Digest -> Digest -> Digest
combine (Context magic slot epoch) tx pools
  | B.length tx == 32 && B.length pools == 32 =
      hashBytes $ B.concat ["\x00","cardano-commitments/v1",u64 magic,u64 slot,u64 epoch,
                            "\x01",tx,"\x02",pools]
  | otherwise = error "expected transaction and pool roots"

verifyTxAt :: Digest -> Context -> Digest -> Word64 -> ByteString -> [ByteString] -> Bool
verifyTxAt top ctx pools i tx nodes = case nodes of
  [] -> False
  b:_ -> B.length pools == 32 && B.length b <= 547 &&
    combine ctx (hashBytes b) pools == top && verifyTx (hashBytes b) i tx nodes

verifyPoolAt :: Digest -> Context -> Digest -> Word64 -> Word64 -> ByteString -> ByteString -> Bool
verifyPoolAt top ctx tx total i row p =
  B.length tx == 32 && B.length row == 36 &&
  case C.deriveRow total i row p of
    Just r -> combine ctx tx r == top
    Nothing -> False
