{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE TypeApplications #-}

-- | A research format for offline comparisons. No block codec or ledger rule
-- depends on this module. The caller supplies the network and the active epoch.
module Cardano.Ledger.Commitment
  ( Digest, hashBytes, u64, Context (..), combine
  , Rows, transactions, pools, rowsRoot, opening, verifyRow
  , UTxO, empty, apply, insertBatch, count, root, bucketProof, verifyOutput, writeIndex
  ) where

import Cardano.Crypto.Hash (Blake2b_256, hashToBytes, hashWith)
import Control.Monad (guard)
import Data.Bits (shiftR, testBit)
import qualified Data.ByteString as B
import Data.ByteString (ByteString)
import qualified Data.ByteString.Short as S
import Data.List (foldl')
import qualified Data.Map.Strict as M
import Data.Word (Word64, Word8)
import System.IO (Handle)

type Digest = ByteString

hashBytes :: ByteString -> Digest
hashBytes = hashToBytes . hashWith @Blake2b_256 id

u64 :: Word64 -> ByteString
u64 w = B.pack [fromIntegral (w `shiftR` i) | i <- [56,48..0]]

tag :: Word8 -> [ByteString] -> Digest
tag t xs = hashBytes $ B.concat (B.singleton t : xs)

-- | Network magic, slot and active epoch.
data Context = Context !Word64 !Word64 !Word64 deriving (Show, Eq)

combine :: Context -> Digest -> Digest -> Digest -> Digest
combine (Context network slot epoch) tx ledger stake
  | all ((== 32) . B.length) [tx,ledger,stake] =
      tag 0 [ "cardano-commitments/v0", u64 network, u64 slot, u64 epoch, tx, ledger, stake ]
  | otherwise = error "expected three 32-byte commitments"

-- An odd node advances unchanged. The count, ordinal and tree type are bound
-- independently so that no proof can be transplanted into another position.
data Rows = Rows !Word8 !Word64 !Word64 ![[Digest]] !Digest

rowsRoot :: Rows -> Digest
rowsRoot (Rows _ _ _ _ r) = r

transactions :: [ByteString] -> Rows
transactions = rows 1 0

-- | Input must be in strict pool ID order. The denominator is taken from
-- the same ledger distribution as the individual weights.
pools :: Word64 -> [(ByteString, Word64)] -> Rows
pools total entries
  | total == 0 || sum (map (toInteger . snd) entries) /= toInteger total =
      error "inconsistent active stake"
  | not (and $ zipWith (<) ids (drop 1 ids)) = error "unordered or repeated pool"
  | otherwise = rows 4 total [k <> u64 v | (k,v) <- entries]
  where ids = map fst entries

rows :: Word8 -> Word64 -> [ByteString] -> Rows
rows t total xs = Rows t n total levels r
  where
    n = fromIntegral (length xs)
    levels = grow (zipWith (leaf t) [0..] xs)
    grow [] = []
    grow [x] = [[x]]
    grow ys = ys : grow (pair ys)
    pair (a:b:rest) = tag (t+1) [a,b] : pair rest
    pair rest = rest
    top = if null xs then B.empty else head (last levels)
    r = tag (t+2) [u64 n,u64 total,top]

leaf :: Word8 -> Word64 -> ByteString -> Digest
leaf t i b
  | validRow t b = tag t [u64 i,b]
  | otherwise = error "invalid row width"

validRow :: Word8 -> ByteString -> Bool
validRow t b = (t == 1 && B.length b == 32) || (t == 4 && B.length b == 36)

-- | Encoded proof, excluding the claimed row. The sibling list is bottom-up.
opening :: Rows -> Word64 -> Maybe ByteString
opening (Rows t n total levels _) i = do
  guard (i < n)
  pure $ B.concat (B.singleton t : u64 n : u64 total : u64 i : go i levels)
  where
    go _ [] = []
    go j (ys:yss) = take 1 (drop (fromIntegral (if even j then j+1 else j-1)) ys)
                       ++ go (j `div` 2) yss

read64 :: ByteString -> Word64
read64 = B.foldl' (\a b -> a * 256 + fromIntegral b) 0

verifyRow :: Digest -> Word64 -> Word64 -> ByteString -> ByteString -> Bool
verifyRow expected total i value proof =
  B.length proof >= 25 && validRow t value && (t /= 1 || total == 0)
  && field 9 == total && field 17 == i && i < n
  && check n i (leaf t i value) (B.drop 25 proof)
  where
    t = B.head proof
    field j = read64 (B.take 8 (B.drop j proof))
    n = field 1
    check 1 _ h rest = B.null rest && tag (t+2) [u64 n,u64 total,h] == expected
    check width j h rest
      | even j && j == width - 1 = next h rest
      | B.length rest < 32 = False
      | otherwise = next (tag (t+1) (if even j then [h,s] else [s,h])) more
      where
        (s,more) = B.splitAt 32 rest
        next = check (width `div` 2 + width `mod` 2) (j `div` 2)

-- Persistent tree with shared empty paths. A flat bucket of sorted fixed-width
-- records costs less heap than keeping a Haskell object per live output.
data UTxO = Node !S.ShortByteString !Int !UTxO !UTxO | Bucket !S.ShortByteString !S.ShortByteString

depth, recordSize :: Int
depth = 18
recordSize = 34 + 32

root :: UTxO -> Digest
root (Node h _ _ _) = S.fromShort h
root (Bucket h _) = S.fromShort h

count :: UTxO -> Int
count (Node _ n _ _) = n
count (Bucket _ b) = S.length b `div` recordSize

branch :: UTxO -> UTxO -> UTxO
branch l r = Node (S.toShort $ tag 9 [root l,root r]) (count l + count r) l r

bucket :: ByteString -> UTxO
bucket b = Bucket (S.toShort $ tag 8 [b]) (S.toShort b)

empty :: UTxO
empty = iterate (\x -> branch x x) (bucket B.empty) !! depth

right :: Int -> ByteString -> Bool
right d k = testBit (B.index k (d `div` 8)) (7 - d `mod` 8)

records :: ByteString -> [ByteString]
records b | B.null b = []
          | otherwise = let (a,r) = B.splitAt recordSize b in a : records r

-- | Net block changes. A reference input must never appear as a deletion.
-- Sorting by key makes each touched branch rebuild only once per batch.
apply :: UTxO -> M.Map ByteString (Maybe ByteString) -> Either String UTxO
apply initial = applySorted initial . M.toAscList

-- | The snapshot reader already yields ordered keys. Avoid constructing
-- another map of the entire batch just to recover its ascending list.
insertBatch :: UTxO -> [(ByteString, ByteString)] -> Either String UTxO
insertBatch initial entries
  | and (zipWith (<) keys (drop 1 keys)) = applySorted initial [(k,Just v) | (k,v) <- entries]
  | otherwise = Left "unsorted or repeated output"
  where keys = map fst entries

-- Return the unconsumed suffix instead of copying a list at every level.
-- The prefix interval for a node ends just before its upper bound.
applySorted :: UTxO -> [(ByteString, Maybe ByteString)] -> Either String UTxO
applySorted initial changes
  | any ((/= 34) . B.length . fst) changes = Left "expected a 34-byte TxIn"
  | otherwise = fst <$> go (2 ^ depth) (2 ^ depth) initial changes
  where
    prefix :: ByteString -> Int
    prefix k = (fromIntegral (B.index k 0) * 65536 + fromIntegral (B.index k 1) * 256
              + fromIntegral (B.index k 2)) `shiftR` (24 - depth)
    go _ _ node [] = Right (node,[])
    go _ hi node xs@((k,_):_) | prefix k >= hi = Right (node,xs)
    go width hi (Node _ _ l r) xs = do
      let half = width `div` 2
      (!l',rs) <- go half (hi-half) l xs
      (!r',rest) <- go half hi r rs
      let !node = branch l' r'
      pure (node,rest)
    go _ hi (Bucket _ old) xs = do
      let (here,rest) = span ((< hi) . prefix . fst) xs
      updated <- patch (S.fromShort old) here
      let !node = bucket updated
      pure (node,rest)

-- Keys have fixed width and both streams are strictly ascending. Find the
-- next edit in the unconsumed suffix and copy each untouched span once.
patch :: ByteString -> [(ByteString, Maybe ByteString)] -> Either String ByteString
patch old edits = B.concat <$> go 0 edits
  where
    end = B.length old `div` recordSize
    keyAt i = B.take 34 (B.drop (i * recordSize) old)
    lowerBound k !lo !hi
      | lo == hi = lo
      | keyAt mid < k = lowerBound k (mid+1) hi
      | otherwise = lowerBound k lo mid
      where mid = lo + (hi-lo) `div` 2
    go !pos [] = Right [B.drop (pos * recordSize) old]
    go !pos ((k,v):rest) =
      let i = lowerBound k pos end
          found = i < end && keyAt i == k
          prior = B.take ((i-pos) * recordSize) (B.drop (pos * recordSize) old)
          copy xs = if i == pos then xs else prior : xs
       in case v of
            Nothing | found -> copy <$> go (i+1) rest
                    | otherwise -> Left "deleting unknown output"
            Just b | found -> Left "inserting existing output"
                   | otherwise -> do
                       let !h = tag 7 [b]
                       more <- go i rest
                       pure $ copy (k : h : more)

-- | A bucket proof carries the other records in its bucket plus sibling
-- hashes. Output values themselves remain in the ledger database.
bucketProof :: UTxO -> ByteString -> Maybe ByteString
bucketProof tree k = guard (B.length k == 34) >> go 0 tree []
  where
    go d (Node _ _ l r) hs
      | right d k = go (d+1) r (root l : hs)
      | otherwise = go (d+1) l (root r : hs)
    go _ (Bucket _ b) hs = do
      let raw = S.fromShort b
      guard (any ((== k) . B.take 34) (records raw))
      pure (B.concat (hs ++ [raw]))

verifyOutput :: Digest -> ByteString -> ByteString -> ByteString -> Bool
verifyOutput expected k v p =
  B.length k == 34 && B.length path == 32 * depth
  && B.length body `mod` recordSize == 0
  && (k <> tag 7 [v]) `elem` records body
  && foldl' step (tag 8 [body]) [0..depth-1] == expected
  where
    (path,body) = B.splitAt (32*depth) p
    step h i = let s = B.take 32 (B.drop (32*i) path)
                in tag 9 (if right (depth-1-i) k then [s,h] else [h,s])

-- | Rebuildable index export for measuring the serialized storage cost.
-- The ledger keeps the original outputs. A reader can recreate all branches.
writeIndex :: Handle -> UTxO -> IO ()
writeIndex h (Node _ _ l r) = writeIndex h l >> writeIndex h r
writeIndex h (Bucket _ b) = B.hPut h (S.fromShort b)
