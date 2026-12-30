{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE TypeApplications #-}

module Cardano.Ledger.Commitment
  ( Digest, hashBytes, u64, Context (..)
  , PoolAccumulator, startPools, poolCount, addPool, addPoolShort, finishPools, finishLedgerPools, poolRoot
  , Rows, pools, rowsRoot, opening, verifyRow, deriveRow
  ) where

import Cardano.Crypto.Hash (Blake2b_256)
import qualified Cardano.Crypto.Hash as Crypto
import Control.Monad (guard)
import Data.Bits (shiftR)
import qualified Data.ByteString as B
import Data.ByteString (ByteString)
import qualified Data.ByteString.Short as S
import Data.List (foldl')
import Data.Proxy (Proxy (..))
import Data.Word (Word64, Word8)
import GHC.Generics (Generic)
import NoThunks.Class (NoThunks)

type Digest = ByteString

-- The commitment format already uses raw digest bytes. Avoid converting
-- every intermediate through a typed ledger hash and back.
hashBytes :: ByteString -> Digest
hashBytes = Crypto.digest (Proxy @Blake2b_256)

-- Fill one buffer directly. Packing lists of octets dominates allocation
-- when the ledger streams thousands of pool weights through the same code.
fixedBytes :: Int -> (Int -> Word8) -> ByteString
fixedBytes size at = fst (B.unfoldrN size step 0)
  where
    step i = Just (at i, i + 1)
{-# INLINE fixedBytes #-}

wordByte :: Word64 -> Int -> Word8
wordByte w i = fromIntegral (w `shiftR` (8 * (7 - i)))
{-# INLINE wordByte #-}

u64 :: Word64 -> ByteString
u64 w = fixedBytes 8 (wordByte w)

tag :: Word8 -> [ByteString] -> Digest
tag t xs = hashBytes $ B.concat (B.singleton t : xs)

-- | Network magic, slot and active epoch.
data Context = Context !Word64 !Word64 !Word64 deriving (Show, Eq)

-- An odd node advances unchanged. The count, ordinal and tree type are bound
-- independently so that no proof can be transplanted into another position.
data Rows = Rows !Word8 !Word64 !Word64 ![ByteString] !Digest

rowsRoot :: Rows -> Digest
rowsRoot (Rows _ _ _ _ r) = r

-- | Strict pool ID order. Commit to lovelace, never a division sentinel.
pools :: Word64 -> [(ByteString, Word64)] -> Rows
pools total entries
  | sum (map (toInteger . snd) entries) /= toInteger total =
      error "inconsistent active stake"
  | not (and $ zipWith (<) ids (drop 1 ids)) = error "unordered or repeated pool"
  | otherwise = rows 4 total [k <> u64 v | (k,v) <- entries]
  where ids = map fst entries

-- | Strict prefix of one ordered pool distribution. There is one digest per
-- set bit of the count, smallest subtree first. No earlier pool map or path
-- is reachable from the accumulator.
-- Rollback history retains one prefix per block. A small pinned key or
-- digest can keep an entire allocation block live after the batch ends.
data PoolAccumulator = PoolAccumulator !Word64 !Word64 !S.ShortByteString !Peaks
  deriving (Show, Generic)
data Peaks = End | Peak !S.ShortByteString !Peaks deriving (Show, Generic)

instance NoThunks PoolAccumulator
instance NoThunks Peaks

startPools :: PoolAccumulator
startPools = PoolAccumulator 0 0 S.empty End

poolCount :: PoolAccumulator -> Word64
poolCount (PoolAccumulator n _ _ _) = n

addPool :: PoolAccumulator -> (ByteString, Word64) -> PoolAccumulator
addPool acc (key,weight)
  | B.length key /= 28 = error "invalid pool key width"
  | otherwise = addPoolShort acc (S.toShort key) weight

-- | Accept a compact ledger key without a round trip through ByteString.
addPoolShort :: PoolAccumulator -> S.ShortByteString -> Word64 -> PoolAccumulator
addPoolShort (PoolAccumulator n subtotal previous peaks) compactKey weight
  | S.length compactKey /= 28 = error "invalid pool key width"
  | compactKey <= previous = error "unordered or repeated pool"
  | maxBound - subtotal < weight = error "active stake overflow"
  | n == maxBound = error "pool count overflow"
  | otherwise = PoolAccumulator (n + 1) (subtotal + weight) compactKey (carry n digest peaks)
  where
    -- tag (1), ordinal (8), pool ID (28), lovelace (8)
    digest = poolDigest (fixedBytes 45 byte)
    byte 0 = 4
    byte i
      | i < 9 = wordByte n (i - 1)
      | i < 37 = S.index compactKey (i - 9)
      | otherwise = wordByte weight (i - 37)
    carry !i !rhs stack
      | even i = Peak rhs stack
      | Peak left rest <- stack = carry (i `div` 2) (mergePools left rhs) rest
      | otherwise = error "missing pool subtree"

poolDigest :: ByteString -> S.ShortByteString
poolDigest = S.toShort . hashBytes

-- Both children are already compact. Read them in place instead of
-- expanding two short byte strings and then concatenating a third.
mergePools :: S.ShortByteString -> S.ShortByteString -> S.ShortByteString
mergePools left rhs = poolDigest (fixedBytes 65 byte)
  where
    byte 0 = 5
    byte i
      | i <= 32 = S.index left (i - 1)
      | otherwise = S.index rhs (i - 33)

-- | Odd subtrees advance without a hash until they have a left sibling.
finishPools :: Word64 -> PoolAccumulator -> Maybe Digest
finishPools total (PoolAccumulator n subtotal _ peaks)
  | subtotal /= total = Nothing
  | n == 0 = Just $! tag 6 [u64 0, u64 0]
  | Peak rhs rest <- peaks = Just $! tag 6 [u64 n, u64 total, S.fromShort (join rhs rest)]
  | otherwise = Nothing
  where
    join !rhs End = rhs
    join !rhs (Peak left rest) = join (mergePools left rhs) rest

-- | The ledger uses a nonzero denominator even when there is no active
-- stake. One real lovelace is distinguishable from that sentinel only
-- after folding the complete distribution.
finishLedgerPools :: Word64 -> PoolAccumulator -> Maybe Digest
finishLedgerPools denominator acc@(PoolAccumulator _ subtotal _ _)
  | denominator == max 1 subtotal = finishPools subtotal acc
  | otherwise = Nothing

-- | Same digest as rowsRoot . pools total, without building a proof tree.
poolRoot :: Word64 -> [(ByteString, Word64)] -> Digest
poolRoot total entries =
  case finishPools total (foldl' addPool startPools entries) of
    Nothing -> error "inconsistent active stake"
    Just digest -> digest

rows :: Word8 -> Word64 -> [ByteString] -> Rows
rows t total xs = Rows t n total levels r
  where
    n = fromIntegral (length xs)
    -- Each level is a packed sequence of digests. A proof can read one
    -- sibling per level without walking or retaining a list of leaf objects.
    levels = grow (B.concat (zipWith (leaf t) [0..] xs))
    grow level
      | B.length level <= 32 = [level]
      | otherwise = level : grow (B.concat $ pair level)
    pair level
      | B.length level <= 32 = [level]
      | otherwise = tag (t+1) [B.take 64 level] : pair (B.drop 64 level)
    top = last levels
    r = tag (t+2) [u64 n,u64 total,top]

leaf :: Word8 -> Word64 -> ByteString -> Digest
leaf t i b
  | validRow t b = tag t [u64 i,b]
  | otherwise = error "invalid row width"

validRow :: Word8 -> ByteString -> Bool
validRow t b = t == 4 && B.length b == 36

-- | Encoded proof, excluding the claimed row. The sibling list is bottom-up.
opening :: Rows -> Word64 -> Maybe ByteString
opening (Rows t n total levels _) i = do
  guard (i < n)
  pure $ B.concat (B.singleton t : u64 n : u64 total : u64 i : go i levels)
  where
    go _ [] = []
    go j (level:rest) =
      let sibling = if even j then j+1 else j-1
          offset = fromIntegral sibling * 32
       in B.take 32 (B.drop offset level) : go (j `div` 2) rest

read64 :: ByteString -> Word64
read64 = B.foldl' (\a b -> a * 256 + fromIntegral b) 0

verifyRow :: Digest -> Word64 -> Word64 -> ByteString -> ByteString -> Bool
verifyRow expected total i value proof = deriveRow total i value proof == Just expected

-- | Compute the authenticated child candidate for a proof ending at a
-- larger commitment. The caller must still check that commitment.
deriveRow :: Word64 -> Word64 -> ByteString -> ByteString -> Maybe Digest
deriveRow total i value proof = do
  guard (B.length proof >= 25 && validRow t value)
  guard (read64 (B.drop 28 value) <= total)
  guard (field 9 == total && field 17 == i && i < n)
  check n i (leaf t i value) (B.drop 25 proof)
  where
    t = B.head proof
    field j = read64 (B.take 8 (B.drop j proof))
    n = field 1
    check 1 _ h rest = guard (B.null rest) >> pure (tag (t+2) [u64 n,u64 total,h])
    check width j h rest
      | even j && j == width - 1 = next h rest
      | B.length rest < 32 = Nothing
      | otherwise = next (tag (t+1) (if even j then [h,s] else [s,h])) more
      where
        (s,more) = B.splitAt 32 rest
        next = check (width `div` 2 + width `mod` 2) (j `div` 2)
