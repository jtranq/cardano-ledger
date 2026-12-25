{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE TypeApplications #-}

-- | A research format for offline comparisons. No block codec or ledger rule
-- depends on this module. The caller supplies the network and the active epoch.
module Cardano.Ledger.Commitment
  ( Digest, hashBytes, u64, Context (..), combine
  , PoolAccumulator, startPools, poolCount, addPool, finishPools, poolRoot
  , Rows, transactions, pools, rowsRoot, opening, verifyRow, deriveRow
  , UTxO, empty, apply, insertBatch, count, root, bucketProof, verifyOutput, writeIndex
  , FileIndex, emptyFile, fileRoot, fileCount, applyFile, insertFileBatch, fileProof, stageFile, flushFile
  , stageMeasured, fileOffsets, restoreFile, compactFile
  , Copy, startCopy, copyStep, copyReady, finishCopy
  ) where

import Cardano.Crypto.Hash (Blake2b_256, hashToBytes, hashToBytesShort, hashWith)
import Control.Applicative ((<|>))
import Control.Monad (guard, unless)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Except (ExceptT, except, runExceptT, throwE)
import Data.Bits (shiftR, testBit)
import qualified Data.ByteString as B
import Data.ByteString (ByteString)
import qualified Data.ByteString.Builder as Build
import qualified Data.ByteString.Lazy as BL
import qualified Data.ByteString.Short as S
import Data.Functor.Identity (Identity, runIdentity)
import Data.IORef (modifyIORef', newIORef, readIORef)
import Data.List (foldl')
import qualified Data.Map.Strict as M
import Data.Word (Word64, Word8)
import GHC.Generics (Generic)
import NoThunks.Class (NoThunks)
import System.IO (Handle, SeekMode (AbsoluteSeek, SeekFromEnd), hFlush, hSeek, hTell)

type Digest = ByteString

hashBytes :: ByteString -> Digest
hashBytes = hashToBytes . hashWith @Blake2b_256 id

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

combine :: Context -> Digest -> Digest -> Digest -> Digest
combine (Context network slot epoch) tx ledger stake
  | all ((== 32) . B.length) [tx,ledger,stake] =
      tag 0 [ "cardano-commitments/v0", u64 network, u64 slot, u64 epoch, tx, ledger, stake ]
  | otherwise = error "expected three 32-byte commitments"

-- An odd node advances unchanged. The count, ordinal and tree type are bound
-- independently so that no proof can be transplanted into another position.
data Rows = Rows !Word8 !Word64 !Word64 ![ByteString] !Digest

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
addPool (PoolAccumulator n subtotal previous peaks) (key, weight)
  | B.length key /= 28 = error "invalid pool key width"
  | compactKey <= previous = error "unordered or repeated pool"
  | maxBound - subtotal < weight = error "active stake overflow"
  | n == maxBound = error "pool count overflow"
  | otherwise = PoolAccumulator (n + 1) (subtotal + weight) compactKey (carry n digest peaks)
  where
    compactKey = S.toShort key
    -- tag (1), ordinal (8), pool ID (28), lovelace (8)
    digest = poolDigest (fixedBytes 45 byte)
    byte 0 = 4
    byte i
      | i < 9 = wordByte n (i - 1)
      | i < 37 = B.index key (i - 9)
      | otherwise = wordByte weight (i - 37)
    carry !i !rhs stack
      | even i = Peak rhs stack
      | Peak left rest <- stack = carry (i `div` 2) (mergePools left rhs) rest
      | otherwise = error "missing pool subtree"

poolDigest :: ByteString -> S.ShortByteString
poolDigest = hashToBytesShort . hashWith @Blake2b_256 id

-- Both children are already compact. Read them in place instead of
-- expanding two short byte strings and then concatenating a third.
mergePools :: S.ShortByteString -> S.ShortByteString -> S.ShortByteString
mergePools left right = poolDigest (fixedBytes 65 byte)
  where
    byte 0 = 5
    byte i
      | i <= 32 = S.index left (i - 1)
      | otherwise = S.index right (i - 33)

-- | Odd subtrees advance without a hash until they have a left sibling.
finishPools :: Word64 -> PoolAccumulator -> Maybe Digest
finishPools total (PoolAccumulator n subtotal _ peaks)
  | total == 0 || subtotal /= total = Nothing
  | Peak rhs rest <- peaks = Just $! tag 6 [u64 n, u64 total, S.fromShort (join rhs rest)]
  | otherwise = Nothing
  where
    join !rhs End = rhs
    join !rhs (Peak left rest) = join (mergePools left rhs) rest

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
validRow t b = (t == 1 && B.length b == 32) || (t == 4 && B.length b == 36)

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
  guard (B.length proof >= 25 && validRow t value && (t /= 1 || total == 0))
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

-- Persistent tree with shared empty paths. A flat bucket of sorted fixed-width
-- records costs less heap than keeping a Haskell object per live output.
data Tree a
  = Node !S.ShortByteString !Int !(Tree a) !(Tree a)
  | Bucket !S.ShortByteString !Int !a

type UTxO = Tree S.ShortByteString

depth, recordSize :: Int
depth = 18
recordSize = 34 + 32

root :: Tree a -> Digest
root (Node h _ _ _) = S.fromShort h
root (Bucket h _ _) = S.fromShort h

count :: Tree a -> Int
count (Node _ n _ _) = n
count (Bucket _ n _) = n

compactTag :: Word8 -> [ByteString] -> S.ShortByteString
compactTag t xs = hashToBytesShort $ hashWith @Blake2b_256 id $ B.concat (B.singleton t : xs)

branch :: Tree a -> Tree a -> Tree a
branch l r = Node (compactTag 9 [root l,root r]) (count l + count r) l r

emptyTree :: a -> Tree a
emptyTree payload = iterate (\x -> branch x x) leaf0 !! depth
  where leaf0 = Bucket (compactTag 8 []) 0 payload

empty :: UTxO
empty = emptyTree S.empty

data Store m a = Store
  { load :: Digest -> Int -> a -> m ByteString
  , save :: ByteString -> m a
  }

memory :: Store Identity S.ShortByteString
memory = Store (\_ _ -> pure . S.fromShort) (pure . S.toShort)

-- | A single-writer scratch index. The caller keeps the binary read/write
-- handle open for the lifetime of all versions. Offsets are process-local.
data FileIndex = FileIndex !Handle !(Tree Location) !(Maybe (Tree Location))
data Location = Offset !Integer | Pending !S.ShortByteString

emptyFile :: Handle -> FileIndex
emptyFile h = FileIndex h (emptyTree (Offset 0)) Nothing

fileRoot :: FileIndex -> Digest
fileRoot (FileIndex _ tree _) = root tree

fileCount :: FileIndex -> Int
fileCount (FileIndex _ tree _) = count tree

-- Append complete buckets to preserve older roots across rollback. Never
-- accept a short read or a modified bucket as input to a new commitment.
onDisk :: Handle -> Store IO Location
onDisk h = Store fetch append
  where
    fetch _ 0 _ = pure B.empty
    fetch _ _ (Pending b) = pure $ S.fromShort b
    fetch expected n (Offset offset) = do
      hSeek h AbsoluteSeek offset
      let len = n * recordSize
      bytes <- B.hGet h len
      unless (B.length bytes == len && tag 8 [bytes] == expected) $
        fail "invalid UTxO bucket on disk"
      pure bytes
    append bytes = do
      hSeek h SeekFromEnd 0
      offset <- hTell h
      B.hPut h bytes
      pure (Offset offset)

-- | Keep changed buckets in memory until the caller flushes. The root and
-- proofs include each change immediately. The old tree shares unchanged paths.
stageFile :: FileIndex -> M.Map ByteString (Maybe ByteString) -> IO (Either String FileIndex)
stageFile = stageWith (pure . Pending . S.toShort)

-- | Total bytes staged by one block. Counting repeated edits again gives
-- a conservative flush threshold without retaining another map of keys.
stageMeasured :: FileIndex -> M.Map ByteString (Maybe ByteString) -> IO (Either String FileIndex, Int)
stageMeasured file delta = do
  bytes <- newIORef 0
  let keep b = do
        modifyIORef' bytes (+ B.length b)
        pure $! Pending (S.toShort b)
  result <- stageWith keep file delta
  n <- readIORef bytes
  pure (result,n)

stageWith :: (ByteString -> IO Location) -> FileIndex -> M.Map ByteString (Maybe ByteString) -> IO (Either String FileIndex)
stageWith keep (FileIndex h tree base) delta = runExceptT $ do
  let buffer = (onDisk h) {save = keep}
  next <- applySorted buffer tree (M.toAscList delta)
  pure $ FileIndex h next (base <|> Just tree)

-- | Compare with the last flushed root. A subtree changed and restored
-- within a batch can reuse its original offsets without writing anything.
flushFile :: FileIndex -> IO FileIndex
flushFile file@(FileIndex _ _ Nothing) = pure file
flushFile (FileIndex h tree (Just base)) = do
  hSeek h SeekFromEnd 0
  final <- go base tree
  hFlush h
  pure $! FileIndex h final Nothing
  where
    digest (Node x _ _ _) = x
    digest (Bucket x _ _) = x
    go old new | digest old == digest new = pure old
    go (Node _ _ l r) (Node d n l' r') = Node d n <$> go l l' <*> go r r'
    go _ (Bucket d n (Pending b)) = do
      pos <- hTell h
      B.hPut h (S.fromShort b)
      pure $! Bucket d n (Offset pos)
    go _ _ = fail "invalid buffered UTxO tree"

right :: Int -> ByteString -> Bool
right d k = testBit (B.index k (d `div` 8)) (7 - d `mod` 8)

records :: ByteString -> [ByteString]
records b | B.null b = []
          | otherwise = let (a,r) = B.splitAt recordSize b in a : records r

-- | Net block changes. A reference input must never appear as a deletion.
-- Sorting by key makes each touched branch rebuild only once per batch.
apply :: UTxO -> M.Map ByteString (Maybe ByteString) -> Either String UTxO
apply initial = runIdentity . runExceptT . applySorted memory initial . M.toAscList

applyFile :: FileIndex -> M.Map ByteString (Maybe ByteString) -> IO (Either String FileIndex)
applyFile file delta = do
  FileIndex h tree _ <- flushFile file
  runExceptT $ FileIndex h <$> applySorted (onDisk h) tree (M.toAscList delta) <*> pure Nothing

-- | The snapshot reader already yields ordered keys. Avoid constructing
-- another map of the entire batch just to recover its ascending list.
insertBatch :: UTxO -> [(ByteString, ByteString)] -> Either String UTxO
insertBatch initial = runIdentity . runExceptT . insertWith memory initial

insertFileBatch :: FileIndex -> [(ByteString, ByteString)] -> IO (Either String FileIndex)
insertFileBatch file entries = do
  FileIndex h tree _ <- flushFile file
  runExceptT $ FileIndex h <$> insertWith (onDisk h) tree entries <*> pure Nothing

insertWith :: Monad m => Store m a -> Tree a -> [(ByteString, ByteString)] -> ExceptT String m (Tree a)
insertWith store initial entries
  | and (zipWith (<) keys (drop 1 keys)) = applySorted store initial [(k,Just v) | (k,v) <- entries]
  | otherwise = throwE "unsorted or repeated output"
  where keys = map fst entries

-- Return the unconsumed suffix instead of copying a list at every level.
-- The prefix interval for a node ends just before its upper bound.
{-# INLINE applySorted #-}
applySorted :: Monad m => Store m a -> Tree a -> [(ByteString, Maybe ByteString)] -> ExceptT String m (Tree a)
applySorted store initial changes
  | any ((/= 34) . B.length . fst) changes = throwE "expected a 34-byte TxIn"
  | otherwise = fst <$> go (2 ^ depth) (2 ^ depth) initial changes
  where
    prefix :: ByteString -> Int
    prefix k = (fromIntegral (B.index k 0) * 65536 + fromIntegral (B.index k 1) * 256
              + fromIntegral (B.index k 2)) `shiftR` (24 - depth)
    go _ _ node [] = pure (node,[])
    go _ hi node xs@((k,_):_) | prefix k >= hi = pure (node,xs)
    go width hi (Node _ _ l r) xs = do
      let half = width `div` 2
      (!l',rs) <- go half (hi-half) l xs
      (!r',rest) <- go half hi r rs
      let !node = branch l' r'
      pure (node,rest)
    go _ hi leafNode@(Bucket _ n old) xs = do
      let (here,rest) = span ((< hi) . prefix . fst) xs
      raw <- lift $ load store (root leafNode) n old
      updated <- except $ patch raw here
      payload <- lift $ save store updated
      let !node = Bucket (compactTag 8 [updated]) (B.length updated `div` recordSize) payload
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
bucketProof tree = runIdentity . proofWith memory tree

fileProof :: FileIndex -> ByteString -> IO (Maybe ByteString)
fileProof (FileIndex h tree _) = proofWith (onDisk h) tree

proofWith :: Monad m => Store m a -> Tree a -> ByteString -> m (Maybe ByteString)
proofWith store tree k
  | B.length k /= 34 = pure Nothing
  | otherwise = go 0 tree []
  where
    go d (Node _ _ l r) hs
      | right d k = go (d+1) r (root l : hs)
      | otherwise = go (d+1) l (root r : hs)
    go _ leafNode@(Bucket _ n b) hs = do
      raw <- load store (root leafNode) n b
      pure $ do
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
writeIndex h (Bucket _ _ b) = B.hPut h (S.fromShort b)

-- | One offset (8 bytes) and record count (4 bytes) per prefix. Rebuild
-- the Merkle hashes from the data itself when opening a checkpoint.
fileOffsets :: FileIndex -> IO ByteString
fileOffsets (FileIndex _ _ (Just _)) = fail "checkpoint requires a flushed index"
fileOffsets (FileIndex _ tree Nothing) = pure $! BL.toStrict $ Build.toLazyByteString $ go tree
  where
    go (Node _ _ l r) = go l <> go r
    go (Bucket _ n (Offset pos)) =
      Build.word64BE (fromIntegral pos) <> Build.word32BE (fromIntegral n)
    go _ = error "unflushed UTxO bucket"

-- | Rehash all live records and compare to a caller-supplied root. Never
-- allocate a bucket based solely on a length from an unchecked manifest.
restoreFile :: Handle -> Integer -> ByteString -> Digest -> IO FileIndex
restoreFile h size offsets expected = do
  unless (B.length offsets == 12 * 2 ^ depth) $ fail "bad offset table length"
  tree <- go depth 0
  unless (root tree == expected) $ fail "UTxO root mismatch on recovery"
  pure $! FileIndex h tree Nothing
  where
    go :: Int -> Int -> IO (Tree Location)
    go 0 i = do
      let entry = B.drop (12*i) offsets
          pos = toInteger (read64 (B.take 8 entry))
          n = fromIntegral (read64 (B.take 4 (B.drop 8 entry))) :: Int
          len = n * recordSize
      unless (pos + toInteger len <= size) $ fail "bucket beyond checkpoint"
      bytes <- if n == 0 then pure B.empty else hSeek h AbsoluteSeek pos >> B.hGet h len
      unless (B.length bytes == len) $ fail "truncated UTxO bucket"
      pure $! Bucket (compactTag 8 [bytes]) n (Offset pos)
    go d i = do
      !l <- go (d-1) (2*i)
      !r <- go (d-1) (2*i+1)
      pure $! branch l r

-- | Copy only reachable buckets to a fresh file. Old versions continue
-- to refer to their original handle until the caller retires them.
compactFile :: Handle -> FileIndex -> IO FileIndex
compactFile dest (FileIndex src tree _) = do
  hSeek dest AbsoluteSeek 0
  rebuilt <- copyTree src dest tree
  hFlush dest
  pure $! FileIndex dest rebuilt Nothing

copyTree :: Handle -> Handle -> Tree Location -> IO (Tree Location)
copyTree src dest = go
  where
    go (Node d n l r) = do
      !l' <- go l
      !r' <- go r
      pure $! Node d n l' r'
    go leafNode@(Bucket d n loc) = do
      bytes <- load (onDisk src) (root leafNode) n loc
      pos <- hTell dest
      B.hPut dest bytes
      pure $! Bucket d n (Offset pos)

-- | The copy owns no live offsets until publication. Each step copies
-- one subtree from a frozen source, independent of subsequent edits.
data Copy = Copy !FileIndex !Int ![Tree Location]

startCopy :: FileIndex -> Copy
startCopy source = Copy source 0 []

copyReady :: Copy -> Bool
copyReady (Copy _ n _) = n == 512

copyStep :: Handle -> Copy -> IO Copy
copyStep _ c | copyReady c = pure c
copyStep dest (Copy source@(FileIndex src t _) n done) = do
  -- The top nine bits select one of 512 equally wide prefix ranges.
  let select (-1) node = node
      select bit (Node _ _ l r) = select (bit-1) (if testBit n bit then r else l)
      select _ _ = error "UTxO tree shorter than prefix"
  !sub <- copyTree src dest (select 8 t)
  pure $! Copy source (n+1) (sub:done)

-- | Reconcile changes since the copy started. A checkpoint published in
-- the meantime may have moved pending edits into the old file.
finishCopy :: Handle -> Copy -> FileIndex -> IO FileIndex
finishCopy dest copy@(Copy base _ done) (FileIndex src latest _) = do
  unless (copyReady copy) $ fail "incomplete UTxO copy"
  copied <- join (reverse done)
  unless (root copied == fileRoot base) $ fail "UTxO copy root mismatch"
  !result <- reconcile copied latest
  hFlush dest
  pure $! FileIndex dest result Nothing
  where
    join [t] = pure t
    join ts = pair ts >>= join
    pair [] = pure []
    pair (l:r:rest) = do
      let !parent = branch l r
      (parent:) <$> pair rest
    pair _ = fail "unbalanced UTxO copy"
    reconcile old@(Node d _ l r) (Node d' n l' r')
      | d == d' = pure old
      | otherwise = do
          !a <- reconcile l l'
          !b <- reconcile r r'
          pure $! Node d' n a b
    reconcile old@(Bucket d _ _) new@(Bucket d' _ _)
      | d == d' = pure old
      | otherwise = copyTree src dest new
    reconcile _ _ = fail "UTxO copy shape mismatch"
