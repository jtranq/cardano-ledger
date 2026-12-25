{-# LANGUAGE OverloadedStrings #-}

module Main where

import Cardano.Ledger.Commitment
import qualified Cardano.Ledger.Commitment.Pair as Pair
import qualified Cardano.Ledger.Commitment.Storage as Disk
import Control.Exception (ErrorCall, IOException, bracket, evaluate, try)
import Control.Monad (forM_, unless)
import Data.Bits (xor)
import qualified Data.ByteString as B
import qualified Data.ByteString.Builder as Builder
import qualified Data.ByteString.Lazy as BL
import Data.Either (isLeft)
import qualified Data.Map.Strict as M
import Numeric (showHex)
import System.Directory (getFileSize, getTemporaryDirectory, removeFile, removePathForcibly)
import System.Exit (ExitCode (ExitFailure))
import System.Posix.Process (ProcessStatus (Exited), exitImmediately, forkProcess, getProcessStatus)
import System.IO (hClose, hFileSize, hSetFileSize, openBinaryTempFile)

check :: String -> Bool -> IO ()
check label ok = unless ok (fail label)

reject :: String -> a -> IO ()
reject label r = do
  result <- try (evaluate r >> pure ()) :: IO (Either ErrorCall ())
  check label (isLeft result)

mutations :: B.ByteString -> [B.ByteString]
mutations b = B.empty : B.init b : (b <> "x") :
  [B.take i b <> B.singleton (B.index b i `xor` 1) <> B.drop (i+1) b | i <- [0..B.length b - 1]]

main :: IO ()
main = do
  -- The same encoder is used on both sides of the proof tests.
  let words64 = [0, 1, 255, 256, maxBound, 0x0102030405060708]
              ++ [w | k <- [1..63 :: Int], let x = 2 ^ k, w <- [x-1,x,x+1]]
  forM_ words64 $ \w ->
    check "64-bit big-endian fields" (u64 w == BL.toStrict (Builder.toLazyByteString (Builder.word64BE w)))
  let ids = [B.replicate 32 i | i <- [1..5]]
      tx = transactions ids
      key i = head ids <> B.pack [0,i]
      k = B.replicate 34 255
      entries = [(key 0, Just "a"), (key 1, Just "b"), (k, Just "c")]
      first = M.fromList entries
      pool i = B.replicate 28 i
      poolRows = [(pool 1,20),(pool 2,30)]
      stake = pools 50 poolRows
      ctx = Context 764824073 206236815 675
      verifyTx i = verifyRow (rowsRoot tx) 0 i (ids !! fromIntegral i)
  forM_ [0..4] $ \i -> do
    Just p <- pure (opening tx i)
    check "valid tx" (verifyTx i p)
    check "malformed tx" (all (not . verifyTx i) (mutations p))
    check "wrong position" (not $ verifyTx ((i+1) `mod` 5) p)
  check "empty" (opening (transactions []) 0 == Nothing && opening tx 5 == Nothing)
  check "order" (rowsRoot tx /= rowsRoot (transactions (reverse ids)))
  check "count" (rowsRoot tx /= rowsRoot (transactions (ids ++ [last ids])))
  reject "bad tx" (transactions ["x"])
  reject "bad total" (pools 51 poolRows)
  reject "bad key" (pools 1 [("x",1)])
  reject "unordered" (pools 50 (reverse poolRows))
  reject "duplicate" (pools 40 (replicate 2 (head poolRows)))
  forM_ ([1..65] ++ [127,128,129,255,256,257,2875,4097]) $ \n -> do
    let ws = [(B.replicate 20 0 <> u64 i, i `mod` 7) | i <- [1..n]]
        total = sum (map snd ws)
        (prefix,suffix) = splitAt (fromIntegral (n `div` 3)) ws
        partialStake = foldl addPool startPools prefix
        resumed = foldl addPool partialStake suffix
        expected = rowsRoot (pools total ws)
    check "rolling root" (poolCount resumed == n && finishPools total resumed == Just expected)
    check "root only" (poolRoot total ws == expected)
  -- Compare keys as unsigned bytes even across the high bit. The retained
  -- prefix must also work with a key sliced from a larger input buffer.
  let slice w = B.take 28 (B.drop 13 (B.replicate 4096 w))
      high = [(slice 0x7f,1), (slice 0x80,2), (slice 0xff,3)]
      prefixHigh = addPool startPools (head high)
  check "compact key order" (finishPools 6 (foldl addPool prefixHigh (tail high)) == Just (rowsRoot (pools 6 high)))
  reject "duplicate across batches" (addPool prefixHigh (pool 0x7f,1))
  reject "descending across batches" (addPool prefixHigh (pool 0x7e,1))
  let parent = addPool startPools (pool 1,20)
      extend i = finishPools 50 (addPool parent (pool i,30))
  check "fork-local prefix" (extend 2 == Just (rowsRoot stake) && extend 3 /= extend 2)
  check "no speculative digest for an empty mark" (finishPools 1 startPools == Nothing)
  check "no partial digest for wrong total" (finishPools 50 parent == Nothing)
  reject "empty active stake" (poolRoot 0 [])
  reject "wrong total" (poolRoot 49 poolRows)
  reject "unsorted root" (poolRoot 50 (reverse poolRows))
  reject "repeated root" (poolRoot 40 (replicate 2 (head poolRows)))
  reject "short key" (poolRoot 1 [("x",1)])
  reject "overflow" (poolRoot 1 [(pool 1,maxBound),(pool 2,2)])
  Just s <- pure (opening stake 1)
  let verifyStake n amount = verifyRow (rowsRoot stake) n 1 (pool 2 <> u64 amount)
  check "valid stake" (verifyStake 50 30 s)
  check "wrong total" (not $ verifyStake 51 30 s)
  check "wrong weight" (not $ verifyStake 50 31 s)
  check "bad stake path" (all (not . verifyStake 50 30) (mutations s))
  tree <- either fail pure (apply empty first)
  let ordered = [(ref,v) | (ref,Just v) <- entries]
  check "snapshot order" (isLeft $ insertBatch empty (reverse ordered))
  check "snapshot duplicate" (isLeft $ insertBatch empty (replicate 2 (head ordered)))
  partial <- either fail pure (insertBatch empty (take 1 ordered))
  completed <- either fail pure (insertBatch partial (drop 1 ordered))
  check "bucket split across batches" (root completed == root tree)
  let varied = M.fromList [(hashBytes (u64 i) <> B.pack [0,0],Just (u64 i)) | i <- [1..4096]]
      (left,right) = M.partitionWithKey (\ref _ -> even (B.last (B.take 32 ref))) varied
  allAtOnce <- either fail pure (apply empty varied)
  inBatches <- either fail pure (apply empty left >>= flip apply right)
  pruned <- either fail pure (apply inBatches (Nothing <$ varied))
  check "batch order" (root allAtOnce == root inBatches && count inBatches == 4096)
  check "prune to empty" (root pruned == root empty)
  forM_ entries $ \(ref, value) -> do
    Just p <- pure (bucketProof tree ref)
    Just v <- pure value
    check "valid output" (verifyOutput (root tree) ref v p)
    check "wrong value" (not $ verifyOutput (root tree) ref (v <> "x") p)
    check "bad bucket proof" (all (not . verifyOutput (root tree) ref v) (mutations p))
  check "absent" (bucketProof tree (key 8) == Nothing)
  check "short key" (isLeft $ apply tree $ M.singleton "x" Nothing)
  check "duplicate insert" (isLeft $ apply tree first)
  check "missing delete" (isLeft $ apply tree $ M.singleton (key 8) Nothing)
  let delta = M.fromList [(key 0,Nothing), (key 2,Just "d")]
  next <- either fail pure (apply tree delta)
  check "spent" (count next == 3 && bucketProof next (key 0) == Nothing)
  rebuilt <- either fail pure (apply empty $ M.insert (key 2) (Just "d") $ M.delete (key 0) first)
  check "incremental" (root next == root rebuilt && root tree /= root next)
  restored <- either fail pure (apply next $ M.fromList [(key 0,Just "a"),(key 2,Nothing)])
  check "undo" (root restored == root tree)
  check "rollback and replay" (fmap root (apply tree delta) == Right (root next))
  let evens = [(key i, B.singleton i) | i <- [2,4..254]]
      edits = M.fromList [(key i, if even i then Nothing else Just (B.singleton i))
                         | i <- [1,2,3,63,64,65,66,67,128,129,131,252,254,255]]
      expected = M.mapMaybe id (edits `M.union` M.fromList [(ref, Just v) | (ref,v) <- evens])
  dense <- either fail pure (insertBatch empty evens)
  patched <- either fail pure (apply dense edits)
  fresh <- either fail pure (insertBatch empty (M.toAscList expected))
  check "interleaved bucket edits" (root patched == root fresh && count patched == M.size expected)
  forM_ (M.toList expected) $ \(ref,v) -> do
    Just p <- pure (bucketProof patched ref)
    check "proof after bucket edits" (verifyOutput (root fresh) ref v p)
  check "missing after valid edits" (isLeft $ apply dense $ M.insert (key 253) Nothing edits)
  check "existing after valid edits" (isLeft $ apply dense $ M.insert (key 250) (Just "x") edits)
  check "no changes" (fmap root (apply dense M.empty) == Right (root dense))
  tmp <- getTemporaryDirectory
  bracket (openBinaryTempFile tmp "commitment-test")
      (\(file,h) -> hClose h >> removeFile file) $ \(_,h) -> do
    let disk0 = emptyFile h
        insert t xs = insertFileBatch t xs >>= either fail pure
        edit t d = applyFile t d >>= either fail pure
    disk1 <- insert disk0 (take 40 evens) >>= flip insert (drop 40 evens)
    let stage t d = stageFile t d >>= either fail pure
    initialSize <- hFileSize h
    pending <- stage disk1 edits
    pendingProof <- fileProof pending (key 129)
    check "pending proof" (pendingProof == bucketProof fresh (key 129))
    let undo = M.mapWithKey (\ref _ -> M.lookup ref (M.fromList evens)) edits
    cancelled <- stage pending undo >>= flushFile
    size <- hFileSize h
    check "cancelled writes" (size == initialSize && fileRoot cancelled == root dense)
    staged <- stage pending (M.singleton k (Just "third"))
    flushed <- flushFile staged
    expectedBoth <- either fail pure (apply fresh (M.singleton k (Just "third")))
    check "flush preserves root" (fileRoot staged == root expectedBoth &&
      fileRoot flushed == root expectedBoth)
    forM_ [k, key 129, key 2] $ \ref -> do
      p <- fileProof flushed ref
      check "proof after flush" (p == bucketProof expectedBoth ref)
    written <- hFileSize h
    _ <- flushFile flushed
    finalSize <- hFileSize h
    check "flush once" (written == finalSize && written > initialSize)
    disk2 <- edit disk1 edits
    check "file roots" (fileRoot disk0 == root empty && fileRoot disk1 == root dense &&
      fileRoot disk2 == root fresh && fileCount disk2 == count fresh)
    forM_ [1,2,64,66,67,128,250,255] $ \i -> do
      p <- fileProof disk2 (key i)
      prev <- fileProof disk1 (key i)
      check "file proof" (p == bucketProof fresh (key i))
      check "file rollback" (prev == bucketProof dense (key i))
    bad <- applyFile disk1 $ M.insert k Nothing edits
    check "late failure" (isLeft bad)
    again <- edit disk1 edits
    check "file replay after failure" (fileRoot again == fileRoot disk2)
    disk3 <- edit disk2 (Nothing <$ expected)
    check "file prune" (fileRoot disk3 == root empty)
    hSetFileSize h 0
    broken <- try (edit disk1 edits) :: IO (Either IOException FileIndex)
    check "short read" (isLeft broken)
    B.hPut h (B.replicate 20000 0)
    corrupt <- try (fileProof disk1 (key 2)) :: IO (Either IOException (Maybe B.ByteString))
    check "corrupt bucket" (isLeft corrupt)
  let point slotNo h = Disk.Point 1 slotNo (B.replicate 32 h)
      pointA = point 1 1
      pointB = point 2 2
      pointC = point 3 3
      pointD = point 4 4
      expectFailure label action = do
        result <- try action :: IO (Either IOException ())
        check label (isLeft result)
      scratch = do
        (dir,h) <- openBinaryTempFile tmp "reopen"
        hClose h
        removeFile dir
        pure dir
  bracket scratch removePathForcibly $ \dir -> do
    let recovered pt r = Disk.withRecovered dir pt r
        opens pt r = recovered pt r $ \store -> do
          actual <- Disk.currentRoot store
          check "reopened digest" (actual == r)
        child name = dir ++ "/" ++ name
        add store changes = Disk.stage store (M.fromList changes)
    Disk.withNew dir $ \store -> do
      Disk.seed store ordered
      _ <- Disk.checkpoint store pointA 4096
      expectFailure "two writers" (opens pointA (root tree))
      Disk.stage store delta
      pending <- Disk.pendingBytes store
      check "pending bytes" (pending > 0)
      stats <- Disk.checkpoint store pointB 0
      check "compact" (Disk.compacted stats && Disk.activeBytes stats == 198)
      pending' <- Disk.pendingBytes store
      check "pending reset" (pending' == 0)
      add store [(key 12,Just "uncommitted")]
    expectFailure "wrong network" $ opens (Disk.Point 2 2 (B.replicate 32 2)) (root next)
    expectFailure "wrong fork" $ opens (point 2 3) (root next)
    expectFailure "wrong slot" $ opens (point 3 2) (root next)
    expectFailure "wrong root" $ opens pointB (root tree)
    -- Leave a real appended bucket behind without closing the writer or
    -- publishing its offsets. A new process must see the last committed tree.
    pid <- forkProcess $ recovered pointB (root next) $ \store -> do
      Disk.seed store [(key 11,"orphan"),(B.replicate 34 128,"another")]
      exitImmediately (ExitFailure 23)
    status <- getProcessStatus True False pid
    check "abrupt child exit" (status == Just (Exited (ExitFailure 23)))
    orphanSize <- getFileSize (child "buckets1")
    check "uncommitted tail persisted" (orphanSize > 198)
    opens pointB (root next)
    B.appendFile (child "buckets1") "partial bucket"
    B.writeFile (child "next") "incomplete manifest"
    opens pointA (root tree)
    recovered pointB (root next) $ \store -> do
      Just p <- Disk.proof store (key 2)
      check "proof after recovery" (verifyOutput (root next) (key 2) "d" p)
      add store [(key 0,Just "a"), (key 2,Nothing)]
      stats <- Disk.checkpoint store pointC 0
      check "reclaim tail" (Disk.compacted stats && Disk.activeBytes stats == 198)
    expectFailure "expired checkpoint" $ opens pointA (root tree)
    opens pointC (root tree)
    -- Fork from the older bank and publish into the other slot.
    recovered pointB (root next) $ \store -> do
      _ <- Disk.checkpoint store pointD 4096
      pure ()
    opens pointD (root next)
    expectFailure "superseded fork" $ opens pointC (root tree)
    B.writeFile (child "state0") "torn manifest"
    expectFailure "torn manifest" $ opens pointD (root next)
    opens pointB (root next)
    B.writeFile (child "buckets1") (B.replicate 198 0)
    expectFailure "modified live data" $ opens pointB (root next)
    B.writeFile (child "buckets1") "short"
    expectFailure "missing live data" $ opens pointB (root next)
  bracket scratch removePathForcibly $ \dir -> do
    Disk.withNew dir $ \store -> do
      Disk.seed store ordered
      _ <- Disk.incrementalCheckpoint store pointA 4096
      Disk.stage store delta
      initialSweep <- Disk.incrementalCheckpoint store pointB 0
      check "copy scheduled" (not $ Disk.compacted initialSweep)
      -- The first and last prefixes are copied on different blocks.
      -- Publish an intervening checkpoint while the copy is in progress.
      Disk.stage store (M.singleton (key 4) (Just "late edit"))
      middle <- Disk.incrementalCheckpoint store pointC 0
      check "no early switch" (not $ Disk.compacted middle)
      forM_ [2..511 :: Int] $ \_ -> Disk.stage store M.empty
      Disk.stage store (M.singleton k Nothing)
      stats <- Disk.incrementalCheckpoint store pointD 4096
      check "copy published" (Disk.compacted stats)
    mid <- either fail pure (apply next (M.singleton (key 4) (Just "late edit")))
    latest <- either fail pure (apply mid (M.singleton k Nothing))
    Disk.withRecovered dir pointC (root mid) $ \store -> do
      p <- Disk.proof store k
      check "previous bank available" (p == bucketProof mid k)
    Disk.withRecovered dir pointD (root latest) $ \store -> do
      p <- Disk.proof store (key 4)
      missing <- Disk.proof store k
      check "edits across copy" (p == bucketProof latest (key 4) && missing == Nothing)
  let commitment c = combine c (rowsRoot tx) (root tree) (rowsRoot stake)
      result = commitment ctx
      hex b = concatMap (\w -> if w < 16 then '0' : showHex w "" else showHex w "") (B.unpack b)
  forM_ [Context 1 206236815 675, Context 764824073 206236814 675, Context 764824073 206236815 674] $
    \c -> check "context" (commitment c /= result)
  check "independent Python vector" (hex result == "10ffd841d05fa5dd1a397d680fc88176a0b586e9ff8c8d95526b424fee26c67d")
  let orderedIds = [hashBytes (u64 i) | i <- [0..256]]
      txTrie = Pair.transactions orderedIds
      txHash = Pair.txRoot txTrie
      cached = Pair.stake 675 (50,poolRows)
      pairRoot = Pair.combine ctx txHash (Pair.stakeRoot cached)
      vectors =
        [(0, "45b0cfc220ceec5b7c1c62c4d4193d38e4eba48e8815729ce75f9c0ab0e4c1c0")
        ,(1, "49d752d26f3598aad03cc384fe36f4a5c9114976b862f9a735858362c5e104aa")
        ,(24,"e73a8a8914c968811c77f667c75a6dfc8206b57896407151b334eb24133eb058")
        ,(25,"43c174949a2c26ebd912b9e3c3ee743a57d15eb0ce172de59b8bfe9716edef50")
        ,(256,"0b20ea663a79208e5acc1a0aa2952e11287c0c7316aba4871c9891cd72a3ac8d")
        ,(257,"e99d7b22e1666c1e6f399821bdfca701df43a649492eee68ae1178f684319412")]
  forM_ vectors $ \(n,h) -> check "independent MPT vector"
    (hex (Pair.txRoot (Pair.transactions (take n orderedIds))) == h)
  forM_ ([0..257] ++ [271,272,273,440,511,512,513,4096,65537]) $ \n -> do
    let batch = take n (cycle orderedIds)
    check "root without proof nodes" (Pair.transactionRoot batch == Pair.txRoot (Pair.transactions batch))
  reject "invalid transaction ID in root" (Pair.transactionRoot [head orderedIds,"bad"])
  check "canonical index keys" (map Pair.indexKey [23,24,255,256,65535,65536,4294967296] ==
    map B.pack [[23],[24,24],[24,255],[25,1,0],[25,255,255],[26,0,1,0,0],[27,0,0,0,1,0,0,0,0]])
  check "empty trie" (Pair.proveTx (Pair.transactions []) 0 == Nothing)
  check "absent key" (Pair.proveTx txTrie 257 == Nothing)
  check "transaction order" (Pair.txRoot (Pair.transactions (reverse orderedIds)) /= txHash)
  forM_ (zip [0..] orderedIds) $ \(i,txid) -> do
    Just path <- pure (Pair.proveTx txTrie i)
    let valid = Pair.verifyTxAt pairRoot ctx (Pair.stakeRoot cached)
    check "MPT opening" (valid i txid path)
    check "wrong index" (not $ valid (i+1) txid path)
    check "wrong transaction" (not $ valid i (hashBytes txid) path)
    check "truncated" (not $ valid i txid (init path))
    check "trailing node" (not $ valid i txid (path ++ [B.empty]))
    check "wrong slot" (not $ Pair.verifyTxAt pairRoot (Context 764824073 1 675)
      (Pair.stakeRoot cached) i txid path)
    forM_ [0..length path-1] $ \j -> do
      let bad = take j path ++ [B.snoc (path !! j) 0] ++ drop (j+1) path
      check "mutated node" (not $ valid i txid bad)
  Just poolPath <- pure (Pair.provePool cached 1)
  let good context amount = Pair.verifyPoolAt pairRoot context txHash 50 1 (pool 2 <> u64 amount) poolPath
  check "paired pool" (good ctx 30 && not (good ctx 31))
  check "wrong epoch" (not $ good (Context 764824073 206236815 676) 30)
  check "wrong network" (not $ good (Context 2 206236815 675) 30)
  check "cache hit" (Pair.stakeRoot (Pair.advance cached 675 (error "unneeded")) == Pair.stakeRoot cached)
  let leftFork = Pair.advance cached 676 (50,[(pool 1,50)])
      rightFork = Pair.advance cached 676 (50,[(pool 2,50)])
  check "restore parent on fork" (Pair.stakeRoot leftFork /= Pair.stakeRoot rightFork &&
    Pair.stakeRoot rightFork == rowsRoot (pools 50 [(pool 2,50)]))
  putStrLn "Commitment tests passed"
