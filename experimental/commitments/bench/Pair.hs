{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE OverloadedStrings #-}

-- Run one fresh process per sample. Only the block loop is timed. Parsing the
-- trusted trace, forcing its contents and writing diagnostics are separate.
module Main where

import qualified Cardano.Ledger.Commitment as C
import qualified Cardano.Ledger.Commitment.Pair as P
import Control.DeepSeq (force)
import Control.Exception (evaluate)
import Control.Monad (foldM, forM_, replicateM, unless, when)
import Data.Binary.Get (Get, getByteString, getWord32be, getWord64be, isEmpty, runGet)
import qualified Data.ByteString as B
import qualified Data.ByteString.Builder as Builder
import qualified Data.ByteString.Lazy as BL
import Data.IORef (newIORef, readIORef, writeIORef)
import Data.List (maximumBy)
import qualified Data.Map.Strict as M
import Data.Ord (comparing)
import Data.Word (Word64)
import GHC.Conc (getAllocationCounter)
import GHC.Clock (getMonotonicTimeNSec)
import GHC.Stats (allocated_bytes, gc, gcdetails_live_bytes, getRTSStats, getRTSStatsEnabled)
import System.Environment (getArgs)
import System.IO (hPutStrLn, stderr, stdout)
import System.Mem (performGC)

type Weights = (Word64, [(B.ByteString,Word64)])
type Epochs = M.Map Word64 Weights
type Block = (Word64,Word64,[B.ByteString])
data Mode = Off | Tx | Stake | Both | RootOnly deriving (Eq, Read)
data Sample = Sample !Word64 !Word64 !B.ByteString

parse :: Get (Word64,Epochs,[Block])
parse = do
  magic <- getByteString 4
  unless (magic == "CCP1") (fail "invalid trace")
  network <- fromIntegral <$> getWord32be
  epochs <- sized $ do
    e <- getWord64be
    total <- getWord64be
    pools <- sized $ (,) <$> getByteString 28 <*> getWord64be
    pure (e,(total,pools))
  let blocks acc = do
        end <- isEmpty
        if end then pure (reverse acc) else do
          b <- (,,) <$> getWord64be <*> getWord64be <*> sized (getByteString 32)
          blocks (b:acc)
  events <- blocks []
  pure (network,M.fromList epochs,events)
  where
    sized action = do
      n <- getWord32be
      replicateM (fromIntegral n) action

metric :: String -> Word64 -> IO ()
metric label n = hPutStrLn stderr (label ++ "=" ++ show n)

-- Don't share a previous evaluation of the same transition on reapplication.
{-# NOINLINE compute #-}
compute :: Mode -> Word64 -> Epochs -> Maybe P.Stake -> Block -> (Maybe P.Stake,B.ByteString)
compute mode magic epochs cache (slot,e,ids) =
  let next = fmap (\s -> P.advance s e (epochs M.! e)) cache
      stake = maybe B.empty P.stakeRoot next
      tx = P.txRoot (P.transactions ids)
   in (next,case mode of
        Off -> B.empty
        Tx -> tx
        Stake -> stake
        Both -> P.combine (C.Context magic slot e) tx stake
        RootOnly -> P.combine (C.Context magic slot e) (P.transactionRoot ids) stake)

run :: Mode -> Word64 -> Epochs -> [Block] -> IO ()
run mode magic epochs blocks = do
  let (s,e0,_) = head blocks
      step (!cache,!acc) b@(slot,_,_) = do
        start <- getMonotonicTimeNSec
        (!next,!digest) <- evaluate $ compute mode magic epochs cache b
        end <- getMonotonicTimeNSec
        let !sample = Sample slot (end-start) digest
        pure (next,sample:acc)
  performGC
  before <- getRTSStats
  t0 <- getMonotonicTimeNSec
  initial <- if mode == Stake || mode == Both || mode == RootOnly
             then Just <$> evaluate (P.stake e0 (epochs M.! e0))
             else pure Nothing
  t1 <- getMonotonicTimeNSec
  (_,samples) <- foldM step (initial,[]) blocks
  t2 <- getMonotonicTimeNSec
  performGC
  after <- getRTSStats
  metric "initial_ns" (t1-t0)
  metric "loop_ns" (t2-t1)
  metric "loop_allocated" (allocated_bytes after - allocated_bytes before)
  metric "first_slot" s
  putStrLn "slot,ns,root"
  forM_ (reverse samples) $ \(Sample slot ns h) -> Builder.hPutBuilder stdout $
    Builder.word64Dec slot <> "," <> Builder.word64Dec ns <> "," <> Builder.byteStringHex h <> "\n"

-- The byte count includes the sibling subtree root. Context and the query
-- (slot, pool row or transaction index) are known to the caller.
proofs :: Word64 -> Epochs -> [Block] -> IO ()
proofs magic epochs blocks = do
  putStrLn "kind,slot,index,bytes,openNs,verifyNs"
  let sample :: String -> Word64 -> Word64 -> Maybe a -> (a -> Int) -> (a -> Bool) -> IO ()
      sample kind slot i create size verify = do
        t0 <- getMonotonicTimeNSec
        p <- maybe (fail "missing proof") pure create
        n <- evaluate (size p + 32)
        t1 <- getMonotonicTimeNSec
        unless (verify p) (fail "proof rejected")
        t2 <- getMonotonicTimeNSec
        putStrLn $ kind ++ "," ++ show slot ++ "," ++ show i ++ "," ++ show n
                       ++ "," ++ show (t1-t0) ++ "," ++ show (t2-t1)
      step (!prev,!cache) (slot,e,ids) = do
        let (total,pools) = epochs M.! e
            current = P.advance cache e (total,pools)
            ctx = C.Context magic slot e
            trie = P.transactions ids
            tx = P.txRoot trie
            stake = P.stakeRoot current
            !top = P.combine ctx tx stake
        when (prev /= Just e) $
          forM_ (zip [0..] pools) $ \(i,(key,v)) -> do
            let !row = key <> C.u64 v
            sample "pool" slot i (P.provePool current i) B.length (P.verifyPoolAt top ctx tx total i row)
        forM_ (zip [0..] ids) $ \(i,txid) ->
          sample "tx" slot i (P.proveTx trie i) (sum . map B.length) (P.verifyTxAt top ctx stake i txid)
        pure (Just e,current)
      (_,e0,_) = head blocks
  _ <- foldM step (Nothing,P.stake e0 (epochs M.! e0)) blocks
  pure ()

-- Retain the parent alongside the tip just as an immutable chain cursor
-- would. Recompute the child after restoring that parent, including the trie.
rollback :: Word64 -> Epochs -> [Block] -> IO ()
rollback magic epochs blocks = do
  putStrLn "slot,epoch,ns"
  let (_,e0,_) = head blocks
      step (!prev,!cache) b@(slot,e,_) = do
        let (!next,!expected) = compute Both magic epochs cache b
        when (prev /= e) $ do
          let apply parent = do
                t0 <- getMonotonicTimeNSec
                (_,!got) <- evaluate $ compute Both magic epochs parent b
                t1 <- getMonotonicTimeNSec
                unless (got == expected) (fail "reapplication diverged")
                putStrLn (show slot ++ "," ++ show e ++ "," ++ show (t1-t0))
          mapM_ apply (replicate 20 cache)
        pure (e,next)
  _ <- foldM step (e0,Just (P.stake e0 (epochs M.! e0))) blocks
  pure ()

-- Keep the identical input trace reachable on both sides of the GC. Hold
-- the proof trees themselves, since a node only validating roots can discard
-- all but the current stake digest between blocks.
live :: Epochs -> [Block] -> IO ()
live epochs blocks = do
  let (_,e,_) = head blocks
      (_,_,ids) = maximumBy (comparing (\(_,_,xs) -> length xs)) blocks
      measure = performGC >> gcdetails_live_bytes . gc <$> getRTSStats
  inputs <- newIORef (epochs,blocks)
  trees <- newIORef []
  tries <- newIORef []
  _ <- evaluate (length ids)
  _ <- measure
  baseline <- measure
  first <- evaluate (P.stake e (epochs M.! e))
  writeIORef trees [first]
  one <- measure
  second <- evaluate (P.stake (e+1) (epochs M.! (e+1)))
  writeIORef trees [first,second]
  two <- measure
  trie <- evaluate (P.transactions ids)
  writeIORef tries [trie]
  peak <- measure
  (ws,bs) <- readIORef inputs
  pools <- readIORef trees
  txs <- readIORef tries
  unless (M.size ws > 1 && not (null bs) && length pools == 2 && length txs == 1)
    (fail "unexpected live set")
  metric "baseline" baseline
  metric "with_one_epoch" one
  metric "with_two_epochs" two
  metric "with_largest_trie" peak

-- Measure one cold construction per epoch per process. Force the digest
-- before sampling the end clock and keep the decoded inputs out of the loop.
{-# NOINLINE coldStake #-}
coldStake :: Bool -> Weights -> C.Digest
coldStake streaming (total,pools)
  | streaming = C.poolRoot total pools
  | otherwise = C.rowsRoot (C.pools total pools)

poolCosts :: Bool -> Epochs -> IO ()
poolCosts streaming epochs = do
  putStrLn "epoch,ns,allocatedBytes,root"
  performGC
  forM_ (M.toAscList epochs) $ \(epoch,weights) -> do
    a0 <- getAllocationCounter
    t0 <- getMonotonicTimeNSec
    !digest <- evaluate (coldStake streaming weights)
    t1 <- getMonotonicTimeNSec
    a1 <- getAllocationCounter
    Builder.hPutBuilder stdout $
      Builder.word64Dec epoch <> "," <> Builder.word64Dec (t1-t0)
        <> "," <> Builder.int64Dec (a0-a1) <> "," <> Builder.byteStringHex digest <> "\n"

main :: IO ()
main = do
  [path,mode] <- getArgs
  enabled <- getRTSStatsEnabled
  unless enabled (fail "run with +RTS -T")
  bytes <- BL.readFile path
  (magic,epochs,blocks) <- evaluate (force (runGet parse bytes))
  when (null blocks) (fail "empty trace")
  case mode of
    "PoolTree" -> poolCosts False epochs
    "PoolRoot" -> poolCosts True epochs
    "Live" -> live epochs blocks
    "Proofs" -> proofs magic epochs blocks
    "Rollback" -> rollback magic epochs blocks
    _ -> run (read mode) magic epochs blocks
