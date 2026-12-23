{-# LANGUAGE BangPatterns #-}

-- This reader is specific to the pinned v1 in-memory benchmark fixture.
-- It skips ledger decoding so the commitment's heap can be measured alone.
module Main where

import Cardano.Ledger.Commitment
import Control.DeepSeq (force)
import Control.Exception (bracket, evaluate)
import Control.Monad (foldM, forM_, replicateM, unless)
import Data.Binary.Get (Get, getByteString, getWord32be, getWord64be, isEmpty, runGet)
import qualified Data.ByteString as B
import qualified Data.ByteString.Lazy as BL
import Data.Int (Int64)
import qualified Data.Map.Strict as M
import Data.Word (Word64)
import GHC.Clock (getMonotonicTimeNSec)
import GHC.Stats (allocated_bytes, gc, gcdetails_live_bytes, getRTSStats, getRTSStatsEnabled)
import Numeric (showHex)
import System.Directory (removeFile)
import System.Environment (getArgs)
import System.IO (Handle, IOMode (WriteMode), hClose, hFileSize, hFlush, hPutStrLn, openBinaryTempFile, withFile)
import System.Mem (performGC)

pairs :: BL.ByteString -> [(B.ByteString, B.ByteString)]
pairs bytes
  | BL.take 2 bytes == BL.singleton 255 = []
  | BL.take 2 bytes /= BL.pack [88,34] = error "expected a 34-byte TxIn"
  | otherwise =
      let (key,r) = BL.splitAt 34 (BL.drop 2 bytes)
          (size,body) = byteStringLength r
          (v,rest) = BL.splitAt size body
       in (BL.toStrict key, BL.toStrict v) : pairs rest

byteStringLength :: BL.ByteString -> (Int64, BL.ByteString)
byteStringLength bytes = case BL.uncons bytes of
  Just (n,r) | n >= 64 && n < 88 -> (fromIntegral n - 64,r)
             | n >= 88 && n <= 90 ->
                 let (ds,rest) = BL.splitAt (2 ^ (n-88)) r
                  in (BL.foldl' (\a w -> a*256 + fromIntegral w) 0 ds,rest)
  _ -> error "expected definite packed output"

type Batch = [(B.ByteString, B.ByteString)]

build :: (a -> Batch -> IO a) -> a -> Batch -> IO a
build _ !tree [] = pure tree
build insert !tree xs = do
  let (chunk,rest) = splitAt 100000 xs
  updated <- insert tree chunk
  build insert updated rest

type Changes = M.Map B.ByteString (Maybe B.ByteString)
type Block = (Word64, Changes)

-- Only for local traces from db-analyser. Validate the framing and the
-- ordering assumptions used by fromDistinctAscList before replay.
blocks :: Get [Block]
blocks = do
  magic <- getByteString 6
  unless (magic == B.pack [85,84,88,79,118,48]) $ fail "expected UTXOv0"
  go 0
  where
    go prev = do
      done <- isEmpty
      if done then pure [] else do
        slot <- getWord64be
        unless (slot > prev) $ fail "out-of-order slots"
        n <- getWord32be
        changes <- replicateM (fromIntegral n) $ do
          key <- getByteString 34
          size <- getWord32be
          v <- if size == 0 then pure Nothing else Just <$> getByteString (fromIntegral size)
          pure (key,v)
        let keys = map fst changes
        unless (and (zipWith (<) keys (drop 1 keys))) $ fail "unordered changes"
        ((slot,M.fromDistinctAscList changes) :) <$> go slot

hex :: B.ByteString -> String
hex = concatMap byte . B.unpack
  where byte w = if w < 16 then '0' : showHex w "" else showHex w ""

liveBytes :: IO Word64
liveBytes = performGC >> gcdetails_live_bytes . gc <$> getRTSStats

type Update a = a -> Changes -> IO a

data Runner a = Runner
  { advance :: Update a
  , update :: Update a
  , finish :: a -> IO a
  , digest :: a -> B.ByteString
  , fileSize :: IO ()
  }

measure :: Handle -> Runner a -> a -> [Block] -> Int -> IO ()
measure out runner start window pass = do
  performGC
  before <- allocated_bytes <$> getRTSStats
  let step (!tree,acc) (slot,delta) = do
        begin <- getMonotonicTimeNSec
        !next <- update runner tree delta
        !r <- evaluate (digest runner next)
        end <- getMonotonicTimeNSec
        pure (next,(slot,end-begin,r):acc)
  (lastTree,samples) <- foldM step (start,[]) window
  t <- getMonotonicTimeNSec
  !flushed <- finish runner lastTree
  end <- getMonotonicTimeNSec
  unless (digest runner flushed == digest runner lastTree) $ fail "flush changed root"
  performGC
  after <- allocated_bytes <$> getRTSStats
  putStrLn $ "finish_ns=" ++ show (end-t)
  putStrLn $ "allocated_bytes=" ++ show (after-before)
  forM_ (reverse samples) $ \(slot,ns,r) ->
    hPutStrLn out $ show pass ++ "," ++ show slot ++ "," ++ show ns ++ "," ++ hex r

replay :: Runner a -> a -> FilePath -> FilePath -> IO ()
replay runner tree path csv = do
  bytes <- BL.readFile path
  trace <- evaluate $ force (runGet blocks bytes)
  let (warmup,window) = span ((<= 206226640) . fst) trace
  unless (length warmup == 12511 && length window == 1024) $ fail "unexpected window"
  start <- foldM (\t (_,d) -> advance runner t d) tree warmup
  fileSize runner
  live <- liveBytes
  putStrLn $ "window_live_bytes=" ++ show live
  withFile csv WriteMode $ \out -> do
    hPutStrLn out "pass,slot,ns,utxoRoot"
    forM_ [1..5] $ \pass -> do
      measure out runner start window pass
      fileSize runner
  -- An untimed pass keeps both the checkpoint and the latest version
  -- reachable while measuring the unflushed heap.
  lastTree <- foldM (\t (_,d) -> update runner t d) start window
  held <- liveBytes
  putStrLn $ "held_bytes=" ++ show held
  putStrLn $ "window_start=" ++ hex (digest runner start)
  putStrLn $ "window_end=" ++ hex (digest runner lastTree)

main :: IO ()
main = do
  path:args <- getArgs
  stats <- getRTSStatsEnabled
  unless stats $ fail "use +RTS -T"
  bs <- BL.readFile path
  unless (BL.take 2 bs == BL.pack [129,191]) $ fail "expected a v1 in-memory tables file"
  let entries = pairs (BL.drop 2 bs)
      hot = build (\t d -> either fail pure (insertBatch t d)) empty entries
      hotEdit t d = either fail pure (apply t d)
      report size n r = do
        live <- liveBytes
        putStrLn $ "live_bytes=" ++ show live
        putStrLn $ "entries=" ++ show n
        putStrLn $ "root=" ++ hex r
        size
      runHot = do
        t <- hot
        report (pure ()) (count t) (root t)
        pure t
  case args of
    [] -> runHot >> pure ()
    [trace,csv] -> do
      tree <- runHot
      replay (Runner hotEdit hotEdit pure root (pure ())) tree trace csv
    [trace,csv,dir,mode] | mode `elem` ["direct","buffered"] ->
      bracket (openBinaryTempFile dir "buckets")
        (\(file,h) -> hClose h >> removeFile file) $ \(_,h) -> do
      let size = hFileSize h >>= \n -> putStrLn ("file_bytes=" ++ show n)
          insert t d = insertFileBatch t d >>= either fail pure
          edit t d = applyFile t d >>= either fail pure
          buffer t d = stageFile t d >>= either fail pure
          commit t = flushFile t >>= \u -> hFlush h >> pure u
          run = Runner edit (if mode == "buffered" then buffer else edit) commit fileRoot size
      tree <- build insert (emptyFile h) entries
      report size (fileCount tree) (fileRoot tree)
      replay run tree trace csv
    _ -> fail "usage: commitment-index TABLES [TRACE CSV [SCRATCH-DIR direct|buffered]]"
