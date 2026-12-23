{-# LANGUAGE BangPatterns #-}

-- This reader is specific to the pinned v1 in-memory benchmark fixture.
-- It skips ledger decoding so the commitment's heap can be measured alone.
module Main where

import Cardano.Ledger.Commitment
import Control.Monad (unless)
import qualified Data.ByteString as B
import qualified Data.ByteString.Lazy as BL
import Data.Int (Int64)
import GHC.Stats (gc, gcdetails_live_bytes, getRTSStats, getRTSStatsEnabled)
import Numeric (showHex)
import System.Environment (getArgs)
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

build :: UTxO -> [(B.ByteString, B.ByteString)] -> IO UTxO
build !tree [] = pure tree
build !tree xs = do
  let (chunk,rest) = splitAt 100000 xs
  updated <- either fail pure (insertBatch tree chunk)
  build updated rest

main :: IO ()
main = do
  [path] <- getArgs
  stats <- getRTSStatsEnabled
  unless stats $ fail "use +RTS -T"
  bs <- BL.readFile path
  unless (BL.take 2 bs == BL.pack [129,191]) $ fail "expected a v1 in-memory tables file"
  tree <- build empty (pairs (BL.drop 2 bs))
  performGC
  live <- gcdetails_live_bytes . gc <$> getRTSStats
  let byte w = if w < 16 then '0' : showHex w "" else showHex w ""
  putStrLn $ "live_bytes=" ++ show live
  putStrLn $ "entries=" ++ show (count tree)
  putStrLn $ "root=" ++ concatMap byte (B.unpack (root tree))
