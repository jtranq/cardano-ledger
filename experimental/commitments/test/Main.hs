{-# LANGUAGE OverloadedStrings #-}

module Main where

import Cardano.Ledger.Commitment
import qualified Cardano.Ledger.Commitment.Pair as Pair
import Control.Exception (ErrorCall, evaluate, try)
import Control.Monad (forM_, unless)
import Data.Bits (xor)
import qualified Data.ByteString as B
import qualified Data.ByteString.Short as Short
import qualified Data.ByteString.Builder as Builder
import qualified Data.ByteString.Lazy as BL
import Data.Either (isLeft)
import Numeric (showHex)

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
  let pool i = B.replicate 28 i
      poolRows = [(pool 1,20),(pool 2,30)]
      stake = pools 50 poolRows
      ctx = Context 764824073 206236815 675
  let empty = hashBytes (B.cons 6 (B.replicate 16 0))
      zeros = [(pool 1,0),(pool 2,0)]
      zeroAcc = foldl addPool startPools zeros
      zeroTree = pools 0 zeros
      zeroRoot = rowsRoot zeroTree
      oneAcc = addPool startPools (pool 1,1)
  check "empty active distribution" (rowsRoot (pools 0 []) == empty &&
    poolRoot 0 [] == empty && finishLedgerPools 1 startPools == Just empty)
  check "no empty stake proof" (opening (pools 0 []) 0 == Nothing)
  check "retain zero-weight keys" (zeroRoot /= empty &&
    finishLedgerPools 1 zeroAcc == Just zeroRoot && poolRoot 0 zeros == zeroRoot)
  check "one real lovelace" (finishLedgerPools 1 oneAcc == finishPools 1 oneAcc &&
    finishLedgerPools 1 oneAcc /= Just empty)
  check "wrong denominator" (all (\n -> finishLedgerPools n zeroAcc == Nothing) [0,2])
  check "zero proof" (maybe False (verifyRow zeroRoot 0 1 (pool 2 <> u64 0)) (opening zeroTree 1))
  reject "zero with positive weight" (pools 0 [(pool 1,1)])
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
    let compact = foldl (\a (k,v) -> addPoolShort a (Short.toShort k) v) startPools ws
    check "compact ledger keys" (finishPools total compact == Just expected)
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
  reject "positive total without pools" (poolRoot 1 [])
  reject "wrong total" (poolRoot 49 poolRows)
  reject "unsorted root" (poolRoot 50 (reverse poolRows))
  reject "repeated root" (poolRoot 40 (replicate 2 (head poolRows)))
  reject "short ledger key" (addPoolShort startPools Short.empty 1)
  reject "compact duplicate" (addPoolShort parent (Short.toShort (pool 1)) 2)
  reject "short key" (poolRoot 1 [("x",1)])
  reject "overflow" (poolRoot 1 [(pool 1,maxBound),(pool 2,2)])
  Just s <- pure (opening stake 1)
  let verifyStake n amount = verifyRow (rowsRoot stake) n 1 (pool 2 <> u64 amount)
  check "valid stake" (verifyStake 50 30 s)
  check "wrong total" (not $ verifyStake 51 30 s)
  check "wrong weight" (not $ verifyStake 50 31 s)
  check "bad stake path" (all (not . verifyStake 50 30) (mutations s))
  let hex b = concatMap (\w -> if w < 16 then '0' : showHex w "" else showHex w "") (B.unpack b)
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
  forM_ ([0..520] ++ [4095,4096,4097,65535,65536,65537,65538]) $ \n -> do
    let batch = take n (cycle orderedIds)
    check "root without proof nodes" (Pair.transactionRoot batch == Pair.txRoot (Pair.transactions batch))
  forM_ [0,15,16,23,24,255,256,330] $ \i -> do
    let batch = take 331 (cycle orderedIds)
        xs = take i batch
        ys = drop (i + 1) batch
    reject "invalid ID inside a branch" (Pair.transactionRoot (xs ++ ["bad"] ++ ys))
    let altered = xs ++ [hashBytes (u64 999)] ++ ys
    check "changed ID at a CBOR boundary" (Pair.transactionRoot altered == Pair.txRoot (Pair.transactions altered))
  reject "short singleton ID" (Pair.transactionRoot ["bad"])
  reject "long singleton ID" (Pair.transactionRoot [B.replicate 33 0])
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
