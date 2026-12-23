{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE OverloadedStrings #-}

-- | POSIX single-writer checkpoint experiment. A checkpoint is a disposable
-- cache. The caller supplies the exact ledger point and its known root.
module Cardano.Ledger.Commitment.Storage
  ( Store, Point (..), Stats (..), withNew, withRecovered
  , seed, stage, checkpoint, incrementalCheckpoint, currentRoot, entries, proof, pendingBytes
  ) where

import qualified Cardano.Ledger.Commitment as C
import Control.Exception (bracket, bracketOnError, finally, mask_)
import Control.Monad (forM, forM_, unless, when)
import qualified Data.ByteString as B
import Data.ByteString (ByteString)
import Data.IORef
import qualified Data.Map.Strict as M
import Data.Word (Word64)
import GHC.IO.Handle.Lock (LockMode (ExclusiveLock), hTryLock)
import System.Directory (createDirectory, doesFileExist, getFileSize, removeFile, renameFile)
import System.FilePath ((</>))
import System.IO
import System.Posix.IO (OpenMode (ReadOnly), closeFd, defaultFileFlags, openFd)
import System.Posix.Unistd (fileSynchronise)

-- | Network magic, slot and block hash. Slot alone cannot distinguish forks.
data Point = Point !Word64 !Word64 !ByteString deriving (Eq,Show)
data Stats = Stats
  { compacted :: !Bool
  , appended :: !Integer
  , activeBytes :: !Integer
  , retainedBytes :: !Integer
  , peakBytes :: !Integer
  } deriving Show

data Live = Live
  { bank :: !Int, slot :: !Int, handle :: !Handle
  , tree :: !C.FileIndex, pending :: !Int
  , copying :: !(Maybe Transfer) }
data Transfer = Transfer !Int !Handle !C.Copy
data Store = Store !FilePath !(IORef Live)
data Manifest = Manifest !Point !C.Digest !Int !Integer !ByteString

bankPath, manifestPath :: FilePath -> Int -> FilePath
bankPath dir i = dir </> ("buckets" ++ show i)
manifestPath dir i = dir </> ("state" ++ show i)

-- The third bank is scratch space when the two published versions already
-- reference different files. No filename comes from a manifest.
banks :: [Int]
banks = [0,1,2]

sync :: FilePath -> IO ()
sync path = bracket (openFd path ReadOnly defaultFileFlags) closeFd fileSynchronise

locked :: FilePath -> IO Live -> (Store -> IO a) -> IO a
locked dir acquire action = withBinaryFile (dir </> "lock") AppendMode $ \lock -> do
  ok <- hTryLock lock ExclusiveLock
  unless ok $ fail "index already in use"
  let close ref = do
        s <- readIORef ref
        hClose (handle s) `finally` forM_ (copying s) (\(Transfer _ h _) -> hClose h)
  bracket (acquire >>= newIORef) close (action . Store dir)

-- | Require a fresh directory so benchmark runs never replace existing data.
withNew :: FilePath -> (Store -> IO a) -> IO a
withNew dir action = do
  createDirectory dir
  locked dir start action
  where
    start = do
      h <- openBinaryFile (bankPath dir 0) ReadWriteMode
      pure $! Live 0 1 h (C.emptyFile h) 0 Nothing

encode :: Point -> Live -> Integer -> IO ByteString
encode (Point network height block) s size = do
  offsets <- C.fileOffsets (tree s)
  let body = B.concat ["CCS1",C.u64 network,C.u64 height,block,C.fileRoot (tree s),
                       B.singleton (fromIntegral (bank s)),C.u64 (fromIntegral size),offsets]
  pure $! body <> C.hashBytes body

readManifest :: FilePath -> Int -> IO (Maybe Manifest)
readManifest dir i = do
  let path = manifestPath dir i
  exists <- doesFileExist path
  size <- if exists then getFileSize path else pure 0
  if size /= 93 + 12 * 262144 + 32 then pure Nothing else do
    bytes <- B.readFile path
    let (body,digest) = B.splitAt (B.length bytes-32) bytes
        field pos n = B.take n (B.drop pos body)
        number pos = B.foldl' (\a w -> a*256 + fromIntegral w) 0 (field pos 8) :: Word64
        point = Point (number 4) (number 12) (field 20 32)
        b = fromIntegral (B.index body 84)
    if field 0 4 /= "CCS1" || digest /= C.hashBytes body || b `notElem` banks
      then pure Nothing
      else pure $ Just (Manifest point (field 52 32) b (toInteger (number 85)) (B.drop 93 body))

-- | Never silently fall back to an older point. An unmatched checkpoint
-- requires an explicit rollback or a rebuild from the ledger.
withRecovered :: FilePath -> Point -> C.Digest -> (Store -> IO a) -> IO a
withRecovered dir expected root = locked dir $ do
  choices <- forM [0,1] $ \i -> do
    m <- readManifest dir i
    pure (i,m)
  case [(i,b,n,offsets) | (i,Just (Manifest pt r b n offsets)) <- choices,
                          expected == pt, root == r] of
    [] -> fail "no matching UTxO checkpoint"
    (i,b,n,offsets):_ -> do
      size <- getFileSize (bankPath dir b)
      when (size < n) $ fail "truncated UTxO checkpoint"
      bracketOnError (openBinaryFile (bankPath dir b) ReadWriteMode) hClose $ \h -> do
        index <- C.restoreFile h n offsets root
        pure $! Live b i h index 0 Nothing

currentRoot :: Store -> IO C.Digest
currentRoot (Store _ ref) = C.fileRoot . tree <$> readIORef ref

entries :: Store -> IO Int
entries (Store _ ref) = C.fileCount . tree <$> readIORef ref

pendingBytes :: Store -> IO Int
pendingBytes (Store _ ref) = pending <$> readIORef ref

proof :: Store -> ByteString -> IO (Maybe ByteString)
proof (Store _ ref) k = readIORef ref >>= (\s -> C.fileProof (tree s) k)

seed :: Store -> [(ByteString,ByteString)] -> IO ()
seed (Store _ ref) batch = do
  s <- readIORef ref
  t <- C.insertFileBatch (tree s) batch >>= either fail pure
  writeIORef ref $! s { tree = t, pending = 0 }

-- | Apply the net edits of one validated block before checking flush limits.
stage :: Store -> M.Map ByteString (Maybe ByteString) -> IO ()
stage (Store _ ref) delta = do
  s <- readIORef ref
  (result,n) <- C.stageMeasured (tree s) delta
  t <- either fail pure result
  let step (Transfer b h c) = Transfer b h <$> C.copyStep h c
  progress <- traverse step (copying s)
  writeIORef ref $! s { tree = t, pending = pending s + n, copying = progress }

diskUsage :: FilePath -> IO Integer
diskUsage dir = fmap sum $ forM paths $ \p -> do
  exists <- doesFileExist p
  if exists then getFileSize p else pure 0
  where paths = map (bankPath dir) banks ++ map (manifestPath dir) [0,1] ++ [dir </> "next"]

-- | Publish a checkpoint after synchronizing its data. The previous version
-- remains valid until the next successful publish. The limit is stale bytes
-- in the active bank. Zero compacts whenever any dead records remain.
checkpoint :: Store -> Point -> Integer -> IO Stats
checkpoint = publishCheckpoint False

-- | Schedule a copy after exceeding the stale budget. Publish the new
-- bank on the first checkpoint following 512 more calls to 'stage'.
incrementalCheckpoint :: Store -> Point -> Integer -> IO Stats
incrementalCheckpoint = publishCheckpoint True

publishCheckpoint :: Bool -> Store -> Point -> Integer -> IO Stats
publishCheckpoint gradual (Store dir ref) point@(Point _ _ block) budget = mask_ $ do
  unless (B.length block == 32 && budget >= 0) $ fail "invalid checkpoint parameters"
  s <- readIORef ref
  let nextSlot = 1 - slot s
      tmp = dir </> "next"
      publish b h index progress writes = do
        let next = Live b nextSlot h index 0 progress
        hFlush h
        sync (bankPath dir b)
        size <- hFileSize h
        bytes <- encode point next size
        B.writeFile tmp bytes
        sync tmp
        sync dir
        high <- diskUsage dir
        renameFile tmp (manifestPath dir nextSlot)
        sync dir
        pure (next,size,high,writes)
      newBank reserved action = do
        let b = head [i | i <- banks, i `notElem` reserved]
        bracketOnError (openBinaryFile (bankPath dir b) ReadWriteMode) hClose $ \h -> do
          hSetFileSize h 0
          action b h
      stale size = size - toInteger (C.fileCount (tree s)) * 66 > budget
  (next,size,high,writes) <- case copying s of
    Just (Transfer b h c) | C.copyReady c -> do
      index <- C.finishCopy h c (tree s)
      publish b h index Nothing 0
    _ -> do
      before <- hFileSize (handle s)
      flushed <- C.flushFile (tree s)
      end <- hFileSize (handle s)
      case copying s of
        Nothing | not gradual && stale end -> do
          other <- readManifest dir nextSlot
          let reserved = case other of
                Just (Manifest _ _ old _ _) -> [bank s,old]
                Nothing -> [bank s]
          newBank reserved $ \b h -> do
            index <- C.compactFile h flushed
            publish b h index Nothing (end-before)
        progress -> publish (bank s) (handle s) flushed progress (end-before)
  writeIORef ref next
  let rotated = bank next /= bank s
      reserved = bank s : bank next : [b | Transfer b _ _ <- maybe [] pure (copying next)]
      retire = forM_ banks $ \i -> when (i `notElem` reserved) $ do
        let path = bankPath dir i
        exists <- doesFileExist path
        when exists $ removeFile path
  retire `finally` when rotated (hClose (handle s))
  case copying next of
    Nothing | gradual && stale size -> newBank reserved $ \b h ->
      writeIORef ref $! next { copying = Just (Transfer b h (C.startCopy (tree next))) }
    _ -> pure ()
  used <- diskUsage dir
  pure $ Stats rotated writes size used high
