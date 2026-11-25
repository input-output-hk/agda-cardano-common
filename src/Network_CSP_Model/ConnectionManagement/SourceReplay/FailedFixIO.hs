-- GHC IO control for an escaped field of the recursive tuple in inbound CM.
module Main where

import Control.Concurrent.Async (asyncThreadId, withAsync)
import GHC.IO.Exception (FixIOException (..))
import Control.Exception
import Control.Monad (unless)
import Control.Monad.Fix (mfix)
import Data.IORef

probe :: Bool -> IO ()
probe failBeforeReturn = withAsync (pure ()) $ \old -> do
  entry <- newIORef old
  result <- try $ mfix $ \ ~(tid, ()) -> do
    writeIORef entry tid
    if failBeforeReturn then ioError (userError "before birth") else pure (old, ())
  case (failBeforeReturn, result) of
    (True, Left err) | err == userError "before birth" -> pure ()
    (False, Right _) -> pure ()
    _ -> fail "unexpected fixIO body outcome"
  forced <- try $ uninterruptibleMask_ (readIORef entry >>= evaluate . asyncThreadId)
  case (failBeforeReturn, forced) of
    (True, Left FixIOException) -> putStrLn "abandoned field: FixIOException"
    (False, Right tid) -> unless (tid == asyncThreadId old) (fail "wrong resolved thread")
    _ -> fail "unexpected force outcome"

main :: IO ()
main = probe False >> probe True
