{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- Load in the ouroboros-network framework-sim-tests component.
module Main where

import Control.Concurrent.Class.MonadSTM.Strict (MonadLabelledSTM, MonadTraceSTM, atomically, newTBQueueIO, retry)
import Control.Monad (unless, void)
import Control.Monad.Class.MonadSay (MonadSay)
import Control.Monad.Fix (MonadFix)
import Control.Monad.Class.MonadAsync (withAsync)
import Control.Monad.Class.MonadThrow (bracket, throwIO)
import Control.Monad.Class.MonadTime.SI (DiffTime, diffTime, getMonotonicTime)
import Control.Monad.Class.MonadTimer.SI (MonadDelay, threadDelay)
import Control.Monad.IOSim (IOSim, runSimOrThrow)
import Control.Tracer (nullTracer)
import qualified Data.Map.Strict as Map
import Data.Typeable (Typeable)
import qualified Network.Mux.Bearer as Mux
import qualified Network.Socket as Socket
import Data.Proxy (Proxy (..))
import Network.Mux.Bearer.Queues (QueueChannel (..), queueChannelAsBearer)
import Network.Mux.Types (SDUSize (..))
import Ouroboros.Network.ConnectionHandler (HandlerError (..))
import qualified Ouroboros.Network.ConnectionManager.State as State
import Ouroboros.Network.ConnectionManager.Types
import Ouroboros.Network.IOManager (withIOManager)
import Ouroboros.Network.Util (PrettyShow)
import Ouroboros.Network.DiffusionMode
import Ouroboros.Network.Driver.Limits (ProtocolLimitFailure (..))
import Ouroboros.Network.Protocol.Handshake
import Ouroboros.Network.Protocol.Handshake.Unversioned
import Ouroboros.Network.Server.RateLimiting (AcceptedConnectionsLimit (..))
import qualified Ouroboros.Network.Snocket as S
import Simulation.Network.Snocket (makeFDBearer, noAttenuation, withSnocket)
import System.Random (mkStdGen)
import Test.Ouroboros.Network.ConnectionManager.Experiments
import Test.Ouroboros.Network.ConnectionManager.Timeouts (Timeouts, ioTimeouts, simTimeouts)

data Outcome = Negotiated | Deadline String | Unexpected String deriving (Eq, Show)

handshakeArgs :: HandshakeArguments () UnversionedProtocol UnversionedProtocolData (IOSim s)
handshakeArgs = HandshakeArguments
  { haHandshakeTracer = nullTracer
  , haBearerTracer = nullTracer
  , haHandshakeCodec = unversionedHandshakeCodec
  , haVersionDataCodec = unversionedProtocolDataCodec
  , haAcceptVersion = acceptableVersion
  , haQueryVersion = queryVersion
  , haTimeLimits = timeLimitsHandshake
  }

-- Use two real handshake peers and vary only when the responder starts.
handshake :: DiffTime -> IOSim s (Outcome, DiffTime)
handshake responseDelay = do
  inbound <- newTBQueueIO 8
  outbound <- newTBQueueIO 8
  let bearer rx tx = queueChannelAsBearer (SDUSize 4096) (QueueChannel rx tx)
      versions = unversionedProtocol ()
      responder = do
        threadDelay responseDelay
        void (runHandshakeServer (bearer outbound inbound) () handshakeArgs versions)
  withAsync responder $ \_ -> do
    start <- getMonotonicTime
    result <- runHandshakeClient (bearer inbound outbound) () handshakeArgs versions
    end <- getMonotonicTime
    let outcome = case result of
          Right HandshakeNegotiationResult{} -> Negotiated
          Right HandshakeQueryResult{} -> Unexpected "query"
          Left (HandshakeProtocolLimit (ExceededTimeLimit state)) -> Deadline (show state)
          Left err -> Unexpected (show err)
    pure (outcome, diffTime end start)

-- Observe the public caller result and live map before leaving the CM scope.
acquisition :: forall m fd addr.
               ( ConnectionManagerMonad m, MonadDelay m, MonadFix m, MonadLabelledSTM m, MonadTraceSTM m
               , MonadSay m, Ord addr, PrettyShow addr, Typeable addr
               )
            => Timeouts -> S.Snocket m fd addr -> Mux.MakeBearer m fd
            -> S.AddressFamily addr -> addr -> m (Outcome, DiffTime, Bool)
acquisition timeouts snock makeBearer family bindAddr =
  bracket (S.open snock family) (S.close snock) $ \listener -> do
    S.bind snock listener bindAddr
    S.listen snock listener
    addr <- S.getLocalAddr snock listener
    let silentPeer = do
          (accepted, _) <- S.accept snock listener >>= S.runAccept
          case accepted of
            S.Accepted fd _ -> bracket (pure fd) (S.close snock) (\_ -> atomically retry)
            S.AcceptFailure err -> throwIO err
    supply <- atomically (State.newConnStateIdSupply (Proxy @m))
    requests <- oneshotNextRequests (ClientAndServerData (0 :: Int) [] [] [])
    withAsync silentPeer $ \_ ->
      withInitiatorOnlyConnectionManager "client" timeouts nullTracer nullTracer (mkStdGen 0)
        snock makeBearer supply Nothing requests timeLimitsHandshake
        (AcceptedConnectionsLimit maxBound maxBound 0) $ \cm -> do
          start <- getMonotonicTime
          result <- acquireOutboundConnection cm InitiatorOnlyDiffusionMode addr Outbound
          end <- getMonotonicTime
          empty <- atomically (null <$> readState cm)
          let outcome = case result of
                Disconnected _ (ConnectionHandlerError (HandleHandshakeClientError
                  (HandshakeProtocolLimit (ExceededTimeLimit state)))) -> Deadline (show state)
                Disconnected _ err -> Unexpected (show err)
                Connected{} -> Negotiated
          pure (outcome, diffTime end start, empty)

expect :: (Eq a, Show a) => String -> a -> a -> IO ()
expect label expected actual = do
  putStrLn (label ++ " => " ++ show actual)
  unless (actual == expected) (fail ("expected " ++ show expected))

main :: IO ()
main = do
  expect "responder starts at 9s" (Negotiated, 9) (runSimOrThrow (handshake 9))
  expect "responder starts at 11s" (Deadline "SingConfirm", 10) (runSimOrThrow (handshake 11))
  let simulated :: IOSim s (Outcome, DiffTime, Bool)
      simulated = withSnocket nullTracer noAttenuation Map.empty $ \snock _ ->
        acquisition simTimeouts snock makeFDBearer S.TestFamily (S.TestAddress (0 :: Int))
  expect "silent peer, simulated CM" (Deadline "SingConfirm", 10, True) (runSimOrThrow simulated)
  (reason, elapsed, empty) <- withIOManager $ \manager ->
    acquisition ioTimeouts (S.socketSnocket manager) Mux.makeSocketBearer
      (S.SocketFamily Socket.AF_INET) (Socket.SockAddrInet 0 (Socket.tupleToHostAddress (127, 0, 0, 1)))
  putStrLn ("silent peer, loopback CM elapsed => " ++ show elapsed)
  expect "silent peer, loopback CM" (Deadline "SingConfirm", True) (reason, empty)
