{-# LANGUAGE DataKinds, GADTs, LambdaCase, RankNTypes, ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies, TypeOperators #-}

-- Controlled experiments against unchanged pinned peer/driver source modules.
-- The callbacks and in-memory transport are fixtures, not the whole node wiring.
module Main where

import qualified Control.Concurrent.Async as Async
import qualified Control.Concurrent.STM as STM
import Control.Concurrent (myThreadId)
import Control.Exception (SomeException, displayException, try)
import Control.Monad (unless, when, forM_, void)
import Control.Tracer (Tracer, mkTracer)
import Data.List (intercalate, isInfixOf)
import System.Environment (getArgs)
import System.Timeout (timeout)
import System.IO (hFlush, stdout)
import LeiosDemoOnlyTestNotify
import Network.TypedProtocol.Core
import Network.TypedProtocol.Peer
import Ouroboros.Network.Channel (Channel (..), createConnectedChannels)
import Ouroboros.Network.Driver.Limits (TraceSendRecv (..), runPipelinedPeerWithLimits)
import Network.TypedProtocol.Codec (AnyMessage (..))
import Ouroboros.Network.Util.ShowProxy (ShowProxy (..))

-- A test point keeps hash and slot separate in every recorded payload.
instance ShowProxy (Int, Int) where
  showProxy _ = "FixturePoint"

type P = LeiosNotify (Int, Int) Int Int
type Reply = Message P StBusy StIdle

-- Modes choose barriers around the original driver hooks, never message rewrites.
data Mode = IdleQuit | CancelNext | DelayedSend | SelectedNormal | BeforeFlag | Excessive
          | AtCapacity | Publication
  deriving (Eq, Show)

data Entry = Entry String String String String
  deriving (Eq, Show)

data Lab = Lab
  { entries :: STM.TVar [Entry]
  , stopRequested :: STM.TVar Bool
  , decisions :: STM.TVar Int
  , credits :: STM.TVar Int
  , admitted :: STM.TVar Int
  , notifications :: STM.TQueue Reply
  , permitNext :: STM.TVar Bool
  , selected :: STM.TMVar ()
  , permitCommit :: STM.TMVar ()
  , flagPublished :: STM.TMVar ()
  , receiverHeld :: STM.TVar Bool
  , permitPublication :: STM.TMVar ()
  , mode :: Mode
  , requestBudget :: Int
  }

newLab :: Mode -> Int -> IO Lab
newLab m budget = Lab <$> STM.newTVarIO [] <*> STM.newTVarIO False
  <*> STM.newTVarIO 0 <*> STM.newTVarIO 0 <*> STM.newTVarIO 0
  <*> STM.newTQueueIO <*> STM.newTVarIO False <*> STM.newEmptyTMVarIO
  <*> STM.newEmptyTMVarIO <*> STM.newEmptyTMVarIO <*> STM.newTVarIO False
  <*> STM.newEmptyTMVarIO <*> pure m <*> pure budget

-- Sequence numbers are assigned atomically at the actual fixture logging point.
emit :: Lab -> String -> String -> String -> IO ()
emit lab actor kind payload = do
  tid <- show <$> myThreadId
  STM.atomically $ STM.modifyTVar' (entries lab) (++ [Entry actor kind payload tid])

has :: Lab -> String -> String -> String -> STM.STM Bool
has lab actor kind payload = any match <$> STM.readTVar (entries lab)
  where match (Entry a k p _) = (a, k, p) == (actor, kind, payload)

await :: Lab -> String -> String -> String -> IO ()
await lab actor kind payload = STM.atomically $ has lab actor kind payload >>= STM.check

message :: Message P st st' -> String
message = \case
  MsgLeiosNotificationRequestNext -> "RequestNext"
  MsgQuit -> "Quit"
  MsgDone -> "Done"
  MsgCanceled -> "Canceled"
  MsgLeiosBlockOffer (hash, slot) size -> intercalate ":" ["Offer", show hash, show slot, show size]
  MsgLeiosBlockAnnouncement x -> "Announcement:" ++ show x
  MsgLeiosBlockTxsOffer (hash, slot) -> intercalate ":" ["TxsOffer", show hash, show slot]
  MsgLeiosVotes xs -> "Votes:" ++ show xs

sample :: Reply
sample = MsgLeiosBlockOffer (43, 47) 53

-- Fixed-depth results are script-controlled. Blocking after the budget is deliberate;
-- this is not execution of the production governor/forecast callback itself.
checkDone :: Lab -> STM.STM (Either () Int)
checkDone lab = do
  stop <- STM.readTVar (stopRequested lab)
  if stop then pure (Left ()) else if mode lab `elem` [AtCapacity, Publication]
    then pure (Right 1000) else do
    n <- STM.readTVar (decisions lab)
    STM.check (n < requestBudget lab)
    STM.writeTVar (decisions lab) (n + 1)
    pure (Right 1000)

-- Controlled admission mirrors the production equality guard; no eligibility is assumed.
incr :: Lab -> IO WhetherExcessiveRequests
incr lab = do
  result <- STM.atomically $ do
    free <- STM.readTVar (credits lab)
    if free == 1000 then pure ExcessiveRequests else do
      STM.writeTVar (credits lab) (free + 1)
      STM.modifyTVar' (admitted lab) (+ 1)
      pure NotExcessiveRequests
  emit lab "server" "Callback" $ case result of
    ExcessiveRequests -> "ExcessiveRequests"
    NotExcessiveRequests -> "Admitted"
  pure result

-- Eligibility is a supplied input. Enqueue consumes one free credit; next is FIFO.
offer :: Lab -> Reply -> IO ()
offer lab reply = do
  STM.atomically $ do
    free <- STM.readTVar (credits lab)
    unless (free > 0) $ error "fixture: offer without free credit"
    STM.writeTVar (credits lab) (free - 1)
    STM.writeTQueue (notifications lab) reply
  emit lab "environment" "Input" (message reply)

next :: Lab -> STM.STM Reply
next lab = do
  STM.readTVar (permitNext lab) >>= STM.check
  STM.readTQueue (notifications lab)

-- These barriers are inside tracer callbacks, after the original channel operation.
tracer :: Lab -> String -> Tracer IO (TraceSendRecv P)
tracer lab actor = mkTracer $ \event -> do
  let (kind, payload) = case event of
        TraceSendMsg (AnyMessage msg) -> ("Send", message msg)
        TraceRecvMsg (AnyMessage msg) -> ("Recv", message msg)
      waitFor a k p = await lab a k p
  when (mode lab == DelayedSend && actor == "client" && kind == "Send" && payload == "RequestNext") $
    waitFor "client" "Recv" (message sample)
  when (mode lab == DelayedSend && actor == "server" && kind == "Send" && payload == message sample) $
    waitFor "client" "Send" "RequestNext"
  when (mode lab /= DelayedSend && mode lab /= Excessive && actor == "server" && kind == "Recv" && payload == "RequestNext") $
    waitFor "client" "Send" "RequestNext"
  when (actor == "server" && kind == "Recv" && payload == "Quit") $
    waitFor "client" "Send" "Quit"
  when (actor == "client" && kind == "Recv" && payload == "Canceled") $
    waitFor "server" "Send" "Canceled"
  when (mode lab == SelectedNormal && actor == "client" && kind == "Recv" && payload == message sample) $
    waitFor "server" "Send" (message sample)
  when (actor == "server" && kind == "Send" && payload == "Done") $
    waitFor "client" "Recv" "Done"
  emit lab actor kind payload

-- Wrapping the main peer observes the actual Quit Effect after it sets quitVar.
-- BeforeFlag additionally blocks before that Effect; neither its body nor result changes.
observe :: Lab -> Peer P AsServer pl st IO a -> Peer P AsServer pl st IO a
observe lab = go
  where
  go :: Peer P AsServer pl' st' IO b -> Peer P AsServer pl' st' IO b
  go (Effect k) = Effect (go <$> k)
  go (Done proof value) = Done proof value
  go (Yield proof msg k) = Yield proof msg (go k)
  go (Await proof k) = Await proof $ \msg -> onReceive msg (k msg)
  go (YieldPipelined proof msg receiver k) = YieldPipelined proof msg receiver (go k)
  go (Collect alternative k) = Collect (go <$> alternative) (go . k)
  go (AwaitLookahead proof sender k) = AwaitLookahead proof sender $ \msg -> onReceive msg (k msg)
  go (FlushSender alternative k) = FlushSender (go <$> alternative) (go k)

  onReceive :: Message P s t -> Peer P AsServer pl' t IO b -> Peer P AsServer pl' t IO b
  onReceive MsgQuit (Effect k) = Effect $ do
    when (mode lab == BeforeFlag) $ do
      emit lab "server" "Hook" "BeforeQuitEffect"
      await lab "controller" "Release" "QuitEffect"
    result <- k
    emit lab "server" "Hook" "QuitEffectCompleted"
    STM.atomically $ void $ STM.tryPutTMVar (flagPublished lab) ()
    pure (go result)
  onReceive _ k = go k

-- Blocking after the sender selected an exact packet precedes channel commit/Send.
outbound :: Lab -> Channel IO (AnyMessage P) -> Channel IO (AnyMessage P)
outbound lab channel = channel { send = \packet@(AnyMessage msg) -> do
  when (mode lab == SelectedNormal && message msg == message sample) $ do
    emit lab "server" "Hook" "SelectedNormalBeforeCommit"
    STM.atomically $ void $ STM.tryPutTMVar (selected lab) ()
    STM.atomically $ STM.readTMVar (permitCommit lab)
  send channel packet }

-- The normal handler is a successful controlled callback, not a ledger validator.
handler :: Lab -> IO (Reply -> IO ())
handler lab = pure $ \reply -> emit lab "client" "Handler" (message reply)

runClient :: Lab -> Channel IO (AnyMessage P) -> IO ()
runClient lab channel = void $ runPipelinedPeerWithLimits (tracer lab "client")
  codecLeiosNotifyId byteLimitsLeiosNotify timeLimitsLeiosNotify channel
  (toLeiosNotifyClientPeerPipelined (observeClient lab
    (leiosNotifyClientPeerPipelined (checkDone lab) (handler lab))))

-- Instrumentation pauses after the original handler/arrived Effect, before its
-- ReceiverDone is returned to the real driver's result-publication path.
observeClient :: Lab -> Peer P AsClient pl st IO a -> Peer P AsClient pl st IO a
observeClient lab = go
  where
  go :: Peer P AsClient pl' st' IO b -> Peer P AsClient pl' st' IO b
  go (Effect k) = Effect (go <$> k)
  go (Done proof value) = Done proof value
  go (Yield proof msg k) = Yield proof msg (go k)
  go (Await proof k) = Await proof (go . k)
  go (YieldPipelined proof msg receiver k) = YieldPipelined proof msg (observeReceiver receiver) (go k)
  go (Collect Nothing k) | mode lab == Publication = Effect $ do
    stopping <- STM.readTVarIO (stopRequested lab)
    unless stopping $ emit lab "client" "Hook" "BlockingCollectSelected"
    pure (Collect Nothing (go . k))
  go (Collect alternative k) = Collect (go <$> alternative) (go . k)
  go (AwaitLookahead proof sender k) = AwaitLookahead proof sender (go . k)
  go (FlushSender alternative k) = FlushSender (go <$> alternative) (go k)

  observeReceiver :: Receiver P AsClient s t IO c -> Receiver P AsClient s t IO c
  observeReceiver (ReceiverDone result) = ReceiverDone result
  observeReceiver (ReceiverAwait proof k) = ReceiverAwait proof (observeReceiver . k)
  observeReceiver (ReceiverEffect k) = ReceiverEffect $ do
    result <- k
    case result of
      ReceiverDone _ | mode lab == Publication -> do
        first <- STM.atomically $ do
          held <- STM.readTVar (receiverHeld lab)
          STM.writeTVar (receiverHeld lab) True
          pure (not held)
        when first $ do
          emit lab "client" "Hook" "ArrivedBeforePublication"
          STM.atomically $ STM.readTMVar (permitPublication lab)
      _ -> pure ()
    pure (observeReceiver result)

runServer :: Lab -> Channel IO (AnyMessage P) -> IO ()
runServer lab channel = do
  PeerLookaheadFixedSender sender peer <- leiosNotifyServerPeerLookahead (incr lab) (next lab)
  void $ runLookaheadFixedSenderPeerWithLimits (tracer lab "server")
    codecLeiosNotifyId byteLimitsLeiosNotify timeLimitsLeiosNotify (outbound lab channel)
    (PeerLookaheadFixedSender sender (observe lab peer))

requestStop :: Lab -> IO ()
requestStop lab = do
  emit lab "controller" "Input" "Terminate"
  STM.atomically $ STM.writeTVar (stopRequested lab) True

-- Each schedule releases only after an observed source/driver boundary, without sleeps.
control :: Lab -> IO ()
control lab = case mode lab of
  IdleQuit -> requestStop lab
  CancelNext -> admittedCount 1 >> requestStop lab
  DelayedSend -> do
    admittedCount 1
    offer lab sample
    enableNext
    await lab "server" "Send" (message sample)
    await lab "client" "Handler" (message sample)
  SelectedNormal -> do
    admittedCount 1
    offer lab sample
    enableNext
    STM.atomically $ STM.readTMVar (selected lab)
    requestStop lab
    STM.atomically $ STM.readTMVar (flagPublished lab)
    emit lab "controller" "Release" "SelectedNormalCommit"
    STM.atomically $ STM.putTMVar (permitCommit lab) ()
  BeforeFlag -> do
    admittedCount 2
    offer lab sample
    offer lab (MsgLeiosBlockTxsOffer (59, 61))
    requestStop lab
    await lab "server" "Hook" "BeforeQuitEffect"
    enableNext
    await lab "server" "Send" "TxsOffer:59:61"
    emit lab "controller" "Release" "QuitEffect"
  AtCapacity -> admittedCount 1000 >> requestStop lab
  Publication -> do
    admittedCount 1000
    offer lab sample
    enableNext
    await lab "client" "Hook" "ArrivedBeforePublication"
    await lab "client" "Hook" "BlockingCollectSelected"
    requestStop lab
    STM.atomically $ has lab "client" "Send" "Quit" >>= STM.check . not
    emit lab "controller" "Hook" "StopPendingPublication"
    STM.atomically $ STM.putTMVar (permitPublication lab) ()
  Excessive -> pure ()
  where
    admittedCount n = STM.atomically $ STM.readTVar (admitted lab) >>= STM.check . (>= n)
    enableNext = STM.atomically $ STM.writeTVar (permitNext lab) True

-- Async scopes cancel deliberately interrupted prefixes and propagate worker failures.
experiment :: Lab -> IO ()
experiment lab = do
  (clientChannel, serverChannel) <- createConnectedChannels
  case mode lab of
    Excessive -> Async.withAsync (runServer lab serverChannel) $ \server -> do
      forM_ [1..1001 :: Int] $ \_ -> send clientChannel (AnyMessage MsgLeiosNotificationRequestNext)
      result <- Async.waitCatch server
      case result of
        Left exception | "MkExnLeiosNotifyExcessiveRequests" `isInfixOf` displayException exception ->
          emit lab "server" "Outcome" "ExcessiveRequestsException"
        _ -> error "expected pinned admission exception"
    _ -> do
      when (mode lab == IdleQuit) $ requestStop lab
      Async.withAsync (runServer lab serverChannel) $ \server ->
        Async.withAsync (runClient lab clientChannel) $ \client -> do
          -- Failure of either peer interrupts a controller waiting on its barriers.
          Async.link server
          Async.link client
          let execute = do
                unless (mode lab == IdleQuit) $ control lab
                if mode lab == DelayedSend then emit lab "controller" "Outcome" "InterruptedPrefix"
                  else Async.wait client >> Async.wait server >> emit lab "controller" "Outcome" "BothDone"
          execute

dump :: String -> Lab -> IO ()
dump name lab = do
  rows <- STM.readTVarIO (entries lab)
  forM_ (zip [0 :: Int ..] rows) $ \(n, Entry actor kind payload thread) ->
    putStrLn $ intercalate "\t" [name, show n, actor, kind, payload, thread]
  free <- STM.readTVarIO (credits lab)
  putStrLn $ intercalate "\t" [name, show (length rows), "controller", "FinalCredit", show free, "main"]
  hFlush stdout

main :: IO ()
main = do
  args <- getArgs
  let cases = [("idle-quit", IdleQuit, 0), ("cancel-blocked-next", CancelNext, 1),
               ("delayed-send-prefix", DelayedSend, 1), ("selected-normal", SelectedNormal, 1),
               ("before-quit-flag", BeforeFlag, 2), ("excessive", Excessive, 0),
               ("terminate-at-capacity", AtCapacity, 1000), ("arrived-before-publication", Publication, 1000)]
  forM_ cases $ \(name, m, budget) -> when (null args || name `elem` args) $ do
    lab <- newLab m budget
    result <- timeout (10 * 1000000) (try (experiment lab) :: IO (Either SomeException ()))
    dump name lab
    case result of
      Just (Right ()) -> putStrLn (name ++ "\tPASS")
      Just (Left exception) -> error (name ++ ": " ++ displayException exception)
      Nothing -> error (name ++ ": schedule timed out (fixture failure, not protocol verdict)")
