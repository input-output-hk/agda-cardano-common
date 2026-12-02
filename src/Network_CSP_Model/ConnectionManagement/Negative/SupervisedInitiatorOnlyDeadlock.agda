{-# OPTIONS --guardedness #-}

-- An initiator-only CM can initialize the combined Server, which then
-- waits for an inbound governor that its mode cannot deactivate.
module ConnectionManagement.Negative.SupervisedInitiatorOnlyDeadlock where

open import ConnectionManagement.Negative.InboundCleanLifecycleSupport using (snapshot; capability; settings; module F)
open import ConnectionManagement.Domain using (ErrorId; errorId)
open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; _++_; length; map)
open import Data.Maybe using (Maybe; just; nothing; from-just)
open import Function using (case_of_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)
open import Process_Trees using (ExtI)
import ConnectionManagement.Machine as Machine
import ConnectionManagement.OutboundMachine as CM
import ConnectionManagement.OutboundHandlerSupervision as Physical
import ConnectionManagement.HandlerSupervision as H
import ConnectionManagement.State as Shared
import ConnectionManagement.Rules.IGRegistration as IG
import ConnectionManagement.Rules.Server as Admission
import ConnectionManagement.Rules.HandshakeContinuation as Handshake
import ConnectionManagement.Rules.MuxStartup as Startup
import ConnectionManagement.Rules.MuxEgress as Egress
import ConnectionManagement.Rules.OutboundAcquire as Acquire
import ConnectionManagement.Rules.OutboundRelease as Release
import ConnectionManagement.Rules.PoolRelays as Relays
import ConnectionManagement.Negative.PeerSupervisionScenarios as Scopes
import ConnectionManagement.Negative.GovernorPool as GovernorFixture
import ConnectionManagement.Negative.MuxPublicationInboundFixtures as I
import ConnectionManagement.CSP.SupervisedBehavior as Behavior
import ConnectionManagement.MuxPublicationUnwind as Publication
import ConnectionManagement.PeerContext as Context

module B = Behavior I.bearerClosed GovernorFixture.classify capability
module O = B.O
module V = O.V
module K = B.K
module E = B.E
module S = B.S
module N = Publication I.bearerClosed
module P = N.P
module C = Context GovernorFixture.classify
open import Semantics.Deadlock {E = B.R.B.Channel} {I = ExtI B.R.B.Channel} using (DeadlockFree)

-- Use the model initializer with the same empty state and zero targets as
-- the responder fixture, changing only the mode.
configuration : CM.Configuration
configuration = CM.initial (Machine.initial Shared.noResponderMode F.empty)

start : V.Runtime
start = snapshot (from-just (V.initialize configuration settings))

initialized : V.initialize configuration settings ≡ just start
initialized = refl

-- A successful replay certifies the exact list of executed events.
replay : List V.Event → V.Runtime → Maybe V.Runtime
replay [] s = just s
replay (a ∷ as) s with V.advance a s
... | nothing = nothing
... | just t = replay as t

certify : ∀ as s {t} → replay as s ≡ just t → V.Runs s as t
certify [] s refl = V.stop
certify (a ∷ as) s eq with V.advance a s in edge
... | nothing = case eq of λ ()
... | just t = V.more {a = a} edge (certify as t eq)

server : E.Action → V.Event
server a = V.dispatch (K.serverStep a)

scope : S.ScopeAction → V.Event
scope a = server (E.run (S.scope a))

closePeers : List V.Event
closePeers = map (λ a → V.dispatch (K.peerStep a)) Scopes.outerActions

closedPeerContext : V.Runtime → V.Runtime
closedPeerContext s = record s { base = record (V.base s) { context = closed } }
  where
  closed = record (C.capture Scopes.outer26)
    { subsystem = C.subsystem (K.context (V.base s)) }

afterPeers : V.Runtime
afterPeers = closedPeerContext start

-- Seal the independent writer before testing global disablement.
err : ErrorId
err = errorId 0

closeServer : List V.Event
closeServer = V.dispatch (V.physicalAction (P.writerSeal err)) ∷
  map scope (S.returnAction ∷ S.publishActionResult ∷ S.selectActionWinner ∷
    S.requestAcceptCancel ∷ S.deliverAcceptAtWait ∷ S.closeListener ∷
    S.publishAcceptResult ∷ S.joinAccept ∷ S.traceStopped ∷ S.cancelJoinReturnedAction ∷
    S.requestIGCancel ∷ []) ++ (server (E.receive E.loopBoundary err) ∷ [])

schedule-length : length (closePeers ++ closeServer) ≡ 39
schedule-length = refl

waiting : V.Runtime
waiting = record afterPeers { base = record (V.base afterPeers)
  { server = E.igExitState
    (record (S.setSource sealed (E.base (K.server (V.base start))))
      { stage = S.igCancelRequested; listenerOpen = false; ig = S.igCaught })
    (E.caughtExit (E.receipt E.loopBoundary err nothing)) } }
  where
  sealed : CM.Configuration
  sealed = record configuration { core = record (CM.core configuration)
    { inboundGovernor = record IG.initial
      { execution = record (IG.execution IG.initial) { dbSealed = just err } } } }

append : ∀ {s t u as bs} → V.Runs s as t → V.Runs t bs u → V.Runs s (as ++ bs) u
append V.stop right = right
append (V.more edge left) right = V.more edge (append left right)

abstract
  reached-wait : V.Runs start (closePeers ++ closeServer) waiting
  reached-wait = append (certify closePeers start {t = afterPeers} refl)
    (certify closeServer afterPeers {t = waiting} refl)

-- The catch has been entered and the deactivation command is refused.
waiting-for-ig : B.stage waiting ≡ S.igCancelRequested
waiting-for-ig = refl

ig-caught : S.ig (E.base (K.server (V.base waiting))) ≡ S.igCaught
ig-caught = refl

deactivate-refused : V.advance (scope S.deactivateIG) waiting ≡ nothing
deactivate-refused = refl

outerStart outerWait : O.Outer
outerStart = O.outer start (Relays.initial false)
outerWait = O.outer waiting (Relays.initial false)

abstract
  reached-outer-wait : O.Executes outerStart (map O.innerAct (closePeers ++ closeServer)) outerWait
  reached-outer-wait = B.R.B.lift-run nothing reached-wait

-- Classify all the actions at this concrete residual. Store misses and the
-- caught governor's mode reduce the false guards directly in the dispatcher.
exit-at-wait : E.State
exit-at-wait = K.server (V.base waiting)

wrap-server : S.Action → E.Action
wrap-server a = E.run a

wrap-publication : N.Action → E.Action
wrap-publication a = wrap-server (S.run a)

wrap-catch : N.C.Action → E.Action
wrap-catch a = wrap-publication (N.run a)

wrap-delta : N.D.Action → E.Action
wrap-delta a = wrap-catch (N.C.run a)

wrap-startup : N.R.Action → E.Action
wrap-startup a = wrap-delta (N.D.run a)

wrap-exit-cancellation : N.D.X.Action → E.Action
wrap-exit-cancellation a = wrap-startup (N.R.run a)

wrap-handler-exit : N.W.Action → E.Action
wrap-handler-exit a = wrap-exit-cancellation (N.D.X.run a)

wrap-group : N.G.Action → E.Action
wrap-group a = wrap-handler-exit (N.W.run a)

wrap-monitor : N.M.Action → E.Action
wrap-monitor a = wrap-group (N.G.run a)

wrap-protocol : P.Action → E.Action
wrap-protocol a = wrap-monitor (N.M.run a)

wrap-handler-mux : N.U.Action → E.Action
wrap-handler-mux a = wrap-protocol (P.run a)

wrap-physical : Physical.Action → E.Action
wrap-physical a = wrap-handler-mux (N.U.run a)

wrap-handler : H.Action → E.Action
wrap-handler a = wrap-physical (Physical.handler a)

wrap-source : Machine.Action → E.Action
wrap-source a = wrap-handler (H.run a)

wrap-ig : IG.IGAction → E.Action
wrap-ig a = wrap-source (Machine.igStep a)

-- The two raw caller starts have lower edges, but the outer dispatcher
-- either rejects the raw Server label or requires an open peer scope.
data ExitCase : E.Action → Set where
  refused : ∀ {a} → E.step a exit-at-wait ≡ nothing → ExitCase a
  begin-acquire : ∀ w req → ExitCase (wrap-physical (Physical.outbound (CM.beginAcquire w req)))
  begin-release : ∀ w key → ExitCase (wrap-physical (Physical.outbound (CM.beginRelease w key)))

ig-disabled : ∀ a → E.step (wrap-ig a) exit-at-wait ≡ nothing
ig-disabled (IG.captureTime _) = refl
ig-disabled IG.registerInactivity = refl
ig-disabled IG.selectBatch = refl
ig-disabled IG.readEvent = refl
ig-disabled IG.registerIdleTimer = refl
ig-disabled IG.runResponders = refl
ig-disabled IG.commitDecision = refl
ig-disabled IG.requestFailedStop = refl
ig-disabled IG.finishBatch = refl
ig-disabled IG.pollStopped = refl
ig-disabled IG.restart = refl
ig-disabled IG.deactivateIG = refl
ig-disabled IG.flushOnExit = refl
ig-disabled (IG.expireTimer _) = refl
ig-disabled (IG.installHandle _ _ _ _ _) = refl
ig-disabled (IG.installOutboundHandle _ _ _ _ _) = refl
ig-disabled (IG.monitorCommand _) = refl
ig-disabled (IG.monitorCompletion _) = refl
ig-disabled (IG.sampleTracer _) = refl
ig-disabled (IG.commitTracer _) = refl
ig-disabled (IG.finishStart _) = refl
ig-disabled (IG.forkResponder _) = refl
ig-disabled (IG.finishStop _) = refl
ig-disabled (IG.startOnDemand _ _) = refl
ig-disabled (IG.publishJobResult _ _) = refl
ig-disabled (IG.publishJobOccurrence _ _) = refl
ig-disabled (IG.recordMuxFailure _ _) = refl
ig-disabled (IG.recordMuxStopped _) = refl
ig-disabled (IG.traceMuxDead _) = refl
ig-disabled (IG.takeShutdownCommand _) = refl
ig-disabled (IG.recordMuxStopping _) = refl
ig-disabled (IG.completeMuxStopping _) = refl
ig-disabled (IG.enqueueMuxStop _) = refl
ig-disabled (IG.discardJobOccurrence _ _) = refl
ig-disabled (IG.recordAsyncMuxFailure _ _) = refl
ig-disabled (IG.recordInterruptedMuxFailure _ _) = refl
ig-disabled (IG.traceInterruptedMuxDead _) = refl
ig-disabled (IG.traceGracefulMuxStopped _) = refl
ig-disabled (IG.finishProtocol _ _ _) = refl
ig-disabled (IG.egressStep _ _) = refl
ig-disabled (IG.configureEgress _ _ _ _ _) = refl
ig-disabled (IG.registerCells _) = refl
ig-disabled (IG.retireCells _) = refl
ig-disabled (IG.leiosDb _) = refl

source-disabled : ∀ a → E.step (wrap-source a) exit-at-wait ≡ nothing
source-disabled (Machine.admissionStep _ Admission.take) = refl
source-disabled (Machine.admissionStep _ Admission.countLimit) = refl
source-disabled (Machine.admissionStep _ Admission.allocatePromise) = refl
source-disabled (Machine.admissionStep _ Admission.chooseEntry) = refl
source-disabled (Machine.admissionStep _ Admission.fork) = refl
source-disabled (Machine.admissionStep _ Admission.putMapBack) = refl
source-disabled (Machine.admissionStep _ Admission.readCounters) = refl
source-disabled (Machine.admissionStep _ Admission.restore) = refl
source-disabled (Machine.admissionStep _ Admission.restoreBody) = refl
source-disabled (Machine.admissionStep _ Admission.close) = refl
source-disabled (Machine.admissionStep _ Admission.failFork) = refl
source-disabled (Machine.handshakeStep _ _) = refl
source-disabled (Machine.cleanupStep _ _) = refl
source-disabled (Machine.handlerPublication _ _ _) = refl
source-disabled (Machine.handlerExit _) = refl
source-disabled (Machine.handlerStep _ _) = refl
source-disabled (Machine.igStep a) = ig-disabled a
source-disabled (Machine.remoteStep _) = refl
source-disabled (Machine.releaseStep _) = refl

handler-disabled : ∀ a → E.step (wrap-handler a) exit-at-wait ≡ nothing
handler-disabled (H.run a) = source-disabled a
handler-disabled (H.enterHandshake _) = refl
handler-disabled (H.deliverHandshakeCancellation _ _) = refl
handler-disabled (H.deliverBlockedSetupCancellation _ _) = refl
handler-disabled (H.publishCaught _) = refl
handler-disabled (H.rethrowCaught _) = refl
handler-disabled (H.enterFinalizer _) = refl
handler-disabled (H.finishCleanup _) = refl
handler-disabled (H.publishAsyncResult _) = refl
handler-disabled (H.cleanup _ _) = refl
handler-disabled (H.shutdownStep _) = refl
handler-disabled (H.deliverShutdownHandshake _) = refl
handler-disabled (H.deliverShutdownBlockedSetup _) = refl
handler-disabled (H.deliverShutdownTimeWait _) = refl
handler-disabled H.acknowledgeFinished = refl

acquire-disabled : ∀ w a → E.step (wrap-physical (Physical.outbound (CM.acquire w a))) exit-at-wait ≡ nothing
acquire-disabled _ (Acquire.select _) = refl
acquire-disabled _ Acquire.readCounters = refl
acquire-disabled _ Acquire.newPromise = refl
acquire-disabled _ Acquire.openOK = refl
acquire-disabled _ Acquire.configureOK = refl
acquire-disabled _ Acquire.bindOK = refl
acquire-disabled _ Acquire.connectOK = refl
acquire-disabled _ (Acquire.gotLocal _) = refl
acquire-disabled _ Acquire.updateLocalAddress = refl
acquire-disabled _ Acquire.forkOK = refl
acquire-disabled _ Acquire.commitConnected = refl
acquire-disabled _ Acquire.readResult = refl
acquire-disabled _ Acquire.commitHandshake = refl
acquire-disabled _ Acquire.returnResult = refl
acquire-disabled _ (Acquire.failIO _) = refl
acquire-disabled _ (Acquire.closeFailed _) = refl
acquire-disabled _ Acquire.closeOK = refl
acquire-disabled _ Acquire.removeReservation = refl
acquire-disabled _ Acquire.waitNegotiated = refl

release-disabled : ∀ w a → E.step (wrap-physical (Physical.outbound (CM.release w a))) exit-at-wait ≡ nothing
release-disabled _ Release.transactionStep = refl
release-disabled _ Release.checkAssertion = refl
release-disabled _ Release.readCounters = refl
release-disabled _ Release.registerTimer = refl
release-disabled _ Release.expireTimer = refl
release-disabled _ Release.selectWakeup = refl
release-disabled _ Release.commitTimeout = refl
release-disabled _ Release.requestCancellation = refl
release-disabled _ Release.returnResult = refl
release-disabled _ (Release.transactionPruning _) = refl
release-disabled _ (Release.cancellationDelivered _) = refl

classify-physical : ∀ a → ExitCase (wrap-physical a)
classify-physical (Physical.handler a) = refused (handler-disabled a)
classify-physical (Physical.outbound (CM.inbound _)) = refused refl
classify-physical (Physical.outbound (CM.beginAcquire w req)) = begin-acquire w req
classify-physical (Physical.outbound (CM.acquire w a)) = refused (acquire-disabled w a)
classify-physical (Physical.outbound (CM.beginRelease w key)) = begin-release w key
classify-physical (Physical.outbound (CM.release w a)) = refused (release-disabled w a)

classify-handler-mux : ∀ a → ExitCase (wrap-handler-mux a)
classify-handler-mux (N.U.handshakeStep _ (Handshake.limitReturned _ _)) = refused refl
classify-handler-mux (N.U.handshakeStep _ (Handshake.bearerTimedOut _)) = refused refl
classify-handler-mux (N.U.handshakeStep _ Handshake.queryReturned) = refused refl
classify-handler-mux (N.U.handshakeStep _ (Handshake.continue _)) = refused refl
classify-handler-mux (N.U.run a) = classify-physical a
classify-handler-mux (N.U.negotiate _ _ _) = refused refl
classify-handler-mux (N.U.allocateHandle _ _ _) = refused refl
classify-handler-mux (N.U.configureMux _ Egress.plainLayout _ _ _) = refused refl
classify-handler-mux (N.U.configureMux _ (Egress.scheduledLayout _) _ _ _) = refused refl
classify-handler-mux (N.U.registerCounters _) = refused refl
classify-handler-mux (N.U.egressSetup _) = refused refl
classify-handler-mux (N.U.publishSuccess _) = refused refl
classify-handler-mux (N.U.startupStep _ Startup.observePublication) = refused refl
classify-handler-mux (N.U.startupStep _ Startup.allocateBuffer) = refused refl
classify-handler-mux (N.U.startupStep _ Startup.createBearer) = refused refl
classify-handler-mux (N.U.startupStep _ Startup.enterRun) = refused refl
classify-handler-mux (N.U.startupStep _ Startup.traceStarting) = refused refl
classify-handler-mux (N.U.startupStep _ Startup.allocateEgress) = refused refl
classify-handler-mux (N.U.startupStep _ Startup.openPool) = refused refl
classify-handler-mux (N.U.startupStep _ Startup.registerMuxer) = refused refl
classify-handler-mux (N.U.startupStep _ Startup.registerDemuxer) = refused refl
classify-handler-mux (N.U.startupStep _ Startup.traceMature) = refused refl
classify-handler-mux (N.U.startupStep _ Startup.enterMonitor) = refused refl
classify-handler-mux (N.U.startupStep _ (Startup.forkMuxer _)) = refused refl
classify-handler-mux (N.U.startupStep _ (Startup.forkDemuxer _)) = refused refl
classify-handler-mux (N.U.startupStep _ (Startup.child _)) = refused refl
classify-handler-mux (N.U.startupStep _ (Startup.configureStartup _)) = refused refl
classify-handler-mux (N.U.startupStep _ (Startup.forkConfigured _)) = refused refl
classify-handler-mux (N.U.startupStep _ Startup.registerConfigured) = refused refl
classify-handler-mux (N.U.startupStep _ Startup.traceConfiguredMature) = refused refl
classify-handler-mux (N.U.startupStep _ Startup.enterConfiguredMonitor) = refused refl

classify-protocol : ∀ a → ExitCase (wrap-protocol a)
classify-protocol (P.run a) = classify-handler-mux a
classify-protocol (P.forkResponder _ _ _) = refused refl
classify-protocol (P.forkInitiator _ _ _ _) = refused refl
classify-protocol (P.enterProtocolBody _) = refused refl
classify-protocol (P.appendProtocolPayload _ _) = refused refl
classify-protocol (P.egressMuxer _ _) = refused refl
classify-protocol (P.registerProtocol _) = refused refl
classify-protocol (P.protocolReturned _) = refused refl
classify-protocol (P.commitClean _) = refused refl
classify-protocol (P.returnProtocol _) = refused refl
classify-protocol (P.publishProtocol _) = refused refl
classify-protocol (P.deregisterProtocol _) = refused refl
classify-protocol (P.asyncProtocolResult _) = refused refl
classify-protocol (P.protocolException _ _) = refused refl
classify-protocol (P.infrastructureReturn _ _ _) = refused refl
classify-protocol (P.publishInfra _ _) = refused refl
classify-protocol (P.deregisterInfra _ _) = refused refl
classify-protocol (P.asyncInfraResult _ _) = refused refl
classify-protocol (P.control _ _) = refused refl
classify-protocol (P.submitDbWrite _ _) = refused refl
classify-protocol (P.awaitDbWrite _) = refused refl
classify-protocol (P.dbWriteFailed _) = refused refl
classify-protocol (P.writerComplete _) = refused refl
classify-protocol (P.writerSeal _) = refused refl

classify-monitor : ∀ a → ExitCase (wrap-monitor a)
classify-monitor (N.M.run a) = classify-protocol a
classify-monitor (N.M.consume _) = refused refl
classify-monitor (N.M.handleSelected _) = refused refl
classify-monitor (N.M.sampleTracer _) = refused refl
classify-monitor (N.M.commitTracer _) = refused refl
classify-monitor (N.M.finishProtocolTrace _) = refused refl
classify-monitor (N.M.beginDead _) = refused refl
classify-monitor (N.M.finishDead _) = refused refl

classify-group : ∀ a → ExitCase (wrap-group a)
classify-group (N.G.run a) = classify-monitor a
classify-group (N.G.requestShutdown _) = refused refl
classify-group (N.G.selectShutdown _) = refused refl
classify-group (N.G.observeStoppingTrace _) = refused refl
classify-group (N.G.writeStopping _) = refused refl
classify-group (N.G.requestGroupCancel _) = refused refl
classify-group (N.G.deliverGroup _) = refused refl
classify-group (N.G.joinGroup _) = refused refl
classify-group (N.G.finishGroup _) = refused refl
classify-group (N.G.drainEmpty _) = refused refl
classify-group (N.G.timeout2Elapsed _) = refused refl
classify-group (N.G.writeStopped _) = refused refl
classify-group (N.G.observeTraceStopped _) = refused refl
classify-group (N.G.sampleStoppedTracer _) = refused refl
classify-group (N.G.commitStoppedTracer _) = refused refl
classify-group (N.G.finishStoppedTrace _) = refused refl
classify-group (N.G.retireCounters _) = refused refl
classify-group (N.G.captureGroup _ _) = refused refl
classify-group (N.G.finishChildUnwind _) = refused refl
classify-group (N.G.unwindReplacedBySync _ _) = refused refl
classify-group (N.G.abortOwner _ _) = refused refl
classify-group (N.G.beginWholeClose _ _) = refused refl
classify-group (N.G.requestWholeCancel _) = refused refl
classify-group (N.G.deliverWhole _) = refused refl
classify-group (N.G.joinWhole _) = refused refl
classify-group (N.G.finishWholeClose _) = refused refl
classify-group (N.G.finishNormalScope _) = refused refl
classify-group (N.G.writeAsyncFailure _) = refused refl
classify-group (N.G.beginAsyncDead _) = refused refl
classify-group (N.G.sampleAsyncTracer _) = refused refl
classify-group (N.G.commitAsyncTracer _) = refused refl
classify-group (N.G.finishAsyncDead _) = refused refl

classify-handler-exit : ∀ a → ExitCase (wrap-handler-exit a)
classify-handler-exit (N.W.run a) = classify-group a
classify-handler-exit (N.W.beginExit _) = refused refl
classify-handler-exit (N.W.observeBufferReturn _) = refused refl
classify-handler-exit (N.W.finishHandshake _) = refused refl
classify-handler-exit (N.W.deliverShutdownHandshake _ _) = refused refl
classify-handler-exit (N.W.observeBufferException _ N.G.normalExit) = refused refl
classify-handler-exit (N.W.observeBufferException _ (N.G.failedExit _)) = refused refl
classify-handler-exit (N.W.observeBufferException _ (N.G.asyncExit _)) = refused refl
classify-handler-exit (N.W.choosePolicy _ _) = refused refl
classify-handler-exit (N.W.observeErrorTrace _) = refused refl
classify-handler-exit (N.W.observeNodeDelivery _) = refused refl
classify-handler-exit (N.W.rethrow _) = refused refl
classify-handler-exit (N.W.enterFinalizer _) = refused refl
classify-handler-exit (N.W.finishCleanup _) = refused refl
classify-handler-exit (N.W.publishAsyncResult _) = refused refl
classify-handler-exit (N.W.cleanup _ _) = refused refl
classify-handler-exit (N.W.shutdownStep _) = refused refl
classify-handler-exit (N.W.deliverShutdownMux _) = refused refl
classify-handler-exit (N.W.deliverShutdownTimeWait _) = refused refl
classify-handler-exit N.W.acknowledgeFinished = refused refl
classify-handler-exit (N.W.deliverInboundReleaseMux _) = refused refl
classify-handler-exit (N.W.deliverInboundReleaseTimeWait _) = refused refl
classify-handler-exit N.W.acknowledgeInboundReleaseFinished = refused refl
classify-handler-exit (N.W.deliverReleaseMux _ _) = refused refl
classify-handler-exit (N.W.deliverReleaseTimeWait _ _) = refused refl
classify-handler-exit (N.W.acknowledgeReleaseFinished _) = refused refl

classify-exit-cancellation : ∀ a → ExitCase (wrap-exit-cancellation a)
classify-exit-cancellation (N.D.X.run a) = classify-handler-exit a
classify-exit-cancellation (N.D.X.observeCancellation _ _ _) = refused refl
classify-exit-cancellation (N.D.X.deliverShutdown _ _) = refused refl
classify-exit-cancellation (N.D.X.observeErrorTraceException _ _) = refused refl

classify-startup : ∀ a → ExitCase (wrap-startup a)
classify-startup (N.R.run a) = classify-exit-cancellation a
classify-startup (N.R.observeFailure _ N.R.bufferAcquire _) = refused refl
classify-startup (N.R.observeFailure _ N.R.bearerSetup _) = refused refl
classify-startup (N.R.observeFailure _ N.R.startingTrace _) = refused refl
classify-startup (N.R.observeFailure _ N.R.egressSetup _) = refused refl
classify-startup (N.R.observeFailure _ N.R.poolAcquire _) = refused refl
classify-startup (N.R.observeFailure _ N.R.firstFork _) = refused refl
classify-startup (N.R.observeFailure _ N.R.secondFork _) = refused refl
classify-startup (N.R.observeFailure _ N.R.matureTrace _) = refused refl
classify-startup (N.R.observeFailure _ N.R.timeoutSetup _) = refused refl
classify-startup (N.R.observeFailure _ N.R.monitorTrace _) = refused refl
classify-startup (N.R.observeFailure _ N.R.stoppingTrace _) = refused refl
classify-startup (N.R.observeFailure _ N.R.stoppedTrace _) = refused refl
classify-startup (N.R.observeCancellation _ N.R.blockedBufferAcquire _) = refused refl
classify-startup (N.R.observeCancellation _ N.R.blockedBearer _) = refused refl
classify-startup (N.R.observeCancellation _ N.R.unmaskedStartup _) = refused refl
classify-startup (N.R.observeCancellation _ N.R.unmaskedConfiguredStartup _) = refused refl
classify-startup (N.R.observeCancellation _ N.R.unmaskedConfiguredBeforePool _) = refused refl
classify-startup (N.R.observeCancellation _ N.R.unmaskedMuxCallback _) = refused refl
classify-startup (N.R.deliverShutdown _ _) = refused refl
classify-startup (N.R.beginClose _ _) = refused refl
classify-startup (N.R.requestCancel _) = refused refl
classify-startup (N.R.deliverCancel _) = refused refl
classify-startup (N.R.join _) = refused refl
classify-startup (N.R.finishClose _) = refused refl
classify-startup (N.R.continueSync _) = refused refl
classify-startup (N.R.writeAsyncFailure _) = refused refl
classify-startup (N.R.beginDead _) = refused refl
classify-startup (N.R.sampleDead _) = refused refl
classify-startup (N.R.commitDead _) = refused refl
classify-startup (N.R.finishDead _) = refused refl
classify-startup (N.R.handoff _) = refused refl
classify-startup (N.R.observeDeadTraceException _ _) = refused refl

classify-delta : ∀ a → ExitCase (wrap-delta a)
classify-delta (N.D.run a) = classify-startup a
classify-delta (N.D.beginDeltaQ _) = refused refl
classify-delta (N.D.observeReturn _) = refused refl
classify-delta (N.D.beginInitiatorTrace _) = refused refl
classify-delta (N.D.observeInitiatorReturn _) = refused refl
classify-delta (N.D.observeException _ _) = refused refl
classify-delta (N.D.observeInitiatorException _ _) = refused refl
classify-delta (N.D.deliverShutdown _) = refused refl
classify-delta (N.D.deliverInitiatorShutdown _) = refused refl

classify-catch : ∀ a → ExitCase (wrap-catch a)
classify-catch (N.C.run a) = classify-delta a
classify-catch (N.C.observeException _ _) = refused refl
classify-catch (N.C.observeCancellation _ _ _) = refused refl
classify-catch (N.C.deliverShutdown _ _) = refused refl

classify-publication : ∀ a → ExitCase (wrap-publication a)
classify-publication (N.run a) = classify-catch a
classify-publication (N.observeFailure _ _ _) = refused refl
classify-publication (N.deliverShutdown _ _) = refused refl

scope-disabled : ∀ a → E.step (wrap-server (S.scope a)) exit-at-wait ≡ nothing
scope-disabled S.returnAction = refl
scope-disabled S.publishActionResult = refl
scope-disabled S.selectActionWinner = refl
scope-disabled S.requestAcceptCancel = refl
scope-disabled S.deliverAcceptAtWait = refl
scope-disabled S.closeListener = refl
scope-disabled S.publishAcceptResult = refl
scope-disabled S.joinAccept = refl
scope-disabled S.traceStopped = refl
scope-disabled S.cancelJoinReturnedAction = refl
scope-disabled S.requestIGCancel = refl
scope-disabled S.deliverIGBody = refl
scope-disabled S.deactivateIG = refl
scope-disabled S.flushIG = refl
scope-disabled S.finishIGBody = refl
scope-disabled S.publishIGResult = refl
scope-disabled S.joinIG = refl
scope-disabled S.beginCM = refl
scope-disabled S.finishServer = refl
scope-disabled S.failIGBody = refl
scope-disabled S.igWins = refl
scope-disabled S.acceptFails = refl
scope-disabled (S.forkFailure _ _) = refl
scope-disabled S.finishForkFailure = refl
scope-disabled S.interruptServer = refl

classify-server : ∀ a → ExitCase (wrap-server a)
classify-server (S.closeForkFailure _) = refused refl
classify-server (S.acceptedFork _ _) = refused refl
classify-server (S.run a) = classify-publication a
classify-server (S.workerReturned _) = refused refl
classify-server (S.workerPrefixReturned _) = refused refl
classify-server (S.workerRestore _) = refused refl
classify-server (S.workerPrefixException _ _) = refused refl
classify-server (S.workerException _ _) = refused refl
classify-server (S.workerClose _ _) = refused refl
classify-server (S.workerResult _) = refused refl
classify-server (S.scope a) = refused (scope-disabled a)

classify-exit : ∀ a → ExitCase a
classify-exit (E.run a) = classify-server a
classify-exit (E.receive _ _) = refused refl
classify-exit E.captureSnapshot = refused refl
classify-exit E.invokeFinal = refused refl
classify-exit E.returnFinal = refused refl
classify-exit E.finishFinal = refused refl
classify-exit (E.failFinal _) = refused refl
classify-exit (E.fail _ _) = refused refl

-- The Server and CM entry points may add guards but share the refused exit
-- step. The already joined peer scopes rule out their separate entry point.
core-refused : ∀ a → E.step (K.coreAction a) exit-at-wait ≡ nothing →
  K.step (K.coreStep a) (V.base waiting) ≡ nothing
core-refused a eq with K.coreAllowed a (V.base waiting)
... | false = refl
... | true rewrite eq = refl

dispatch-disabled : ∀ a → K.step a (V.base waiting) ≡ nothing
dispatch-disabled (K.serverStep a) with classify-exit a
... | begin-acquire w req = refl
... | begin-release w key = refl
... | refused eq with K.serverAllowed a (V.base waiting)
...   | false = refl
...   | true rewrite eq = refl
dispatch-disabled (K.coreStep (CM.inbound a)) = core-refused (CM.inbound a) (source-disabled a)
dispatch-disabled (K.coreStep (CM.beginAcquire w req)) = refl
dispatch-disabled (K.coreStep (CM.beginRelease w key)) = refl
dispatch-disabled (K.coreStep (CM.acquire w a)) = core-refused (CM.acquire w a) (acquire-disabled w a)
dispatch-disabled (K.coreStep (CM.release w a)) = core-refused (CM.release w a) (release-disabled w a)
dispatch-disabled (K.peerStep a) = refl

-- The specialized protocol starts and reads have no job, call, or peer here.
runtime-disabled : ∀ a → V.advance a waiting ≡ nothing
runtime-disabled (V.dispatch a) with V.inheritAllowed a waiting
... | false = refl
... | true rewrite dispatch-disabled a = refl
runtime-disabled (V.startNext _ _) = refl
runtime-disabled (V.selectStart _) = refl
runtime-disabled (V.invokeStartTrace _) = refl
runtime-disabled (V.returnStartTrace _) = refl
runtime-disabled (V.forkStart _ _) = refl
runtime-disabled (V.registerStart _) = refl
runtime-disabled (V.commitClean _) = refl
runtime-disabled (V.commitError _ _) = refl
runtime-disabled (V.pollResults _ _) = refl
runtime-disabled (V.waitJobResults _) = refl
runtime-disabled (V.waitMonitorResults _) = refl
runtime-disabled (V.observeStartTraceException _ _) = refl
runtime-disabled (V.deliverStartTraceShutdown _) = refl

-- The unscheduled relays owner is still inside the unfinished callback.
all-disabled : ∀ a → O.outerStep a outerWait ≡ nothing
all-disabled (O.innerAct a) rewrite runtime-disabled a = refl
all-disabled (O.relaysAct (Relays.threadAct _)) = refl
all-disabled (O.relaysAct Relays.requestCancel) = refl
all-disabled (O.relaysAct Relays.finish) = refl

-- The counterexample violates the exact remaining machine obligation.
not-unwind-progress : ¬ B.UnwindProgress start false
not-unwind-progress progress =
  progress reached-outer-wait B.inbound-governor all-disabled

-- Every visibility policy preserves this pre-completion stuck residual.
module Under (internal : O.OuterAction → Bool) where
  module View = B.View internal

  not-deadlock-free : ¬ DeadlockFree (View.Hidden outerStart)
  not-deadlock-free free =
    View.no-deadlock-inv free (B.R.B.to-raw reached-outer-wait) refl all-disabled

  -- Quantify over accepted initializations and both relays profiles.
  initializers-not-all-deadlock-free :
    ¬ (∀ c g i scheduled → V.initialize c g ≡ just i →
      DeadlockFree (View.Hidden (O.outer i (Relays.initial scheduled))))
  initializers-not-all-deadlock-free free =
    not-deadlock-free (free configuration settings start false initialized)

-- With a responder-mode CM, the same initialized prefix enables deactivation.
module ResponderControl where
  responder-configuration : CM.Configuration
  responder-configuration = CM.initial (Machine.initial Shared.responderMode F.empty)

  responder-start : V.Runtime
  responder-start = snapshot (from-just (V.initialize responder-configuration settings))

  responder-initialized : V.initialize responder-configuration settings ≡ just responder-start
  responder-initialized = refl

  responder-waiting : V.Runtime
  responder-waiting = snapshot (from-just (replay closeServer (closedPeerContext responder-start)))

  abstract
    responder-reached-wait : V.Runs responder-start (closePeers ++ closeServer) responder-waiting
    responder-reached-wait = append (certify closePeers responder-start {t = closedPeerContext responder-start} refl)
      (certify closeServer (closedPeerContext responder-start) {t = responder-waiting} refl)

  responder-afterDeactivate : V.Runtime
  responder-afterDeactivate = snapshot (from-just (V.advance (scope S.deactivateIG) responder-waiting))

  deactivate-enabled : V.advance (scope S.deactivateIG) responder-waiting ≡ just responder-afterDeactivate
  deactivate-enabled = refl
