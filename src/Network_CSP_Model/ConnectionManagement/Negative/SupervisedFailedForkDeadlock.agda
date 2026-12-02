{-# OPTIONS --guardedness #-}

-- Exhaustive refusal of the supervised action alphabet at the reached CM wait.
module ConnectionManagement.Negative.SupervisedFailedForkDeadlock where

open import Data.Bool using (Bool; false; true)
open import Data.Nat using (suc)
open import Data.Maybe using (just; nothing)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)
open import Process_Trees using (ExtI)
open import ConnectionManagement.Domain using (WorkerId; ident)
open import ConnectionManagement.Negative.SupervisedFailedForkWait
  using (waiting; start; outerStart; outerWait; reached-outer-wait)
open import ConnectionManagement.Negative.SupervisedInitiatorOnlyDeadlock
  using (module B; module O; module V; module K; module E; module S; module N; module P;
    wrap-server; wrap-publication; wrap-catch; wrap-delta; wrap-startup; wrap-exit-cancellation;
    wrap-handler-exit; wrap-group; wrap-monitor; wrap-protocol; wrap-handler-mux; wrap-physical;
    wrap-handler; wrap-source; wrap-ig)
import ConnectionManagement.Machine as Machine
import ConnectionManagement.OutboundMachine as CM
import ConnectionManagement.OutboundHandlerSupervision as Physical
import ConnectionManagement.HandlerSupervision as H
import ConnectionManagement.Rules.IGRegistration as IG
import ConnectionManagement.Rules.Server as Admission
import ConnectionManagement.Rules.HandshakeContinuation as Handshake
import ConnectionManagement.Rules.MuxStartup as Startup
import ConnectionManagement.Rules.MuxEgress as Egress
import ConnectionManagement.Rules.OutboundAcquire as Acquire
import ConnectionManagement.Rules.OutboundRelease as Release
import ConnectionManagement.Rules.CMShutdown as Close
import ConnectionManagement.Rules.PoolRelays as Relays
open import Semantics.Deadlock {E = B.R.B.Channel} {I = ExtI B.R.B.Channel}
  using (HasDeadlock; DeadlockFree; hasDeadlock⇒¬deadlockFree)

server-at-wait : E.State
server-at-wait = K.server (V.base waiting)

-- Only IDs 0 and 1 have Server rows, and only ID 2 has a handler row.
-- This covers arbitrary WorkerIds, including the unborn target (ID 3).
worker-cases : ∀ (P : WorkerId → Set) → P (ident 0) → P (ident 1) →
  P (ident 2) → (∀ n → P (ident (suc (suc (suc n))))) → ∀ w → P w
worker-cases P p₀ p₁ p₂ rest (ident 0) = p₀
worker-cases P p₀ p₁ p₂ rest (ident 1) = p₁
worker-cases P p₀ p₁ p₂ rest (ident 2) = p₂
worker-cases P p₀ p₁ p₂ rest (ident (suc (suc (suc n)))) = rest n

-- The two raw caller starts have lower edges, but the outer dispatcher
-- either rejects the raw Server label or requires an open peer scope.
data ExitCase : E.Action → Set where
  refused : ∀ {a} → E.step a server-at-wait ≡ nothing → ExitCase a
  begin-acquire : ∀ w req → ExitCase (wrap-physical (Physical.outbound (CM.beginAcquire w req)))
  begin-release : ∀ w key → ExitCase (wrap-physical (Physical.outbound (CM.beginRelease w key)))

ig-disabled : ∀ a → E.step (wrap-ig a) server-at-wait ≡ nothing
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

source-disabled : ∀ a → E.step (wrap-source a) server-at-wait ≡ nothing
source-disabled (Machine.admissionStep w Admission.take) =
  worker-cases (λ x → E.step (wrap-source (Machine.admissionStep x Admission.take)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
source-disabled (Machine.admissionStep w Admission.countLimit) =
  worker-cases (λ x → E.step (wrap-source (Machine.admissionStep x Admission.countLimit)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
source-disabled (Machine.admissionStep w Admission.allocatePromise) =
  worker-cases (λ x → E.step (wrap-source (Machine.admissionStep x Admission.allocatePromise)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
source-disabled (Machine.admissionStep w Admission.chooseEntry) =
  worker-cases (λ x → E.step (wrap-source (Machine.admissionStep x Admission.chooseEntry)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
source-disabled (Machine.admissionStep w Admission.fork) =
  worker-cases (λ x → E.step (wrap-source (Machine.admissionStep x Admission.fork)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
source-disabled (Machine.admissionStep w Admission.putMapBack) =
  worker-cases (λ x → E.step (wrap-source (Machine.admissionStep x Admission.putMapBack)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
source-disabled (Machine.admissionStep w Admission.readCounters) =
  worker-cases (λ x → E.step (wrap-source (Machine.admissionStep x Admission.readCounters)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
source-disabled (Machine.admissionStep w Admission.restore) =
  worker-cases (λ x → E.step (wrap-source (Machine.admissionStep x Admission.restore)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
source-disabled (Machine.admissionStep w Admission.restoreBody) =
  worker-cases (λ x → E.step (wrap-source (Machine.admissionStep x Admission.restoreBody)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
source-disabled (Machine.admissionStep w Admission.close) =
  worker-cases (λ x → E.step (wrap-source (Machine.admissionStep x Admission.close)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
source-disabled (Machine.admissionStep w Admission.failFork) =
  worker-cases (λ x → E.step (wrap-source (Machine.admissionStep x Admission.failFork)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
source-disabled (Machine.handshakeStep w a) =
  worker-cases (λ x → E.step (wrap-source (Machine.handshakeStep x a)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
source-disabled (Machine.cleanupStep _ _) = refl
source-disabled (Machine.handlerPublication _ _ _) = refl
source-disabled (Machine.handlerExit _) = refl
source-disabled (Machine.handlerStep _ _) = refl
source-disabled (Machine.igStep a) = ig-disabled a
source-disabled (Machine.remoteStep _) = refl
source-disabled (Machine.releaseStep _) = refl

handler-disabled : ∀ a → E.step (wrap-handler a) server-at-wait ≡ nothing
handler-disabled (H.run a) = source-disabled a
handler-disabled (H.enterHandshake w) =
  worker-cases (λ x → E.step (wrap-handler (H.enterHandshake x)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
handler-disabled (H.deliverHandshakeCancellation w a) =
  worker-cases (λ x → E.step (wrap-handler (H.deliverHandshakeCancellation x a)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
handler-disabled (H.deliverBlockedSetupCancellation w a) =
  worker-cases (λ x → E.step (wrap-handler (H.deliverBlockedSetupCancellation x a)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
handler-disabled (H.publishCaught w) =
  worker-cases (λ x → E.step (wrap-handler (H.publishCaught x)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
handler-disabled (H.rethrowCaught w) =
  worker-cases (λ x → E.step (wrap-handler (H.rethrowCaught x)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
handler-disabled (H.enterFinalizer w) =
  worker-cases (λ x → E.step (wrap-handler (H.enterFinalizer x)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
handler-disabled (H.finishCleanup w) =
  worker-cases (λ x → E.step (wrap-handler (H.finishCleanup x)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
handler-disabled (H.publishAsyncResult w) =
  worker-cases (λ x → E.step (wrap-handler (H.publishAsyncResult x)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
handler-disabled (H.cleanup w a) =
  worker-cases (λ x → E.step (wrap-handler (H.cleanup x a)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
handler-disabled (H.shutdownStep _) = refl
handler-disabled (H.deliverShutdownHandshake _) = refl
handler-disabled (H.deliverShutdownBlockedSetup _) = refl
handler-disabled (H.deliverShutdownTimeWait _) = refl
handler-disabled H.acknowledgeFinished = refl

acquire-disabled : ∀ w a → E.step (wrap-physical (Physical.outbound (CM.acquire w a))) server-at-wait ≡ nothing
acquire-disabled w (Acquire.select a) =
  worker-cases (λ x → E.step (wrap-physical (Physical.outbound (CM.acquire x (Acquire.select a)))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
acquire-disabled w Acquire.readCounters =
  worker-cases (λ x → E.step (wrap-physical (Physical.outbound (CM.acquire x Acquire.readCounters))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
acquire-disabled w Acquire.newPromise =
  worker-cases (λ x → E.step (wrap-physical (Physical.outbound (CM.acquire x Acquire.newPromise))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
acquire-disabled w Acquire.openOK =
  worker-cases (λ x → E.step (wrap-physical (Physical.outbound (CM.acquire x Acquire.openOK))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
acquire-disabled w Acquire.configureOK =
  worker-cases (λ x → E.step (wrap-physical (Physical.outbound (CM.acquire x Acquire.configureOK))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
acquire-disabled w Acquire.bindOK =
  worker-cases (λ x → E.step (wrap-physical (Physical.outbound (CM.acquire x Acquire.bindOK))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
acquire-disabled w Acquire.connectOK =
  worker-cases (λ x → E.step (wrap-physical (Physical.outbound (CM.acquire x Acquire.connectOK))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
acquire-disabled w (Acquire.gotLocal a) =
  worker-cases (λ x → E.step (wrap-physical (Physical.outbound (CM.acquire x (Acquire.gotLocal a)))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
acquire-disabled w Acquire.updateLocalAddress =
  worker-cases (λ x → E.step (wrap-physical (Physical.outbound (CM.acquire x Acquire.updateLocalAddress))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
acquire-disabled w Acquire.forkOK =
  worker-cases (λ x → E.step (wrap-physical (Physical.outbound (CM.acquire x Acquire.forkOK))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
acquire-disabled w Acquire.commitConnected =
  worker-cases (λ x → E.step (wrap-physical (Physical.outbound (CM.acquire x Acquire.commitConnected))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
acquire-disabled w Acquire.readResult =
  worker-cases (λ x → E.step (wrap-physical (Physical.outbound (CM.acquire x Acquire.readResult))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
acquire-disabled w Acquire.commitHandshake =
  worker-cases (λ x → E.step (wrap-physical (Physical.outbound (CM.acquire x Acquire.commitHandshake))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
acquire-disabled w Acquire.returnResult =
  worker-cases (λ x → E.step (wrap-physical (Physical.outbound (CM.acquire x Acquire.returnResult))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
acquire-disabled w (Acquire.failIO a) =
  worker-cases (λ x → E.step (wrap-physical (Physical.outbound (CM.acquire x (Acquire.failIO a)))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
acquire-disabled w (Acquire.closeFailed a) =
  worker-cases (λ x → E.step (wrap-physical (Physical.outbound (CM.acquire x (Acquire.closeFailed a)))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
acquire-disabled w Acquire.closeOK =
  worker-cases (λ x → E.step (wrap-physical (Physical.outbound (CM.acquire x Acquire.closeOK))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
acquire-disabled w Acquire.removeReservation =
  worker-cases (λ x → E.step (wrap-physical (Physical.outbound (CM.acquire x Acquire.removeReservation))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
acquire-disabled w Acquire.waitNegotiated =
  worker-cases (λ x → E.step (wrap-physical (Physical.outbound (CM.acquire x Acquire.waitNegotiated))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w

release-disabled : ∀ w a → E.step (wrap-physical (Physical.outbound (CM.release w a))) server-at-wait ≡ nothing
release-disabled w Release.transactionStep =
  worker-cases (λ x → E.step (wrap-physical (Physical.outbound (CM.release x Release.transactionStep))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
release-disabled w Release.checkAssertion =
  worker-cases (λ x → E.step (wrap-physical (Physical.outbound (CM.release x Release.checkAssertion))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
release-disabled w Release.readCounters =
  worker-cases (λ x → E.step (wrap-physical (Physical.outbound (CM.release x Release.readCounters))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
release-disabled w Release.registerTimer =
  worker-cases (λ x → E.step (wrap-physical (Physical.outbound (CM.release x Release.registerTimer))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
release-disabled w Release.expireTimer =
  worker-cases (λ x → E.step (wrap-physical (Physical.outbound (CM.release x Release.expireTimer))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
release-disabled w Release.selectWakeup =
  worker-cases (λ x → E.step (wrap-physical (Physical.outbound (CM.release x Release.selectWakeup))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
release-disabled w Release.commitTimeout =
  worker-cases (λ x → E.step (wrap-physical (Physical.outbound (CM.release x Release.commitTimeout))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
release-disabled w Release.requestCancellation =
  worker-cases (λ x → E.step (wrap-physical (Physical.outbound (CM.release x Release.requestCancellation))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
release-disabled w Release.returnResult =
  worker-cases (λ x → E.step (wrap-physical (Physical.outbound (CM.release x Release.returnResult))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
release-disabled w (Release.transactionPruning a) =
  worker-cases (λ x → E.step (wrap-physical (Physical.outbound (CM.release x (Release.transactionPruning a)))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w
release-disabled w (Release.cancellationDelivered a) =
  worker-cases (λ x → E.step (wrap-physical (Physical.outbound (CM.release x (Release.cancellationDelivered a)))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w

classify-physical : ∀ a → ExitCase (wrap-physical a)
classify-physical (Physical.handler a) = refused (handler-disabled a)
classify-physical (Physical.outbound (CM.inbound _)) = refused refl
classify-physical (Physical.outbound (CM.beginAcquire w req)) = begin-acquire w req
classify-physical (Physical.outbound (CM.acquire w a)) = refused (acquire-disabled w a)
classify-physical (Physical.outbound (CM.beginRelease w key)) = begin-release w key
classify-physical (Physical.outbound (CM.release w a)) = refused (release-disabled w a)

classify-handler-mux : ∀ a → ExitCase (wrap-handler-mux a)
classify-handler-mux (N.U.handshakeStep w (Handshake.limitReturned a b)) =
  refused (worker-cases (λ x → E.step (wrap-handler-mux (N.U.handshakeStep x (Handshake.limitReturned a b))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w)
classify-handler-mux (N.U.handshakeStep w (Handshake.bearerTimedOut a)) =
  refused (worker-cases (λ x → E.step (wrap-handler-mux (N.U.handshakeStep x (Handshake.bearerTimedOut a))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w)
classify-handler-mux (N.U.handshakeStep w Handshake.queryReturned) =
  refused (worker-cases (λ x → E.step (wrap-handler-mux (N.U.handshakeStep x Handshake.queryReturned)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w)
classify-handler-mux (N.U.handshakeStep w (Handshake.continue a)) =
  refused (worker-cases (λ x → E.step (wrap-handler-mux (N.U.handshakeStep x (Handshake.continue a))) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w)
classify-handler-mux (N.U.run a) = classify-physical a
classify-handler-mux (N.U.negotiate w a b) =
  refused (worker-cases (λ x → E.step (wrap-handler-mux (N.U.negotiate x a b)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w)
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
classify-handler-exit (N.W.shutdownStep Close.captureSnapshot) = refused refl
classify-handler-exit (N.W.shutdownStep Close.readEntry) = refused refl
classify-handler-exit (N.W.shutdownStep Close.requestCancellation) = refused refl
classify-handler-exit (N.W.shutdownStep Close.acknowledgeDelivery) = refused refl
classify-handler-exit (N.W.shutdownStep Close.finishTraversal) = refused refl
classify-handler-exit (N.W.shutdownStep Close.finishClose) = refused refl
classify-handler-exit (N.W.deliverShutdownMux _) = refused refl
classify-handler-exit (N.W.deliverShutdownTimeWait _) = refused refl
classify-handler-exit N.W.acknowledgeFinished = refused refl
classify-handler-exit (N.W.deliverInboundReleaseMux _) = refused refl
classify-handler-exit (N.W.deliverInboundReleaseTimeWait _) = refused refl
classify-handler-exit N.W.acknowledgeInboundReleaseFinished = refused refl
classify-handler-exit (N.W.deliverReleaseMux w e) = refused
  (worker-cases (λ x → E.step (wrap-handler-exit (N.W.deliverReleaseMux x e)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w)
classify-handler-exit (N.W.deliverReleaseTimeWait w e) = refused
  (worker-cases (λ x → E.step (wrap-handler-exit (N.W.deliverReleaseTimeWait x e)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w)
classify-handler-exit (N.W.acknowledgeReleaseFinished w) = refused
  (worker-cases (λ x → E.step (wrap-handler-exit (N.W.acknowledgeReleaseFinished x)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w)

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
classify-startup (N.R.deliverShutdown N.R.blockedBufferAcquire _) = refused refl
classify-startup (N.R.deliverShutdown N.R.blockedBearer _) = refused refl
classify-startup (N.R.deliverShutdown N.R.unmaskedStartup _) = refused refl
classify-startup (N.R.deliverShutdown N.R.unmaskedConfiguredStartup _) = refused refl
classify-startup (N.R.deliverShutdown N.R.unmaskedConfiguredBeforePool _) = refused refl
classify-startup (N.R.deliverShutdown N.R.unmaskedMuxCallback _) = refused refl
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

scope-disabled : ∀ a → E.step (wrap-server (S.scope a)) server-at-wait ≡ nothing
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
classify-server (S.workerReturned w) =
  refused (worker-cases (λ x → E.step (wrap-server (S.workerReturned x)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w)
classify-server (S.workerPrefixReturned w) =
  refused (worker-cases (λ x → E.step (wrap-server (S.workerPrefixReturned x)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w)
classify-server (S.workerRestore w) =
  refused (worker-cases (λ x → E.step (wrap-server (S.workerRestore x)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w)
classify-server (S.workerPrefixException w a) =
  refused (worker-cases (λ x → E.step (wrap-server (S.workerPrefixException x a)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w)
classify-server (S.workerException w a) =
  refused (worker-cases (λ x → E.step (wrap-server (S.workerException x a)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w)
classify-server (S.workerClose w a) =
  refused (worker-cases (λ x → E.step (wrap-server (S.workerClose x a)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w)
classify-server (S.workerResult w) =
  refused (worker-cases (λ x → E.step (wrap-server (S.workerResult x)) server-at-wait ≡ nothing)
    refl refl refl (λ _ → refl) w)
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
core-refused : ∀ a → E.step (K.coreAction a) server-at-wait ≡ nothing →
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

-- The reached state refutes the remaining whole-system obligation.
not-unwind-progress : ¬ B.UnwindProgress start false
not-unwind-progress progress =
  progress reached-outer-wait B.connection-manager all-disabled

-- The trace projects under any hiding policy, and the residual has no tick.
module Under (internal : O.OuterAction → Bool) where
  module View = B.View internal

  has-deadlock : HasDeadlock (View.Hidden outerStart)
  has-deadlock =
    _ , View.Hidden outerWait , View.reach (B.R.B.to-raw reached-outer-wait) ,
      View.stuck-intro {s = outerWait} refl all-disabled

  not-deadlock-free : ¬ DeadlockFree (View.Hidden outerStart)
  not-deadlock-free = hasDeadlock⇒¬deadlockFree has-deadlock
