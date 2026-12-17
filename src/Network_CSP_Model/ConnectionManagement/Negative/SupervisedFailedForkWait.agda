{-# OPTIONS --guardedness #-}

-- A failed same-entry fork leaves an unborn handler as the coordinator's
-- target. Drive the real responder-mode Server through its shutdown scopes.
module ConnectionManagement.Negative.SupervisedFailedForkWait where

open import Data.List using (List; []; _∷_; _++_; length; map)
open import Data.Bool using (false)
open import Data.Maybe using (just; nothing; from-just)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import ConnectionManagement.Domain using (WorkerId; ident)
open import ConnectionManagement.Store using (lookup)
open import ConnectionManagement.Negative.InboundCleanLifecycleSupport using (snapshot; admit; handler)
open import ConnectionManagement.Negative.SupervisedInitiatorOnlyDeadlock
  using (module B; module O; module V; module K; module E; module S; module N;
    module ResponderControl; append; replay; certify; server; scope; closePeers;
    closeServer; closedPeerContext; err)
import ConnectionManagement.Negative.ServerAdmissionPrefixFixtures as Fixtures
import ConnectionManagement.Negative.MuxPublicationInboundFixtures as Inbound
import ConnectionManagement.Scenarios.Admission as Scenarios
import ConnectionManagement.State as Shared
import ConnectionManagement.Rules.Server as Admission
import ConnectionManagement.Rules.CMShutdown as Close
import ConnectionManagement.Rules.Cleanup as Cleanup
import ConnectionManagement.Rules.PoolRelays as Relays
import ConnectionManagement.OutboundHandlerSupervision as Physical
import ConnectionManagement.HandlerSupervision as H

module F = Fixtures 10 Scenarios.key₀
open Scenarios using (w₀; w₁; child₀; child₁)
module W = N.W

-- Both callers select the same existing EntryId. Restoration gives back
-- the saved map, while leaving the mutable entry pointing at the new child.
selectEntry : WorkerId → List V.Event
selectEntry w = map (λ a → server (E.run (admit w a)))
  (Admission.take ∷ Admission.countLimit ∷ Admission.allocatePromise ∷ Admission.chooseEntry ∷ [])

sameEntryForkFailure : List V.Event
sameEntryForkFailure =
  server (E.run (S.acceptedFork w₀ F.r₀)) ∷ server (E.run (S.acceptedFork w₁ F.r₁)) ∷
  selectEntry w₀ ++ (server (E.run (admit w₀ Admission.fork)) ∷
    server (E.run (admit w₀ Admission.putMapBack)) ∷
    selectEntry w₁ ++ (server (E.run (admit w₁ Admission.failFork)) ∷
      server (E.run (admit w₁ Admission.restore)) ∷ []))

-- Complete both raw caller results. The original child is still captured.
closeCallers : List V.Event
closeCallers = map (λ a → server (E.run a))
  (S.workerException w₀ (S.async err) ∷ S.workerClose w₀ nothing ∷ S.workerResult w₀ ∷
    S.workerPrefixException w₁ err ∷ S.workerClose w₁ nothing ∷ S.workerResult w₁ ∷ [])

-- Join the inbound governor through its real exit protocol before CM starts.
joinGovernor : List V.Event
joinGovernor = map scope (S.deactivateIG ∷ S.flushIG ∷ []) ++
  (server E.captureSnapshot ∷ server E.finishFinal ∷
    map scope (S.publishIGResult ∷ S.joinIG ∷ S.beginCM ∷ []))

cm : W.Action → V.Event
cm a = server (E.run (S.run (N.run (N.C.run (N.D.run (N.R.run (N.D.X.run a)))))))

-- Read and request cancellation before independent old-child cleanup.
selectUnborn : List V.Event
selectUnborn = map (λ a → cm (W.shutdownStep a))
  (Close.captureSnapshot ∷ Close.readEntry ∷ Close.requestCancellation ∷ [])

-- The old child can still exit independently. Its cleanup does not change
-- the coordinator's saved throwTo target.
finishOldChild : List V.Event
finishOldChild = map (λ a → server (E.run (handler a)))
  (H.deliverBlockedSetupCancellation child₀ err ∷ H.enterFinalizer child₀ ∷
    H.cleanup child₀ Cleanup.takeCleanupMap ∷ H.cleanup child₀ Cleanup.selectCleanupEntry ∷
    H.cleanup child₀ Cleanup.closeHandlerSocket ∷ H.cleanup child₀ Cleanup.publishCleanupMap ∷
    H.cleanup child₀ Cleanup.readCleanupCounters ∷ H.finishCleanup child₀ ∷
    H.publishAsyncResult child₀ ∷ [])

-- Keep the replay certificates in short blocks.
start afterFailure afterCallers afterPeers afterServer requested waiting : V.Runtime
start = ResponderControl.responder-start
afterFailure = snapshot (from-just (replay sameEntryForkFailure start))
afterCallers = snapshot (from-just (replay closeCallers afterFailure))
afterPeers = closedPeerContext afterCallers
afterServer = snapshot (from-just (replay (closeServer ++ joinGovernor) afterPeers))
requested = snapshot (from-just (replay selectUnborn afterServer))
waiting = snapshot (from-just (replay finishOldChild requested))

schedule : List V.Event
schedule = sameEntryForkFailure ++ (closeCallers ++ (closePeers ++
  ((closeServer ++ joinGovernor) ++ (selectUnborn ++ finishOldChild))))

schedule-length : length schedule ≡ 78
schedule-length = refl

abstract
  reached-wait : V.Runs start schedule waiting
  reached-wait = append (certify sameEntryForkFailure start {t = afterFailure} refl)
    (append (certify closeCallers afterFailure {t = afterCallers} refl)
    (append (certify closePeers afterCallers {t = afterPeers} refl)
    (append (certify (closeServer ++ joinGovernor) afterPeers {t = afterServer} refl)
    (append (certify selectUnborn afterServer {t = requested} refl)
      (certify finishOldChild requested {t = waiting} refl)))))

publication : V.Runtime → N.State
publication i = S.base (E.base (K.server (V.base i)))

shutdown : V.Runtime → Close.State
shutdown i = W.shutdown (N.R.base (N.raw (publication i)))

-- A local block from the actual run, before checking the full alphabet.
server-waits-for-cm : B.stage waiting ≡ S.closingCM
server-waits-for-cm = refl

unborn-target-retained : Close.phase (shutdown waiting) ≡ Close.awaitDelivery (ident 0) child₁
unborn-target-retained = refl

threads = Physical.threads (W.physical (N.R.base (N.raw (publication waiting))))

unborn-target-absent : lookup child₁ threads ≡ nothing
unborn-target-absent = refl

old-child-finished : lookup child₀ threads ≡
  just (H.handlerThread Inbound.captured (H.resultAvailable err Shared.cleanupNormal))
old-child-finished = refl

outerStart outerWait : O.Outer
outerStart = O.outer start (Relays.initial false)
outerWait = O.outer waiting (Relays.initial false)

abstract
  reached-outer-wait : O.Executes outerStart (map O.innerAct schedule) outerWait
  reached-outer-wait = B.R.B.lift-run nothing reached-wait
