{-# OPTIONS --guardedness #-}

-- Replay the original initialized Cold-loop schedule in the revised dispatcher.
module ConnectionManagement.Scenarios.MainMonitorWait where

open import Data.List using (map)
open import Data.Maybe using (from-just)
open import ConnectionManagement.Negative.OutboundCleanLifecycleSupport
import ConnectionManagement.Negative.SupervisedPollLoop as Old
import ConnectionManagement.Negative.OutboundCleanLifecycleAcquire as Acquire
import ConnectionManagement.Negative.OutboundCleanLifecycleStartup as Startup
import ConnectionManagement.Negative.TimeoutCoolingEstablished as Established
import ConnectionManagement.Negative.TimeoutCoolingResults as Results
import ConnectionManagement.Negative.TimeoutCoolingMux as Mux
import ConnectionManagement.Negative.MuxPublicationInboundFixtures as I
import ConnectionManagement.CSP.MainMonitorWait as Wait
import ConnectionManagement.CSP.Dispatcher as Dispatcher
import ConnectionManagement.Rules.PoolRelays as Relays
import ConnectionManagement.Subsystem as Sub
import ConnectionManagement.Rules.PeerJobs as Jobs

module MWait = Wait I.bearerClosed classify capability
private
  module O = MWait.O
  module Raw = Dispatcher O.Outer O.OuterAction MWait.step
  inside : V.Runtime → O.Outer
  inside i = O.outer i (Relays.initial false)

  -- Non-poll segments use the old dispatcher edge for edge.
  visible : List V.Event → Bool
  visible [] = true
  visible (a ∷ as) with MWait.pollPeer (O.innerAct a)
  ... | just _ = false
  ... | nothing = visible as

  prepend : ∀ {s as t bs u} → V.Runs s as t → visible as ≡ true →
    Raw.Executes (inside t) bs u →
    Raw.Executes (inside s) (map O.innerAct as ++ bs) u
  prepend V.stop _ tail = tail
  prepend (V.more {a = a} eq rest) vis tail with MWait.pollPeer (O.innerAct a) in kind
  ... | nothing = Raw.next (liftVisible kind eq) (prepend rest vis tail)
    where
    liftVisible : ∀ {s t} → MWait.pollPeer (O.innerAct a) ≡ nothing →
      V.advance a s ≡ just t → MWait.step (O.innerAct a) (inside s) ≡ just (inside t)
    liftVisible {s} {t} noPoll taken rewrite noPoll =
      Old.B.R.B.lift-edge {s = s} {t = t} {a = a} nothing taken
  ... | just _ with vis
  ...   | ()

  before = Acquire.actions ++ (Startup.actions ++ (Established.actions ++ Results.actions))
  toClose : V.Runs initial before Old.beforeClose
  toClose = append Acquire.path (append Startup.path (append Established.path
    (Old.certify Results.actions Established.s19 {t = Old.beforeClose} refl)))

  followup : V.Runtime
  followup = snapshot (from-just (V.advance Old.poll Old.beforeClose))

  timeoutActions = ps (Sub.monitorStep (ident 0) Jobs.enter) ∷
                   ps (Sub.monitorStep (ident 0) Jobs.operationTimeout) ∷ []
  toTimeout : V.Runs followup timeoutActions Old.afterTimeout
  toTimeout = Old.certify timeoutActions followup refl

  teardown = Mux.actions ++ Old.cleanup
  toDemotion : V.Runs Old.afterTimeout teardown Old.afterCleanup
  toDemotion = append (Old.certify Mux.actions Old.afterTimeout {t = Old.afterMux} refl)
    (Old.certify Old.cleanup Old.afterMux {t = Old.afterCleanup} refl)

-- Before CM demotion there is no wake. Once the map cleanup commits the
-- same read becomes available, and the followup can then consume Cold.
before-demotion-waits : MWait.step Old.outerPoll (inside Old.afterTimeout) ≡ nothing
before-demotion-waits = refl

-- The first hidden wake starts the close followup. The second publishes Cold.
result-wakes : MWait.step Old.outerPoll (inside Old.beforeClose) ≡ just (inside followup)
result-wakes = refl

demotion-wakes : MWait.step Old.outerPoll (inside Old.afterCleanup) ≡ just Old.outerLoop
demotion-wakes = refl

abstract
  reached : Raw.Executes Old.start (map O.innerAct Old.schedule) Old.outerLoop
  reached = prepend toClose refl (Raw.next {a = Old.outerPoll} result-wakes
    (prepend toTimeout refl (prepend toDemotion refl
      (Raw.next {a = Old.outerPoll} demotion-wakes Raw.done))))

-- The very next read has no new observation. The visible followup can consume
-- Cold at precisely the same reached outer state.
repeat-waits : MWait.step Old.outerPoll Old.outerLoop ≡ nothing
repeat-waits = refl

followup-enabled : MWait.step (O.innerAct Old.observeCold) Old.outerLoop ≡
  just (inside (from-just (V.advance Old.observeCold Old.loop)))
followup-enabled = Old.B.R.B.lift-edge {s = Old.loop} {a = Old.observeCold} nothing Old.observe-cold-enabled
