{-# OPTIONS --guardedness #-}

-- Reuse the initialized outbound lifecycle. The warm protocol returns before
-- the governor starts a close job, so the physical monitor owns the close.
module ConnectionManagement.Negative.SupervisedPollLoop where

open import ConnectionManagement.Negative.OutboundCleanLifecycleSupport
open import Data.List using (map)
open import Data.Maybe using (Maybe; from-just; nothing)
open import Function using (case_of_)
import ConnectionManagement.Negative.OutboundCleanLifecycleAcquire as Acquire
import ConnectionManagement.Negative.OutboundCleanLifecycleStartup as Startup
import ConnectionManagement.Negative.TimeoutCoolingEstablished as Established
import ConnectionManagement.Negative.TimeoutCoolingResults as Results
import ConnectionManagement.Negative.TimeoutCoolingMux as Mux
import ConnectionManagement.Negative.TimeoutCoolingOwned as Cleanup
import ConnectionManagement.Subsystem as Sub
import ConnectionManagement.Rules.PeerJobs as J
import ConnectionManagement.CSP.SupervisedBehavior as Behavior
import ConnectionManagement.Rules.PoolRelays as Relays
import ConnectionManagement.Negative.MuxPublicationInboundFixtures as I
open import Process_Trees using (ExtI)
open import Relation.Nullary using (¬_)

-- Evaluate the actual dispatcher. Refused edges propagate failure.
replay : List V.Event → V.Runtime → Maybe V.Runtime
replay [] s = just s
replay (a ∷ as) s with V.advance a s
... | nothing = nothing
... | just t = replay as t

-- A successful computation certifies every edge of the supplied schedule.
certify : ∀ as s {t} → replay as s ≡ just t → V.Runs s as t
certify [] s refl = V.stop
certify (a ∷ as) s eq with V.advance a s in edge
... | nothing = case eq of λ ()
... | just t = V.more {a = a} edge (certify as t eq)

-- The timeout drives the same physical shutdown as the governor-job witness.
poll : V.Event
poll = V.pollResults (ident 0) (ident 50)

closeCall : List V.Event
closeCall = poll ∷ ps (Sub.monitorStep (ident 0) J.enter) ∷
  ps (Sub.monitorStep (ident 0) J.operationTimeout) ∷ []

cleanup : List V.Event
cleanup = Cleanup.a1 ∷ Cleanup.a2 ∷ Cleanup.a3 ∷ Cleanup.a4 ∷ Cleanup.a5 ∷
  Cleanup.a6 ∷ Cleanup.a7 ∷ Cleanup.a8 ∷ Cleanup.a9 ∷ Cleanup.a10 ∷ []

beforeClose afterTimeout afterMux afterCleanup loop : V.Runtime
beforeClose = snapshot (from-just (replay Results.actions Established.s19))
afterTimeout = snapshot (from-just (replay closeCall beforeClose))
afterMux = snapshot (from-just (replay Mux.actions afterTimeout))
afterCleanup = snapshot (from-just (replay cleanup afterMux))
loop = snapshot (from-just (V.advance poll afterCleanup))

-- After the Cold observation, the monitor's awaiting followup keeps the
-- physical monitor observing. Polling again restores exactly those fields.
repeat-poll : V.advance poll loop ≡ just loop
repeat-poll = refl

-- The witness starts at the existing initialized runtime.
schedule : List V.Event
schedule = Acquire.actions ++ (Startup.actions ++ (Established.actions ++
  (Results.actions ++ (closeCall ++ (Mux.actions ++ (cleanup ++ (poll ∷ [])))))))

schedule-length : length schedule ≡ 112
schedule-length = refl

abstract
  reached-loop : V.Runs initial schedule loop
  reached-loop = append Acquire.path (append Startup.path (append Established.path
    (append (certify Results.actions Established.s19 {t = beforeClose} refl)
    (append (certify closeCall beforeClose {t = afterTimeout} refl)
    (append (certify Mux.actions afterTimeout {t = afterMux} refl)
    (append (certify cleanup afterMux {t = afterCleanup} refl)
      (V.more {a = poll} refl V.stop)))))))

-- The followup can really observe Cold and advance. The self-loop is a
-- competing schedule that can indefinitely skip this enabled action.
observeCold : V.Event
observeCold = ps (Sub.monitorStep (ident 0) J.observeCold)

observe-cold-enabled : V.advance observeCold loop ≡ just (from-just (V.advance observeCold loop))
observe-cold-enabled = refl

poll-after-observe-refused : V.advance poll (from-just (V.advance observeCold loop)) ≡ nothing
poll-after-observe-refused = refl

module B = Behavior I.bearerClosed classify capability
module O = B.O
open import Semantics.DivergenceFree {E = B.R.B.Channel} {I = ExtI B.R.B.Channel}
  using (DivergenceFree)

-- Lift the initialized inner run through the actual outer dispatcher.
start outerLoop : O.Outer
start = O.outer initial (Relays.initial false)
outerLoop = O.outer loop (Relays.initial false)
outerPoll : O.OuterAction
outerPoll = O.innerAct poll

abstract
  reached-outer-loop : O.Executes start (map O.innerAct schedule) outerLoop
  reached-outer-loop = B.R.B.lift-run nothing reached-loop

-- Any behavioral hiding policy that hides this read admits a silent run.
module Under (internal : O.OuterAction → Bool) where
  module H = B.View internal
  infinite-poll : internal outerPoll ≡ true → H.SilentRun outerLoop
  infinite-poll hidden .H.SilentRun.destination = outerLoop
  infinite-poll hidden .H.SilentRun.event = outerPoll
  infinite-poll hidden .H.SilentRun.hidden = hidden
  infinite-poll hidden .H.SilentRun.taken =
    B.R.B.lift-edge {s = loop} {t = loop} {a = poll} nothing repeat-poll
  infinite-poll hidden .H.SilentRun.tail = infinite-poll hidden

  poll-refutes-livelock-freedom : internal outerPoll ≡ true → ¬ DivergenceFree (H.Hidden start)
  poll-refutes-livelock-freedom hidden free =
    H.no-livelock-inv free (B.R.B.to-raw reached-outer-loop) (infinite-poll hidden)

module Polls = Under B.monitorPolls

-- The concrete policy keeps environment inputs and all other labels visible.
not-divergence-free : ¬ DivergenceFree (Polls.H.Hidden start)
not-divergence-free = Polls.poll-refutes-livelock-freedom refl
