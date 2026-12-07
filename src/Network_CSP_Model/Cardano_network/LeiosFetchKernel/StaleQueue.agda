{-# OPTIONS --guardedness #-}

-- F5 at upstream commit a030e37fe37dabe277ca5ff3addd06f798d13f38.
-- C/ = ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/.
-- C/MiniProtocol/LeiosFetch/Decision.hs:909-918,1017-1037 checks focus and charges.
-- C/MiniProtocol/LeiosFetch/Decision.hs:1095-1120,1152-1156 batches closure requests.
-- C/MiniProtocol/LeiosFetch/Kernel.hs:540,589-603 publishes after releasing the lock.
-- C/MiniProtocol/LeiosFetch/Kernel.hs:655-667 and Decision.hs:579-585 prune the point.
-- C/MiniProtocol/LeiosFetch/Client/Replies.hs:235-238 pops without a focus check.
-- C/MiniProtocol/LeiosFetch/Client.hs:113-137 may wait before sending the held job.
-- C/MiniProtocol/LeiosFetch/Client/Replies.hs:287-289,610-617 refunds replies.
-- The model uses one point, one peer and one unit of charge per request.
module Cardano_network.LeiosFetchKernel.StaleQueue where

open import Data.Bool using (Bool; false; true)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; map)
open import Data.Maybe using (Maybe; nothing; just)
import Data.Maybe as Maybe
open import Data.Nat using (ℕ; zero; suc; _<ᵇ_)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)

import Cardano_network.mini-protocols.node2node.LeiosNotifyPipeLookahead.OperationalTree as OperationalTree

-- The candidate policies filter queued work at prune or check focus at send.
data Mode : Set where
  AsBuilt FilterOnPrune CheckAtSend : Mode

-- Track charged requests awaiting publication, queued, held by the client, or sent.
record St : Set where
  constructor st
  field
    focus : Bool
    pending queued : ℕ
    held : Bool
    inflight : ℕ

open St public

-- Each action is visible, including the handoffs before a send.
data Act : Set where
  charge publish prune pop send dropHeld reply : Act

-- The point begins in focus with no outstanding charge.
s₀ : St
s₀ = st true 0 0 false 0

private
  -- Two slots suffice to model a wait at full depth.
  k : ℕ
  k = 2

  -- Sending consumes the held job and occupies a free slot.
  sendHeld : St → Maybe St
  sendHeld s with held s | inflight s <ᵇ k
  ... | true | true = just (record s { held = false ; inflight = suc (inflight s) })
  ... | _ | _ = nothing

-- Apply a single action under the chosen queue policy.
step : Mode → St → Act → Maybe St
step _ s charge with focus s
... | false = nothing
... | true = just (record s { pending = suc (pending s) })
-- Per-request publish over-approximates upstream, which publishes all request
-- lists from one decision in one STM transaction (Kernel.hs:589-603).
step _ s publish with pending s
... | zero = nothing
... | suc p = just (record s { pending = p ; queued = suc (queued s) })
step m s prune with focus s | m
... | false | _ = nothing
... | true | FilterOnPrune = just (record s { focus = false ; queued = zero })
... | true | _ = just (record s { focus = false })
step _ (st f p (suc q) false i) pop = just (st f p q true i)
step _ _ pop = nothing
-- In CheckAtSend, send marks the client's commitment in the STM decision that
-- checks focus after any depth wait. Once that decision sees the prune, it
-- cannot commit the request. The driver yields separately. A prior commitment
-- can still reach the wire after prune, in the ephemeral window with no blocking
-- before yield, as in LeiosNotify/Client.hs:151-184 and Driver.hs:304-307.
step CheckAtSend (st false p q h i) send = nothing
step _ s send = sendHeld s
-- Dropping the stale held job releases its unit of charge.
step CheckAtSend (st false p q true i) dropHeld = just (st false p q false i)
step _ _ dropHeld = nothing
-- Reply handling refunds the sent request. Collection is abstracted into the
-- availability of a slot once that reply is handled.
step _ s reply with inflight s
... | zero = nothing
... | suc i = just (record s { inflight = i })

private
  -- Count stale sends in a suffix starting with the given focus flag.
  staleFrom : Bool → List Act → ℕ
  staleFrom _ [] = 0
  staleFrom _ (prune ∷ w) = staleFrom false w
  staleFrom true (send ∷ w) = staleFrom true w
  staleFrom false (send ∷ w) = suc (staleFrom false w)
  staleFrom f (_ ∷ w) = staleFrom f w

-- Count send actions after the first prune (commitments in CheckAtSend).
staleSends : List Act → ℕ
staleSends = staleFrom true

private
  -- Pair a candidate target with the equation identifying it as the step result.
  visible-result : ∀ {m s a} (target : Maybe St) → step m s a ≡ target →
    Maybe (Σ[ t ∈ St ] step m s a ≡ just t)
  visible-result nothing _ = nothing
  visible-result (just t) eq = just (t , eq)

  -- Forgetting the step equation recovers the original candidate.
  visible-result-target : ∀ {m s a} (target : Maybe St) (eq : step m s a ≡ target) →
    Maybe.map proj₁ (visible-result {m} {s} {a} target eq) ≡ target
  visible-result-target nothing _ = refl
  visible-result-target (just _) _ = refl

  -- A successful application of step gives the target and its transition proof.
  visible : (m : Mode) (s : St) (a : Act) → Maybe (Σ[ t ∈ St ] step m s a ≡ just t)
  visible m s a = visible-result {m} {s} {a} (step m s a) refl

  -- Every successful step appears in the visible offer map.
  visible-complete : ∀ {m s a t} → step m s a ≡ just t →
    Maybe.map proj₁ (visible m s a) ≡ just t
  visible-complete {m} {s} {a} eq =
    trans (visible-result-target {m} {s} {a} (step m s a) refl) eq

  -- There are no scheduler choices apart from the visible actions.
  hidden : (s : St) → ⊥ → Maybe (Σ[ t ∈ St ] ⊥)
  hidden s ()

  -- Completeness for hidden moves follows from their empty relation.
  hidden-complete : ∀ {s t} → ⊥ → Σ[ c ∈ ⊥ ] Maybe.map proj₁ (hidden s c) ≡ just t
  hidden-complete ()

-- Compile the machine for each queued-request policy.
module Inst (m : Mode) =
  OperationalTree St Act ⊥ ⊥ (λ s a t → step m s a ≡ just t) (λ _ _ → ⊥)
    (visible m) hidden
    (λ {s a t} → visible-complete {m} {s} {a} {t})
    (λ {s t} → hidden-complete {s} {t})
    (λ _ → nothing) (λ _ → refl) (λ _ → refl)

open Inst public using (Run; stop; internal; visibleStep; run-intro; run-elim)

-- The queued-request process starts at the supplied machine state.
Sys : (m : Mode) → St → Inst.Proc m
Sys = Inst.tree

-- An action is observed as the compiler's operation event.
event : ∀ {m} → Act → Inst.LTS.Event m
event {m} = Inst.event m

-- The compiler's termination-free trace relation.
module Traces = Inst.Traces

private
  -- The trace relation instantiated for the as-built policy.
  module AsBuiltTraces = Traces AsBuilt

  -- The as-built client sends a job that was queued before pruning.
  stale-word : List Act
  stale-word = charge ∷ publish ∷ prune ∷ pop ∷ send ∷ []

  -- The unfocused point now has one outstanding request.
  stale-end : St
  stale-end = st false 0 0 false 1

-- The as-built client can send after the point was pruned.
stale-run : Run AsBuilt s₀ stale-word stale-end
stale-run =
  visibleStep {m = AsBuilt} {t = st true 1 0 false 0} refl $
  visibleStep {t = st true 0 1 false 0} refl $
  visibleStep {t = st false 0 1 false 0} refl $
  visibleStep {t = st false 0 0 true 0} refl $
  visibleStep {t = stale-end} refl stop

-- The as-built word contains exactly one stale send.
stale-count : staleSends stale-word ≡ 1
stale-count = refl

-- The stale send is visible in an as-built process trace.
stale-trace : Sys AsBuilt s₀ AsBuiltTraces.⟹∖√⟨ map (event {m = AsBuilt}) stale-word ⟩
  Sys AsBuilt stale-end
stale-trace = run-intro AsBuilt {es = stale-word} stale-run

-- Pruning leaves the point unfocused with one unit still charged in the queue.
stale-charge : Run AsBuilt s₀ (charge ∷ publish ∷ prune ∷ []) (st false 0 1 false 0)
stale-charge =
  visibleStep {m = AsBuilt} {t = st true 1 0 false 0} refl $
  visibleStep {t = st true 0 1 false 0} refl $
  visibleStep {t = st false 0 1 false 0} refl stop

private
  -- The already-charged job is published after pruning, then popped and sent.
  -- This witness needs only one request in the pending publication.
  pending-word : List Act
  pending-word = charge ∷ prune ∷ publish ∷ pop ∷ send ∷ []

  -- Pop a third job at full depth, prune while holding it, then free a slot.
  held-word : List Act
  held-word =
    charge ∷ charge ∷ charge ∷ publish ∷ publish ∷ publish ∷
    pop ∷ send ∷ pop ∷ send ∷ pop ∷ prune ∷ reply ∷ send ∷ []

-- Queue filtering misses a pending publication, allowing one stale send.
filter-misses-pending : Run FilterOnPrune s₀ pending-word stale-end ×
  (staleSends pending-word ≡ 1)
filter-misses-pending = pending-run , refl
  where
  -- The queue is empty at prune time and receives the pending request later.
  pending-run : Run FilterOnPrune s₀ pending-word stale-end
  pending-run =
    visibleStep {m = FilterOnPrune} {t = st true 1 0 false 0} refl $
    visibleStep {t = st false 1 0 false 0} refl $
    visibleStep {t = st false 0 1 false 0} refl $
    visibleStep {t = st false 0 0 true 0} refl $
    visibleStep {t = stale-end} refl stop

-- Queue filtering misses a job held at full depth, allowing one stale send.
filter-misses-held : Run FilterOnPrune s₀ held-word (st false 0 0 false 2) ×
  (staleSends held-word ≡ 1)
filter-misses-held = held-run , refl
  where
  -- The client can send the stale held job once the earlier reply frees a slot.
  held-run : Run FilterOnPrune s₀ held-word (st false 0 0 false 2)
  held-run =
    visibleStep {m = FilterOnPrune} {t = st true 1 0 false 0} refl $
    visibleStep {t = st true 2 0 false 0} refl $
    visibleStep {t = st true 3 0 false 0} refl $
    visibleStep {t = st true 2 1 false 0} refl $
    visibleStep {t = st true 1 2 false 0} refl $
    visibleStep {t = st true 0 3 false 0} refl $
    visibleStep {t = st true 0 2 true 0} refl $
    visibleStep {t = st true 0 2 false 1} refl $
    visibleStep {t = st true 0 1 true 1} refl $
    visibleStep {t = st true 0 1 false 2} refl $
    visibleStep {t = st true 0 0 true 2} refl $
    visibleStep {t = st false 0 0 true 2} refl $
    visibleStep {t = st false 0 0 true 1} refl $
    visibleStep {t = st false 0 0 false 2} refl stop

private
  -- A disabled operation is harmless and an enabled one must meet its postcondition.
  data Checked (P : St → Set) : Maybe St → Set where
    disabled : Checked P nothing
    enabled : ∀ {t} → P t → Checked P (just t)

  -- A successful step identifies the state for which the postcondition holds.
  checked-target : ∀ {P r t} → Checked P r → r ≡ just t → P t
  checked-target (enabled proof) refl = proof

  -- Each enabled CheckAtSend step adds no stale send and tracks focus.
  fixed-step : ∀ {s} (a : Act) →
    Checked (λ t → ∀ w → staleFrom (focus s) (a ∷ w) ≡ staleFrom (focus t) w)
      (step CheckAtSend s a)
  fixed-step {st false p q h i} charge = disabled
  fixed-step {st true p q h i} charge = enabled (λ _ → refl)
  fixed-step {s} publish with pending s
  ... | zero = disabled
  ... | suc _ = enabled (λ _ → refl)
  fixed-step {s} prune with focus s
  ... | false = disabled
  ... | true = enabled (λ _ → refl)
  fixed-step {st f p zero h i} pop = disabled
  fixed-step {st f p (suc q) false i} pop = enabled (λ _ → refl)
  fixed-step {st f p (suc q) true i} pop = disabled
  fixed-step {st false p q h i} send = disabled
  fixed-step {st true p q h i} send with h | i <ᵇ k
  ... | true | true = enabled (λ _ → refl)
  ... | true | false = disabled
  ... | false | _ = disabled
  fixed-step {st false p q true i} dropHeld = enabled (λ _ → refl)
  fixed-step {st false p q false i} dropHeld = disabled
  fixed-step {st true p q h i} dropHeld = disabled
  fixed-step {s} reply with inflight s
  ... | zero = disabled
  ... | suc _ = enabled (λ _ → refl)

  -- Induct on an execution from any CheckAtSend state to rule out stale sends.
  fixed-run : ∀ {s w t} → Run CheckAtSend s w t → staleFrom (focus s) w ≡ 0
  fixed-run stop = refl
  fixed-run (internal () _)
  fixed-run {s} (visibleStep {a = a} {es = w} eq tail) =
    trans (checked-target (fixed-step {s} a) eq w) (fixed-run tail)

-- No finite CheckAtSend trace commits a request after the model's prune.
no-stale-send : ∀ {w P} →
  Traces._⟹∖√⟨_⟩_ CheckAtSend (Sys CheckAtSend s₀) (map (event {m = CheckAtSend}) w) P →
  staleSends w ≡ 0
no-stale-send {w} trace with run-elim CheckAtSend {es = w} trace
... | _ , run , _ = fixed-run run

-- CheckAtSend still permits the complete lifecycle of a focused request.
fixed-sends-while-focused : Run CheckAtSend s₀ (charge ∷ publish ∷ pop ∷ send ∷ reply ∷ []) s₀
fixed-sends-while-focused =
  visibleStep {m = CheckAtSend} {t = st true 1 0 false 0} refl $
  visibleStep {t = st true 0 1 false 0} refl $
  visibleStep {t = st true 0 0 true 0} refl $
  visibleStep {t = st true 0 0 false 1} refl $
  visibleStep {t = s₀} refl stop
