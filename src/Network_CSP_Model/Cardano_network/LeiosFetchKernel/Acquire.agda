{-# OPTIONS --guardedness #-}

-- One point and one transaction job, with no null-pool body branch.
-- R:410-432 and R:711-726 give the broadcast-before-install order.
-- See README.md for the citation key, cancellation and redundant requests.
module Cardano_network.LeiosFetchKernel.Acquire where

open import Data.Bool using (Bool; false; true)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; nothing; just)
import Data.Maybe as Maybe
open import Data.Nat using (ℕ; suc)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)

import Cardano_network.mini-protocols.node2node.LeiosNotifyPipeLookahead.OperationalTree as OperationalTree

-- The two peers can both have a request for the point in flight.
data Peer : Set where
  pa pb : Peer

-- The policies place the emission inside or after the lock and control cancellation.
data Mode : Set where
  AsBuilt EmitAfter Masked : Mode

-- An acquired body carries the number of transaction jobs still needed.
data EbSt : Set where
  noBody : EbSt
  bodyAcq : ℕ → EbSt

-- Request, callback, emission and installation are distinct thread phases.
data Phase : Set where
  idle awaitB awaitT enteredB emittedB enteredT emittedT installedB installedT dead : Phase

-- The lock records its holder and the state to restore on cancellation.
record St : Set where
  constructor st
  field
    eb : EbSt
    lock : Maybe (Peer × EbSt)
    phA phB : Phase
    -- These counters record every emission, including emissions before rollback.
    nEb nTxs : ℕ

open St public

-- All scheduler moves are observable, with the acting peer in the payload.
data Act : Set where
  request enter acqEb acqTxs install cancel : Peer → Act

-- Both peers begin idle with an unacquired body and an empty lock.
s₀ : St
s₀ = st noBody nothing idle idle 0 0

-- Read the acting peer's phase.
ph : Peer → St → Phase
ph pa = phA
ph pb = phB

-- Replace only the acting peer's phase.
setPhase : Peer → Phase → St → St
setPhase pa k s = record s { phA = k }
setPhase pb k s = record s { phB = k }

-- An idle peer reads outstanding work when the lock is free.
requestStep : Phase → Maybe (Peer × EbSt) → EbSt → Peer → St → Maybe St
requestStep idle nothing noBody p s = just (setPhase p awaitB s)
requestStep idle nothing (bodyAcq (suc _)) p s = just (setPhase p awaitT s)
requestStep _ _ _ _ _ = nothing

-- A reply either takes the lock for outstanding work or is discarded as redundant.
enterStep : Phase → Maybe (Peer × EbSt) → EbSt → Peer → St → Maybe St
enterStep awaitB nothing noBody p s =
  just (setPhase p enteredB (record s { lock = just (p , noBody) }))
enterStep awaitB nothing (bodyAcq _) p s = just (setPhase p idle s)
enterStep awaitT nothing noBody p s = just (setPhase p idle s)
enterStep awaitT nothing (bodyAcq 0) p s = just (setPhase p idle s)
enterStep awaitT nothing (bodyAcq 1) p s =
  just (setPhase p enteredT (record s { lock = just (p , bodyAcq 1) }))
enterStep awaitT nothing (bodyAcq (suc (suc _))) p s = just (setPhase p idle s)
enterStep _ _ _ _ _ = nothing

-- Emit a body acquisition in the mode's callback phase and count it permanently.
emitEbStep : Mode → Phase → Peer → St → Maybe St
emitEbStep AsBuilt enteredB p s =
  just (setPhase p emittedB (record s { nEb = suc (nEb s) }))
emitEbStep Masked enteredB p s =
  just (setPhase p emittedB (record s { nEb = suc (nEb s) }))
emitEbStep EmitAfter installedB p s =
  just (setPhase p idle (record s { nEb = suc (nEb s) }))
emitEbStep _ _ _ _ = nothing

-- Emit the sole job's acquisition in the mode's callback phase and count it permanently.
emitTxsStep : Mode → Phase → Peer → St → Maybe St
emitTxsStep AsBuilt enteredT p s =
  just (setPhase p emittedT (record s { nTxs = suc (nTxs s) }))
emitTxsStep Masked enteredT p s =
  just (setPhase p emittedT (record s { nTxs = suc (nTxs s) }))
emitTxsStep EmitAfter installedT p s =
  just (setPhase p idle (record s { nTxs = suc (nTxs s) }))
emitTxsStep _ _ _ _ = nothing

-- Install the settlement and release the lock at the mode's installation phase.
installStep : Mode → Phase → Peer → St → Maybe St
installStep AsBuilt emittedB p s =
  just (setPhase p idle (record s { eb = bodyAcq 1 ; lock = nothing }))
installStep Masked emittedB p s =
  just (setPhase p idle (record s { eb = bodyAcq 1 ; lock = nothing }))
installStep AsBuilt emittedT p s =
  just (setPhase p idle (record s { eb = bodyAcq 0 ; lock = nothing }))
installStep Masked emittedT p s =
  just (setPhase p idle (record s { eb = bodyAcq 0 ; lock = nothing }))
installStep EmitAfter enteredB p s =
  just (setPhase p installedB (record s { eb = bodyAcq 1 ; lock = nothing }))
installStep EmitAfter enteredT p s =
  just (setPhase p installedT (record s { eb = bodyAcq 0 ; lock = nothing }))
installStep _ _ _ _ = nothing

-- Decide whether the acting peer is the lock holder.
samePeer : Peer → Peer → Bool
samePeer pa pa = true
samePeer pb pb = true
samePeer _ _ = false

-- A holder rolls back when the policy permits it. A nonholder leaves the lock alone.
cancelHeld : Mode → Bool → EbSt → Peer → St → Maybe St
cancelHeld _ false _ p s = just (setPhase p dead s)
cancelHeld Masked true _ _ _ = nothing
cancelHeld AsBuilt true old p s =
  just (setPhase p dead (record s { eb = old ; lock = nothing }))
cancelHeld EmitAfter true old p s =
  just (setPhase p dead (record s { eb = old ; lock = nothing }))

-- Cancellation kills a live peer, subject to the policy if it holds the lock.
cancelStep : Mode → Phase → Maybe (Peer × EbSt) → Peer → St → Maybe St
cancelStep _ dead _ _ _ = nothing
cancelStep _ _ nothing p s = just (setPhase p dead s)
cancelStep m _ (just (q , old)) p s = cancelHeld m (samePeer p q) old p s

-- Dispatch each visible operation using the acting peer's phase.
step : Mode → St → Act → Maybe St
step _ s (request p) = requestStep (ph p s) (lock s) (eb s) p s
step _ s (enter p) = enterStep (ph p s) (lock s) (eb s) p s
step m s (acqEb p) = emitEbStep m (ph p s) p s
step m s (acqTxs p) = emitTxsStep m (ph p s) p s
step m s (install p) = installStep m (ph p s) p s
step m s (cancel p) = cancelStep m (ph p s) (lock s) p s

-- Count observable body emissions in a word.
nAcqEb : List Act → ℕ
nAcqEb [] = 0
nAcqEb (acqEb _ ∷ w) = suc (nAcqEb w)
nAcqEb (_ ∷ w) = nAcqEb w

-- Count observable transaction acquisition emissions in a word.
nAcqTxs : List Act → ℕ
nAcqTxs [] = 0
nAcqTxs (acqTxs _ ∷ w) = suc (nAcqTxs w)
nAcqTxs (_ ∷ w) = nAcqTxs w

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

-- Compile the machine for each cancellation and emission policy.
module Inst (m : Mode) =
  OperationalTree St Act ⊥ ⊥ (λ s a t → step m s a ≡ just t) (λ _ _ → ⊥)
    (visible m) hidden
    (λ {s a t} → visible-complete {m} {s} {a} {t})
    (λ {s t} → hidden-complete {s} {t})
    (λ _ → nothing) (λ _ → refl) (λ _ → refl)

open Inst public using (Run; stop; internal; visibleStep; run-intro; run-elim)

-- The acquisition process starts at the supplied machine state.
Sys : (m : Mode) → St → Inst.Proc m
Sys = Inst.tree

-- An action is observed as the compiler's operation event.
event : ∀ {m} → Act → Inst.LTS.Event m
event {m} = Inst.event m

-- The compiler's termination-free trace relation.
module Traces = Inst.Traces
