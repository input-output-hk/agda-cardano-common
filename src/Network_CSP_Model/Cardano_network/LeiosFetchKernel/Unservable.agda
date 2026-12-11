{-# OPTIONS --guardedness #-}

-- One uncertified endorser block P, offered by A and requested by B.
-- The offer action folds publication, delivery, validation, and focus into one
-- step. A's relay needs an acquisition for a point still in its notify log
-- (NotifyLog.hs:207-217). B must receive a non-repeated body offer from a peer
-- that announced the point. The point must be at or above B's prune slot and
-- within its ledger forecast horizon, with a positive body size within the
-- forecast bound (LeiosNotify/Client/State.hs:234-250). An election at B must
-- independently focus on the point (Decision.hs:909-918).
--
-- Requiring expiry before promotion is a model assumption stronger than the
-- documented margin against the downstream peer's published immutable tip
-- (Validation.hs:394-420). The published tip advances after LeiosDB promotion
-- (Background.hs:244-260).
--
-- The server's partition lookup is the decision point for serve and throw.
-- A successful volatile lookup can precede promotion even when the server
-- finishes serving afterward (Read.hs:123-143, LeiosFetch.hs:120-129).
--
-- Offer and expiry: ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/Leios/NotifyLog.hs:195-217,163-170
-- Expiry margin: ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/Leios/AnnounceState.hs:99-113
-- Promotion: ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/Storage/ChainDB/Impl/Background.hs:244-260,272-291
-- Read partition: ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/Storage/LeiosDB/Impl/SQLite/Read.hs:123-143
-- Pruning and focus: ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/MiniProtocol/LeiosFetch/Decision.hs:501-507,579-585,933-976
-- Unknown point: ouroboros-consensus-diffusion/src/ouroboros-consensus-diffusion/Ouroboros/Consensus/Network/NodeToNode/LeiosFetch.hs:101-129,155-161
-- Connection failure: network-mux/src/Network/Mux.hs:404-410,518-525
-- README.md records the upstream pins and configuration assumptions.
module Cardano_network.LeiosFetchKernel.Unservable where

open import Data.Bool using (Bool; false; true)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; map)
open import Data.Maybe using (Maybe; nothing; just)
import Data.Maybe as Maybe
open import Data.Product using (Σ-syntax; _,_; proj₁)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)

import Cardano_network.mini-protocols.node2node.LeiosNotifyPipeLookahead.OperationalTree as OperationalTree

-- B starts idle, awaits the body, and is then served or disconnected.
data BPh : Set where
  idle awaiting served dropped : BPh

-- Track A's announcement, promotion and offer separately from B's fetch state.
record St : Set where
  constructor st
  field
    -- P is still in A's notify log.
    annA : Bool
    -- A reads P from the immutable partition after passing its slot.
    promA : Bool
    -- A has offered P's body to B.
    offA : Bool
    -- B still holds an unconsumed body offer from A for the focused point P.
    availB : Bool
    -- B's request phase.
    phB : BPh

open St public

-- Every action in this interleaving is visible.
data Act : Set where
  offer expire promote prune request serve throw : Act

-- A has announced P but has yet to offer or promote it.
s₀ : St
s₀ = st true false false false idle

-- Compute the target of an enabled action.
step : St → Act → Maybe St
step s offer with annA s | offA s | phB s
... | true | false | dropped = nothing
... | true | false | _ = just (record s { offA = true ; availB = true })
... | _ | _ | _ = nothing
step s expire with annA s
... | true = just (record s { annA = false })
... | false = nothing
step s promote with annA s | promA s
... | false | false = just (record s { promA = true })
... | _ | _ = nothing
step s prune with availB s | phB s
... | true | idle = just (record s { availB = false })
... | _ | _ = nothing
-- Assigning the request consumes the body offer (Decision.hs:959-963, Kernel.hs:590-603).
step s request with availB s | phB s
... | true | idle = just (record s { availB = false ; phB = awaiting })
... | _ | _ = nothing
step s serve with phB s | promA s
... | awaiting | false = just (record s { phB = served })
... | _ | _ = nothing
step s throw with phB s | promA s
... | awaiting | true = just (record s { phB = dropped })
... | _ | _ = nothing

private
  -- Pair a candidate target with its step equation.
  visible-result : ∀ {s a} (target : Maybe St) → step s a ≡ target →
    Maybe (Σ[ t ∈ St ] step s a ≡ just t)
  visible-result nothing _ = nothing
  visible-result (just t) eq = just (t , eq)

  -- Forgetting the equation recovers the candidate.
  visible-result-target : ∀ {s a} (target : Maybe St) (eq : step s a ≡ target) →
    Maybe.map proj₁ (visible-result {s} {a} target eq) ≡ target
  visible-result-target nothing _ = refl
  visible-result-target (just _) _ = refl

  -- A successful application of step gives an offer with its transition proof.
  visible : (s : St) (a : Act) → Maybe (Σ[ t ∈ St ] step s a ≡ just t)
  visible s a = visible-result {s} {a} (step s a) refl

  -- Every successful step occurs in the offer map.
  visible-complete : ∀ {s a t} → step s a ≡ just t →
    Maybe.map proj₁ (visible s a) ≡ just t
  visible-complete {s} {a} eq =
    trans (visible-result-target {s} {a} (step s a) refl) eq

  -- The model has no internal choices.
  hidden : St → ⊥ → Maybe (Σ[ t ∈ St ] ⊥)
  hidden _ ()

  -- No hidden transition needs to be realized.
  hidden-complete : ∀ {s t} → ⊥ → Σ[ c ∈ ⊥ ] Maybe.map proj₁ (hidden s c) ≡ just t
  hidden-complete ()

-- Compile the state machine into a process tree with no internal steps or returns.
module Inst =
  OperationalTree St Act ⊥ ⊥ (λ s a t → step s a ≡ just t) (λ _ _ → ⊥)
    visible hidden
    (λ {s a t} → visible-complete {s} {a} {t})
    (λ {s t} → hidden-complete {s} {t})
    (λ _ → nothing) (λ _ → refl) (λ _ → refl)

open Inst public using (Run; stop; visibleStep; run-intro; run-elim; event; module Traces)

-- The process starting at the supplied state.
Sys : St → Inst.Proc
Sys = Inst.tree

-- A offers P while its announcement is live and its body is still readable.
s₁ : St
s₁ = st true false true true idle

-- The offer is legitimate when made.
offer-legit : Run s₀ (offer ∷ []) s₁
offer-legit = visibleStep {t = s₁} refl stop

-- A obeys expiry before promotion, and B requests before pruning its offer.
dropped-word : List Act
dropped-word = offer ∷ expire ∷ promote ∷ request ∷ throw ∷ []

-- B is disconnected when A cannot read P in the immutable partition.
dropped-end : St
dropped-end = st false true true false dropped

-- The previously valid offer leads to a disconnect in this interleaving.
dropped-run : Run s₀ dropped-word dropped-end
dropped-run =
  visibleStep {t = s₁} refl $
  visibleStep {t = st false false true true idle} refl $
  visibleStep {t = st false true true true idle} refl $
  visibleStep {t = st false true true false awaiting} refl $
  visibleStep {t = dropped-end} refl stop

-- The run's endpoint has the disconnected phase.
dropped-phase : phB dropped-end ≡ dropped
dropped-phase = refl

-- The disconnect run also witnesses an observable trace of the process tree.
dropped-trace : Sys s₀ Traces.⟹∖√⟨ map event dropped-word ⟩ Sys dropped-end
dropped-trace = run-intro {es = dropped-word} dropped-run

-- The same offer can be fulfilled while A can still read P.
served-run : Run s₀ (offer ∷ request ∷ serve ∷ []) (st true false true false served)
served-run =
  visibleStep {t = s₁} refl $
  visibleStep {t = st true false true false awaiting} refl $
  visibleStep {t = st true false true false served} refl stop

-- The model requires expiry before promotion.
promote-needs-expiry : step s₀ promote ≡ nothing
promote-needs-expiry = refl
