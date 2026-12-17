{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.PendingStart where

open import Data.Bool using (Bool)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_; proj₁)
open import Relation.Binary using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans)
open import Relation.Nullary using (yes; no)
import Cardano_network.LeiosFetchKernel.Decision.Conservation as Conservation
import Cardano_network.LeiosFetchKernel.Decision.Liveness.Conditions as Conditions
import Cardano_network.LeiosFetchKernel.Decision.Liveness.PipelinePlacement as PipelinePlacement

-- Read the empty credit and local wire state from the reachable pending boundary.
module Start
  (Peer Point : Set)
  (_≟ᵖ_ : DecidableEquality Peer)
  (_≟ᴾ_ : DecidableEquality Point)
  (slotOf : Point → ℕ)
  (cap : Peer → ℕ)
  (depth : ℕ)
  (wellFormed : Point → Bool)
  (bodySize : Point → ℕ)
  where

  open Conditions Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
  open Conservation.Guarantees Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
    using (conserved; chargesOf)
  module Pipeline = PipelinePlacement.Pipeline Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize

  -- Other lifetimes contribute zero to Q's live-charge sum.
  zero-charges : ∀ q rs → (∀ {r} → r ∈ rs → owner r ≢ q) → chargesOf q rs ≡ 0
  zero-charges q [] _ = refl
  zero-charges q (r ∷ rs) none with q ≟ᵖ owner r
  ... | yes same = ⊥-elim (none (here refl) (sym same))
  ... | no _ = zero-charges q rs (λ active → none (there active))

  -- The corrected pending clauses imply the idle sender and receiver needed downstream.
  pending-idle : ∀ {s p q} → Pending p q s → Pipeline.Idle p q s
  pending-idle pending
    rewrite Pending.client-running pending | Pending.client-healthy pending
      | Pending.queue-empty pending | Pending.held-empty pending | Pending.inflight-empty pending
      | Pending.arrived-empty pending | Pending.writing-empty pending | Pending.written-empty pending =
    refl , refl
