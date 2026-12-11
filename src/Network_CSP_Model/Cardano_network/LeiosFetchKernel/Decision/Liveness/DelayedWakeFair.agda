{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.DelayedWakeFair where

open import Cardano_network.LeiosFetchKernel.Decision.Liveness.ConcreteTrace
open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat using (ℕ; zero; suc)
open import Function using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)
open import Semantics.LTL.Fairness {E = Inst.Events} {I = Inst.Branches}
  using (WEnabled; enabledAt)

open import Cardano_network.LeiosFetchKernel.Decision.Liveness.DelayedWakeRun

open import Cardano_network.LeiosFetchKernel.Decision.Liveness.DelayedWakeTrace

-- A continuously enabled wake certifies that every bit is false.
all-false : ∀ b h → (∀ k → enabledAt (Exact wake) (await b h) k) →
  ∀ n → b n ≡ false
all-false b h continuous zero with b zero
... | false = refl
... | true = ⊥-elim (resume-breaks-wake h (continuous 1))
all-false b h continuous (suc n) with b zero
... | false = all-false (b ∘ suc) (suc h) (λ k → continuous (suc k)) n
... | true = ⊥-elim (resume-breaks-wake h (continuous 1))

-- Excluding an all-false stream proves the existing weak fairness condition.
await-wake-fair : ∀ b h → ¬ (∀ i → b i ≡ false) → Fair (Exact wake) (await b h)
await-wake-fair b h not-all-false zero continuous =
  ⊥-elim (not-all-false (all-false b h continuous))
await-wake-fair b h not-all-false (suc n) continuous with b zero in bit
... | true = FairClasses.fair-wake (resume-weak-fair h) (suc n) continuous
... | false = await-wake-fair (b ∘ suc) (suc h)
  (λ remaining → not-all-false λ { zero → bit ; (suc i) → remaining i }) n continuous

-- The other service classes are disabled while scanning false bits.
await-other-fair : ∀ {C : Event → Set} →
  (∀ h → WEnabled C (Sys (waiting-at h)) → ⊥) →
  (∀ h → Fair C (resume h)) → ∀ b h → Fair C (await b h)
await-other-fair never resumed b h zero continuous with b zero
... | false = ⊥-elim (never h (continuous zero))
... | true = resumed h zero continuous
await-other-fair never resumed b h (suc n) continuous with b zero
... | false = await-other-fair never resumed (b ∘ suc) (suc h) n continuous
... | true = resumed h (suc n) continuous

