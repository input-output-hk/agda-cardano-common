{-# OPTIONS --guardedness #-}

open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Level using (Lift; lift; _⊔_) renaming (suc to lsuc)
open import Process_Trees using (PTree)
open import Relation.Nullary using (¬_)

module Cardano_network.LeiosFetchKernel.Decision.Liveness.WitnessFairness
  {ℓ ℓe ℓi} {E : Set ℓ → Set ℓe} {I : Set ℓ → Set ℓi} where

open import Semantics.LTS {E = E} {I = I} using (Event)
open import Semantics.LTL.Fairness {E = E} {I = I}
  using (Fair; Fires; WEnabled; enabledAt)
open import Semantics.LTL.Traces_Based {E = E} {I = I}
  using (Trace; Frame; frameOf; frameState; atom; drop; tail; ◇ᵗ; ◇ᵗ-now; ◇ᵗ-later)

-- A service witness records a firing or disabledness at the observed state.
FiresOrDisabled : ∀ {ℓr ℓc} {R : Set ℓr} → (Event → Set ℓc) → Frame R → Set (lsuc ℓ ⊔ ℓe ⊔ ℓi ⊔ ℓr ⊔ ℓc)
FiresOrDisabled {ℓr} C f = Lift (lsuc ℓ ⊔ ℓe ⊔ ℓi ⊔ ℓr) (Fires C f) ⊎ ¬ WEnabled C (frameState f)

-- From every suffix, the class eventually fires or is disabled.
FairW : ∀ {ℓr ℓc} {R : Set ℓr} {t : PTree E I R} →
  (Event → Set ℓc) → Trace R t → Set _
FairW C tr = ∀ n → ◇ᵗ (atom (FiresOrDisabled C)) (drop n tr)

-- A continuously enabled class can only satisfy the firing side of the witness.
force-firing : ∀ {ℓr ℓc} {R : Set ℓr} {t : PTree E I R} {C : Event → Set ℓc}
  (tr : Trace R t) → (∀ k → enabledAt C tr k) →
  ◇ᵗ (atom (FiresOrDisabled C)) tr → ◇ᵗ (atom (Fires C)) tr
force-firing tr continuous (◇ᵗ-now (inj₁ (lift fires))) = ◇ᵗ-now fires
force-firing tr continuous (◇ᵗ-now (inj₂ disabled)) = ⊥-elim (disabled (continuous zero))
force-firing tr continuous (◇ᵗ-later future) =
  ◇ᵗ-later (force-firing (tail tr) (λ k → continuous (suc k)) future)

-- Continuous enabledness after a prefix transports to the corresponding suffix.
enabled-drop : ∀ {ℓr ℓc} {R : Set ℓr} {t : PTree E I R} {C : Event → Set ℓc}
  (tr : Trace R t) n →
  (∀ k → enabledAt C tr (n Data.Nat.+ k)) → ∀ k → enabledAt C (drop n tr) k
enabled-drop tr zero continuous k = continuous k
enabled-drop tr (suc n) continuous k = enabled-drop (tail tr) n continuous k

-- Witness-producing fairness implies standard weak fairness constructively.
FairW⇒Fair : ∀ {ℓr ℓc} {R : Set ℓr} {t : PTree E I R} {C : Event → Set ℓc}
  {tr : Trace R t} → FairW C tr → Fair C tr
FairW⇒Fair {C = C} {tr = tr} fair n continuous =
  force-firing {C = C} (drop n tr) (enabled-drop {C = C} tr n continuous) (fair n)
