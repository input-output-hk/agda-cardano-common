{-# OPTIONS --guardedness #-}

open import Data.Empty using (⊥-elim)
open import Data.Nat using (suc; zero)
open import Data.Sum using (inj₁; inj₂)
open import Level using (lift)
open import Process_Trees using (PTree)
open import Relation.Nullary using (Dec; yes; no; ¬_)

module Cardano_network.LeiosFetchKernel.Decision.Liveness.WitnessProgress
  {ℓ ℓe ℓi} {E : Set ℓ → Set ℓe} {I : Set ℓ → Set ℓi} where

open import Semantics.LTS {E = E} {I = I} using (Event)
open import Semantics.LTL.Fairness {E = E} {I = I} using (Fires; WEnabled)
open import Semantics.LTL.Traces_Based {E = E} {I = I}
  using (Trace; LTLᵗ; Frame; frameOf; frameState; atom; tail; ◇ᵗ; ◇ᵗ-now; ◇ᵗ-later)
open import Cardano_network.LeiosFetchKernel.Decision.Liveness.WitnessFairness {E = E} {I = I}

-- Witness fairness passes to the next suffix without changing the class.
fair-tail : ∀ {ℓr ℓc} {R : Set ℓr} {t : PTree E I R} {C : Event → Set ℓc}
  {tr : Trace R t} → FairW C tr → FairW C (tail tr)
fair-tail fair n = fair (suc n)
