{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.FairnessStrength where

open import Cardano_network.LeiosFetchKernel.Decision.Liveness.ConcreteTrace
open import Cardano_network.LeiosFetchKernel.Decision.Liveness.Delivery
open import Level using (Level)
open import Data.Empty using (⊥)
open import Data.Bool using (Bool; true; false)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ-syntax; _,_)
open import Function using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)
open import Semantics.LTL.Fairness {E = Inst.Events} {I = Inst.Branches}
  using (enabledAt)
open import Semantics.LTL.Traces_Based {E = Inst.Events} {I = Inst.Branches}
  using (◇ᵗ-now; ◇ᵗ-later; tail; tailIdx)

open import Cardano_network.LeiosFetchKernel.Decision.Liveness.DelayedWakeRun

open import Cardano_network.LeiosFetchKernel.Decision.Liveness.DelayedWakeTrace
open import Cardano_network.LeiosFetchKernel.Decision.Liveness.DelayedWakeFair

-- The scanning trace satisfies all nine service conditions.
await-fair : ∀ b h → ¬ (∀ i → b i ≡ false) → WeakFairness 7 0 (await b h)
await-fair b h not-all-false = record
  { fair-wake = await-wake-fair b h not-all-false
  ; fair-decide = await-other-fair {C = Decision} no-decision
      (λ h′ → FairClasses.fair-decide (resume-weak-fair h′)) b h
  ; fair-publish = await-other-fair {C = Exact publish} no-publish
      (λ h′ → FairClasses.fair-publish (resume-weak-fair h′)) b h
  ; fair-pop = await-other-fair {C = Exact (pop 0)} no-pop
      (λ h′ → FairClasses.fair-pop (resume-weak-fair h′)) b h
  ; fair-send = await-other-fair {C = Exact (send 0)} no-send
      (λ h′ → FairClasses.fair-send (resume-weak-fair h′)) b h
  ; fair-reply = await-other-fair {C = Exact (reply 0)} no-reply
      (λ h′ → FairClasses.fair-reply (resume-weak-fair h′)) b h
  ; fair-process = await-other-fair {C = ProcessBody 0 7} no-process
      (λ h′ → FairClasses.fair-process (resume-weak-fair h′)) b h
  ; fair-write = await-other-fair {C = Exact (writeDone 0 7)} no-write
      (λ h′ → FairClasses.fair-write (resume-weak-fair h′)) b h
  ; fair-settle = await-other-fair {C = Acquisition 7} no-settle
      (λ h′ → FairClasses.fair-settle (resume-weak-fair h′)) b h
  }

-- Any eventual settlement identifies a true input bit.
find-true : ∀ b h → ◇ᵗ (atom (Fires (Acquisition 7))) (await b h) →
  Σ[ i ∈ ℕ ] b i ≡ true
find-true b h evidence with b zero in bit
... | true = zero , bit
... | false with evidence
...   | ◇ᵗ-now (_ , ())
...   | ◇ᵗ-later later with find-true (b ∘ suc) (suc h) later
...     | i , hit = suc i , hit

-- MODEL-LEVEL proof-strength control: positive liveness under this weak fairness entails
-- Boolean Markov search. It is a statement about the strength of the Fair premise, not an
-- upstream execution: the waiting steps are orphan offers that the model leaves state-neutral,
-- for which upstream has no unbounded schedule (see orphanOffer in DelayedWakeRun). A
-- repeatable fresh-lifetime register/release pair would grow the waiting state with the delay,
-- so the resumed delivery would have to be proved from a delay-indexed state; not done here.
liveness-implies-markov : WeakAcquiredEbLive →
  ∀ b → ¬ (∀ i → b i ≡ false) → Σ[ i ∈ ℕ ] b i ≡ true
liveness-implies-markov live b not-all-false =
  find-true b (0)
    (live initial-reachable initial-pending
      (await b (0))
      (record { well-formed = refl
              ; on-prefix = await-allowed b (0) })
      (await-fair b (0) not-all-false))

-- A prerequisite that survives every step cannot imply the one-shot wake guard.
wake-prerequisite-conflict : ∀ {ℓ : Level} {Pred : Inst.Proc → Set ℓ} →
  let h = 0 in
  Pred (Sys (waiting-at h)) →
  (∀ {s} (tr : Trace ⊥ s) → Pred s → Pred (tailIdx tr)) →
  (∀ {s} (tr : Trace ⊥ s) → Pred s → enabledAt (Exact wake) tr zero) → ⊥
wake-prerequisite-conflict start persist enabled =
  resume-breaks-wake (0)
    (enabled (tail (resume (0)))
      (persist (resume (0)) start))
