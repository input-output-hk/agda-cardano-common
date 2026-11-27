{-# OPTIONS --safe #-}

-- Direct generic trace checking for deterministic replay without silent steps.
module CategoricalReplay.FunctionalReplay where

open import Level using (0ℓ)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; map)
open import Data.List.Relation.Binary.Pointwise using ([]; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Product using (_,_; Σ-syntax)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst; sym; trans)
open import CategoricalCrypto.Channel.Core using (_⊗₀_)
import CategoricalCrypto.Machine.Trace as Generic
open import Semantics.Replay using (Replay)
import CategoricalReplay.ReplayMachine as Machines

-- The function is a certified implementation of the original visible relation.
module Check {S E : Set} (R : Replay 0ℓ S E)
  (next : S → E → Maybe S)
  (next-sound : ∀ {s e t} → next s e ≡ just t → Replay._-[_]→_ R s e t)
  (next-complete : ∀ {s e t} → Replay._-[_]→_ R s e t → next s e ≡ just t)
  (no-silent : ∀ {s t} → Replay._-τ→_ R s t → ⊥) where

  open Machines.Adapt R public

  -- No nondeterministic choice remains, so entries use a unit hint.
  hintOf : ∀ {s i} → Generic.Step machine s i → ⊤
  hintOf _ = tt

  WithHint : S → Generic.Input machine → Set
  WithHint s i = Σ[ x ∈ Generic.Step machine s i ] hintOf x ≡ tt

  -- Only label-alignment proofs and equality inspect the opaque channel sum.
  opaque
    unfolding _⊗₀_

    refute : ∀ {s e} → next s e ≡ nothing → WithHint s (input (event e)) → ⊥
    refute absent (Generic.step _ _ (event-step pr) , _) with trans (sym absent) (next-complete pr)
    ... | ()

    unique : ∀ {h i s}
      (x y : Σ[ z ∈ Generic.Step machine s i ] hintOf z ≡ h) →
      (Generic.Step.out (Data.Product.proj₁ x) , Generic.Step.next (Data.Product.proj₁ x)) ≡
      (Generic.Step.out (Data.Product.proj₁ y) , Generic.Step.next (Data.Product.proj₁ y))
    unique (Generic.step _ _ (silent-step pr) , _) _ = ⊥-elim (no-silent pr)
    unique (Generic.step _ _ (event-step p) , _) (Generic.step _ _ (event-step q) , _)
      with just-injective (trans (sym (next-complete p)) (next-complete q))
    ... | refl = refl

    outputEq : DecidableEquality (Generic.Output machine)
    outputEq (inj₁ e) (inj₁ f) with Replay._≟E_ R e f
    ... | yes refl = yes refl
    ... | no neq = no λ { refl → neq refl }

  checkStep : ∀ (h : ⊤) e s →
    next s e ≡ nothing ⊎ (Σ[ x ∈ Generic.Step machine s (input (event e)) ] hintOf x ≡ h)
  checkStep tt e s with next s e in eq
  ... | nothing = inj₁ refl
  ... | just t = inj₂ (Generic.step _ t (event-step (next-sound eq)) , refl)

  checkable : Generic.Checkable machine
  checkable = record
    { Hint = ⊤ ; hintOf = hintOf ; Msg = E ; embed = λ e → input (event e)
    ; Err = λ _ e s → next s e ≡ nothing ; checkStep = checkStep }

  complete : Generic.Complete machine checkable
  complete = record { refute = refute ; unique = unique }

  module Verify = Generic.Verifier machine checkable

  exact : Generic.Observation machine
  exact = Generic.exactOutputs machine outputEq

  entries : List E → Verify.Trace
  entries = map (Verify.⟨_,_⟩ tt)

  expectations : List E → List (Maybe (Generic.Output machine))
  expectations = map (λ e → just (output e))

  trace-events : Verify.Trace → List E
  trace-events = map Verify.Entry.input

  entries-events : ∀ es → trace-events (entries es) ≡ es
  entries-events [] = refl
  entries-events (e ∷ es) = cong (e ∷_) (entries-events es)

  opaque
    unfolding _⊗₀_

    -- A successful generic trace is an original execution of these same rows.
    verified-sound : ∀ {s xs t} → Verify.ValidTrace s xs t →
      Original._⇒⟨_⟩_ s (trace-events xs) t
    verified-sound Verify.[] = Original.done
    verified-sound (Verify.ok∷ (Generic.step _ _ (event-step pr) , _) rest) =
      Original.vis pr (verified-sound rest)

  certificate : ∀ {s es t} → Original._⇒⟨_⟩_ s es t →
    Verify.ValidTrace s (entries es) t
  certificate Original.done = Verify.[]
  certificate (Original.tau pr _) = ⊥-elim (no-silent pr)
  certificate (Original.vis pr rest) =
    Verify.ok∷ (Generic.step _ _ (event-step pr) , refl) (certificate rest)

  outputs-match : ∀ {s es t} (run : Original._⇒⟨_⟩_ s es t) →
    Verify.Passes exact (expectations es) (certificate run)
  outputs-match Original.done = []
  outputs-match (Original.tau pr _) = ⊥-elim (no-silent pr)
  outputs-match (Original.vis _ rest) = refl ∷ outputs-match rest

  Verified : S → List E → Set
  Verified s es = Verify.Passing complete exact s (entries es) (expectations es)

  to-original : ∀ {s es} → Verified s es → Original.HasTrace s es
  to-original {s} {es} (t , vt , _) =
    t , subst (λ rows → Original._⇒⟨_⟩_ s rows t) (entries-events es) (verified-sound vt)

  from-original : ∀ {s es} → Original.HasTrace s es → Verified s es
  from-original (_ , run) = _ , certificate run , outputs-match run

  correspondence : ∀ {s es} → Original.HasTrace s es ⇔ Verified s es
  correspondence = mk⇔ from-original to-original

  -- There is no preliminary protocol search: this is the generic verifier itself.
  check : ∀ s es → Dec (Verified s es)
  check s es = Verify.passing? complete exact s (entries es) (expectations es)
