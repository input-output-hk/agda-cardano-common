{-# OPTIONS --safe #-}

-- Reconstruct proof-free hint entries from original weak Fetch executions.
open import Data.Nat using (ℕ)

module CategoricalReplay.LeiosFetch.Reconstruct (k : ℕ) where

open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Binary.Pointwise using ([]; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_; proj₂; Σ-syntax)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst)
open import CategoricalCrypto.Channel.Core using (_⊗₀_)
import CategoricalCrypto.Machine.Trace as Generic
import Cardano_network.Replay.LeiosFetchSession as Fetch
import CategoricalReplay.LeiosFetch.Machine as FetchMachine
import CategoricalReplay.LeiosFetch.Checkable as Checker

open FetchMachine k
open Checker k
module V = Verify

-- Exact equality uses the actual logged event, including all retained fields.
opaque
  unfolding _⊗₀_

  outputEq : DecidableEquality (Generic.Output machine)
  outputEq (inj₁ e) (inj₁ f) with Fetch._≟E_ e f
  ... | yes refl = yes refl
  ... | no neq = no λ { refl → neq refl }

exact : Generic.Observation machine
exact = Generic.exactOutputs machine outputEq

-- Constructors of the original execution supply every silent scheduling choice.
-- The resulting entries contain only hint tags and actions, never derivations.
entries : ∀ {s es t} → Original._⇒⟨_⟩_ s es t → V.Trace
entries Original.done = []
entries (Original.tau pr rest) =
  V.⟨_,_⟩ (silentHint pr) internal ∷ entries rest
entries (Original.vis {e = e} _ rest) =
  V.⟨_,_⟩ wire (event e) ∷ entries rest

-- Expectations align with expanded entries, including unobserved silent moves.
expectations : ∀ {s es t} → Original._⇒⟨_⟩_ s es t →
  List (Maybe (Generic.Output machine))
expectations Original.done = []
expectations (Original.tau _ rest) = nothing ∷ expectations rest
expectations (Original.vis {e = e} _ rest) = just (output e) ∷ expectations rest

-- Reconstructed visible rows are the exact input log in the exact input order.
preserves-events : ∀ {s es t} (run : Original._⇒⟨_⟩_ s es t) →
  events (entries run) ≡ es
preserves-events Original.done = refl
preserves-events (Original.tau _ rest) = preserves-events rest
preserves-events (Original.vis {e = e} _ rest) = cong (e ∷_) (preserves-events rest)

-- Every reconstructed step contains its original derivation and its true hint.
certificate : ∀ {s es t} (run : Original._⇒⟨_⟩_ s es t) →
  V.ValidTrace s (entries run) t
certificate Original.done = V.[]
certificate (Original.tau pr rest) =
  V.ok∷ (Generic.step _ _ (silent-step pr) , refl) (certificate rest)
certificate (Original.vis pr rest) =
  V.ok∷ (Generic.step _ _ (event-step pr) , refl) (certificate rest)

-- The generated output expectations match the constructed execution exactly.
outputs-match : ∀ {s es t} (run : Original._⇒⟨_⟩_ s es t) →
  V.Passes exact (expectations run) (certificate run)
outputs-match Original.done = []
outputs-match (Original.tau _ rest) = refl ∷ outputs-match rest
outputs-match (Original.vis _ rest) = refl ∷ outputs-match rest

-- Fixed hints determine the final state as well as each immediate successor.
-- This proves that rechecking cannot silently select a different final state.
final-unique : ∀ {s xs t u} → V.ValidTrace s xs t → V.ValidTrace s xs u → t ≡ u
final-unique V.[] V.[] = refl
final-unique (V.ok∷ x rest) (V.ok∷ y rest′) with
  cong proj₂ (Generic.Complete.unique complete x y)
... | refl = final-unique rest rest′

-- Bundle data for an independent generic-verifier call with its semantic facts.
record Reconstruction (s : Fetch.St) (es : List Fetch.E) (t : Fetch.St) : Set where
  field
    trace        : V.Trace
    expected     : List (Maybe (Generic.Output machine))
    rows         : events trace ≡ es
    valid        : V.ValidTrace s trace t
    matching     : V.Passes exact expected valid

reconstruct : ∀ {s es t} → Original._⇒⟨_⟩_ s es t → Reconstruction s es t
reconstruct run = record
  { trace = entries run
  ; expected = expectations run
  ; rows = preserves-events run
  ; valid = certificate run
  ; matching = outputs-match run
  }

-- No generic error can refute a justified reconstruction.
cannot-reject : ∀ {s es t} (run : Original._⇒⟨_⟩_ s es t) →
  ¬ V.TraceErr s (entries run)
cannot-reject {t = t} run err = V.complete complete err (t , certificate run)

-- The generic verifier itself is executed here, not replaced by the certificate.
-- Success is transported back to the original target using fixed-hint uniqueness.
recheck : ∀ {s es t} (run : Original._⇒⟨_⟩_ s es t) →
  Σ[ vt ∈ V.ValidTrace s (entries run) t ]
    (V.verifyTrace s (entries run) ≡ inj₂ (t , vt))
recheck {s} {t = t} run with V.verifyTrace s (entries run)
... | inj₁ err = ⊥-elim (cannot-reject run err)
... | inj₂ (u , vt) with final-unique vt (certificate run)
...   | refl = vt , refl
