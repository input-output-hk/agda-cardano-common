{-# OPTIONS --safe #-}

-- Certified deterministic adapters for the original BlockFetch control models.
module CategoricalReplay.BlockFetch.Checker where

open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Nat.Properties using (_<?_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (Dec; yes; no)
import Cardano_network.Replay.BlockFetchClientSession as BC
import Cardano_network.Replay.BlockFetchServerSession as BS
import CategoricalReplay.FunctionalReplay as Functional

-- Both source enumerators return at most one successor for a supplied event.
first : ∀ {A : Set} → List A → Maybe A
first [] = nothing
first (x ∷ _) = just x

first-sound : ∀ {A : Set} {xs : List A} {x} → first xs ≡ just x → x ∈ xs
first-sound {xs = []} ()
first-sound {xs = _ ∷ _} refl = here refl

first-single : ∀ {A : Set} {xs : List A} {x} → xs ≡ x ∷ [] → first xs ≡ just x
first-single refl = refl

module Client (k : ℕ) where
  module Source = BC.Spec k

  -- A genuine source step identifies the complete successor list.
  singleton : ∀ {s e t} → BC.Step k s e t → BC.after k s e ≡ t ∷ []
  singleton (BC.issue {n} lt) with n <? k
  ... | yes _ = refl
  ... | no bad = ⊥-elim (bad lt)
  singleton BC.start = refl
  singleton BC.none = refl
  singleton BC.body = refl
  singleton BC.end = refl
  singleton BC.close = refl

  next : BC.St → BC.E → Maybe BC.St
  next s e = first (BC.after k s e)

  next-sound : ∀ {s e t} → next s e ≡ just t → BC.Step k s e t
  next-sound eq = BC.after-sound (first-sound eq)

  next-complete : ∀ {s e t} → BC.Step k s e t → next s e ≡ just t
  next-complete step = first-single (singleton step)

  module Adapter = Functional.Check Source.model next next-sound next-complete (λ ())
  open Adapter public

  checkSession : (es : List BC.E) → Dec (Verified BC.initial es)
  checkSession = check BC.initial

module Server where
  singleton : ∀ {s e t} → BS.Step s e t → BS.after s e ≡ t ∷ []
  singleton BS.receive = refl
  singleton BS.start = refl
  singleton BS.none = refl
  singleton BS.body = refl
  singleton BS.end = refl
  singleton BS.close = refl

  next : BS.St → BS.E → Maybe BS.St
  next s e = first (BS.after s e)

  next-sound : ∀ {s e t} → next s e ≡ just t → BS.Step s e t
  next-sound eq = BS.after-sound (first-sound eq)

  next-complete : ∀ {s e t} → BS.Step s e t → next s e ≡ just t
  next-complete step = first-single (singleton step)

  module Adapter = Functional.Check BS.model next next-sound next-complete (λ ())
  open Adapter public

  checkSession : (es : List BC.E) → Dec (Verified BS.idle es)
  checkSession = check BS.idle
