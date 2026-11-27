{-# OPTIONS --safe #-}

-- Typed, unhinted Fetch replay: exhaustive reconstruction, then generic validation.
open import Data.Nat using (ℕ)

module CategoricalReplay.LeiosFetch.Decide (k : ℕ) where

open import Data.Empty using (⊥-elim)
open import Data.List using (List)
open import Data.Product using (_,_; Σ-syntax)
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (subst)
open import Cardano_network.Replay.Common using (Role; client; server)
import Cardano_network.Replay.LeiosFetchSession as Fetch
import Cardano_network.Replay.LeiosFetchDecide as Existing
import CategoricalReplay.LeiosFetch.Machine as FetchMachine
import CategoricalReplay.LeiosFetch.Checkable as Checker
import CategoricalReplay.LeiosFetch.Reconstruct as Reconstruct

open FetchMachine k
open Checker k
open Reconstruct k using
  (Reconstruction; reconstruct; exact; entries; expectations; certificate
  ; outputs-match; preserves-events)
module Search = Existing.Cert k
module V = Verify

-- This predicate covers ALL hinted expansions preserving the supplied rows.
Certified : Fetch.St → List Fetch.E → Set
Certified s es = Σ[ t ∈ Fetch.St ] Reconstruction s es t

-- Generic verification and exact row preservation recover an original execution.
to-original : ∀ {s es} → Certified s es → Original.HasTrace s es
to-original {s} (t , candidate) = t ,
  subst (λ rows → Original._⇒⟨_⟩_ s rows t)
    (Reconstruction.rows candidate)
    (verified-sound (Reconstruction.valid candidate))

-- Every original weak execution has a justified hinted/output reconstruction.
from-original : ∀ {s es} → Original.HasTrace s es → Certified s es
from-original (t , run) = t , reconstruct run

correspondence : ∀ {s es} → Original.HasTrace s es ⇔ Certified s es
correspondence = mk⇔ from-original to-original

-- Endpoint roles keep their original initial state and accessibility certificates.
start : Role → Fetch.St
start client = clientInitial
start server = serverInitial

original? : ∀ role es → Dec (Original.HasTrace (start role) es)
original? client = Search.hasTrace? Search.client-cert
original? server = Search.hasTrace? Search.server-cert

-- A negative search refutes every valid expansion, not just a failed candidate.
-- A positive search only supplies data to the independent generic verifier.
check : ∀ role es → Dec (Certified (start role) es)
check role es with original? role es
... | no absent = no λ certified → absent (to-original certified)
... | yes (t , run) with
  V.passing? complete exact (start role) (entries run) (expectations run)
...   | no impossible = ⊥-elim (impossible (t , certificate run , outputs-match run))
...   | yes (u , vt , passing) = yes (u , record
  { trace = entries run
  ; expected = expectations run
  ; rows = preserves-events run
  ; valid = vt
  ; matching = passing
  })
