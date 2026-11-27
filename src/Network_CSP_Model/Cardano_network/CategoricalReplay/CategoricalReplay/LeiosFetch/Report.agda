{-# OPTIONS --safe #-}

-- Pure file-level reporting; all protocol verdicts use the categorical checker.
module CategoricalReplay.LeiosFetch.Report where

open import Data.List using (List; []; _∷_; length; take; drop)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Bool using (true; false)
open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _≤ᵇ_)
open import Data.Nat.DivMod using (_/_)
open import Data.Nat.Properties using (_<?_) renaming (_≟_ to _≟ℕ_)
open import Data.Nat.Show using (readMaybe) renaming (show to showℕ)
open import Data.Product using (_×_; _,_)
open import Data.String using (String; _++_; lines; words)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (yes; no)
import Cardano_network.Replay.LeiosFetchSession as Fetch
import Cardano_network.Replay.LeiosFetchParse as Parse
import Cardano_network.Replay.LeiosFetchDecide as Original
open import Cardano_network.Replay.Common using (Role)
import CategoricalReplay.LeiosFetch.Decide as Decide

open import CategoricalReplay.Files public using
  (Status; acceptedPrefix; protocolRejected; invalidInput; Result; result
  ; status; message; tag; render; parseMap; rawAt; position)

module Check (k : ℕ) where
  module D = Decide k
  module Old = Original.Cert k

  -- All diagnostics use visible-row coordinates, never expanded-entry indices.
  rejectedMessage : Role → List Fetch.E → Maybe (List ℕ) → ℕ → Fetch.St → Fetch.E → String
  rejectedMessage role all src i previous e =
    "rejected at index " ++ showℕ (suc i) ++ " (" ++ position (suc i) src ++
    "): " ++ Parse.showEvent e ++
    "\nmodel state after " ++ showℕ i ++ " events: " ++ Parse.showSt previous ++
    "\nreason: " ++ Old.rejectionReason (D.start role) previous all

  -- Total fallback retained in case the candidate boundary fails validation.
  rejection : Role → List Fetch.E → Maybe (List ℕ) → ℕ → Fetch.St → List Fetch.E → String
  rejection role all src i previous [] = "rejected prefix (diagnostic unavailable)"
  rejection role all src i previous (e ∷ rest) with D.check role (take (suc i) all)
  ... | yes (next , _) = rejection role all src (suc i) next rest
  ... | no _ = rejectedMessage role all src i previous e

  -- Weak-trace prefix closure makes acceptance monotone in prefix length.
  -- Search between an accepted lo and rejected hi; structural fuel bounds recursion.
  firstRejected : Role → List Fetch.E → ℕ → ℕ → ℕ → ℕ
  firstRejected role es zero lo hi = hi
  firstRejected role es (suc fuel) lo hi with hi ≤ᵇ suc lo
  ... | true = hi
  ... | false with D.check role (take ((lo + hi) / 2) es)
  ...   | yes _ = firstRejected role es fuel ((lo + hi) / 2) hi
  ...   | no _ = firstRejected role es fuel lo ((lo + hi) / 2)

  -- Confirm BOTH sides of the reported boundary with certified decisions.
  -- This keeps indexing mistakes from becoming incorrect diagnostics.
  locate : Role → List Fetch.E → Maybe (List ℕ) → ℕ → String
  locate role es src index with
    D.check role (take (index ∸ 1) es) | D.check role (take index es) | drop (index ∸ 1) es
  ... | yes (previous , _) | no _ | e ∷ _ =
    rejectedMessage role es src (index ∸ 1) previous e
  ... | _ | _ | _ = rejection role es src 0 (D.start role) es

  -- Retain the existing explanation when only stopping and draining can accept.
  acceptedMessage : Role → List Fetch.E → Maybe (List ℕ) → String
  acceptedMessage role es src with Old.checkedFailure (D.start role) 1 es
  ... | nothing = "accepted (" ++ showℕ (length es) ++ " events)"
  ... | just (i , reason , _) = "accepted (" ++ showℕ (length es) ++ " events)" ++
    "\nnote: checked reading fails at index " ++ showℕ i ++ " (" ++ position i src ++
    "): " ++ reason ++ "; accepted only as a draining client"

  verdict : Role → List Fetch.E → Maybe (List ℕ) → Result
  verdict role es src with D.check role es
  ... | yes _ = result acceptedPrefix (acceptedMessage role es src)
  ... | no _ = result protocolRejected (locate role es src (firstRejected role es (length es) 0 (length es)))

  -- Map errors are input errors; they cannot change the protocol specification.
  mapped : Role → List Fetch.E → String → Result
  mapped role es text with parseMap 1 0 (lines text)
  ... | inj₁ (line , bad) = result invalidInput
    ("invalid source map at line " ++ showℕ line ++ ": " ++ bad)
  ... | inj₂ src with length src ≟ℕ length es
  ...   | yes _ = verdict role es (just src)
  ...   | no _ = result invalidInput ("source map has " ++ showℕ (length src) ++
    " entries for " ++ showℕ (length es) ++ " events")

-- The existing parser remains the sole normalized Fetch grammar.
report : ℕ → String → Maybe String → Result
report k text source with Parse.parseFile text
... | inj₁ (line , bad) = result invalidInput ("parse error at line " ++ showℕ line ++ ": " ++ bad)
... | inj₂ (role , es) with source
...   | nothing = Check.verdict k role es nothing
...   | just src = Check.mapped k role es src
