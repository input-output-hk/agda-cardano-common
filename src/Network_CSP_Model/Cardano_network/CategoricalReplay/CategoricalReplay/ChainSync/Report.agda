{-# OPTIONS --safe #-}

-- Control-only ChainSync file reports driven by the categorical verifier.
module CategoricalReplay.ChainSync.Report where

open import Data.List using (List; []; _∷_; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc)
open import Data.Nat.Properties renaming (_≟_ to _≟ℕ_) using ()
open import Data.Nat.Show renaming (show to showℕ) using ()
open import Data.Product using (_,_)
open import Data.String using (String; _++_; lines)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Nullary using (yes; no)
open import Cardano_network.Replay.Common using (Role)
import Cardano_network.Replay.ChainSyncSession as CS
import Cardano_network.Replay.ChainSyncParse as Parse
import CategoricalReplay.ChainSync.Checker as Checker
import CategoricalReplay.Files as Files
open Files public using
  (Status; acceptedPrefix; protocolRejected; invalidInput; Result; result
  ; status; message; tag; render)

module Check (k : ℕ) (role : Role) where
  module C = Checker k role

  -- Deterministic visible transitions locate the first error in one forward pass.
  -- The protocol verdict itself is always produced by the generic verifier.
  locate : ℕ → CS.St → List CS.E → Maybe (List ℕ) → String
  locate i state [] src = "rejected prefix (diagnostic unavailable)"
  locate i state (e ∷ es) src with CS.next k role state e
  ... | just next = locate (suc i) next es src
  ... | nothing = "rejected at index " ++ showℕ (suc i) ++
    " (" ++ Files.position (suc i) src ++ "): " ++ Parse.showEvent e ++
    "\nmodel state after " ++ showℕ i ++ " events: " ++ Parse.showState state

  verdict : List CS.E → Maybe (List ℕ) → Result
  verdict es src with C.checkSession es
  ... | yes _ = result acceptedPrefix ("accepted (" ++ showℕ (length es) ++ " events)")
  ... | no _ = result protocolRejected (locate 0 CS.initial es src)

  mapped : List CS.E → String → Result
  mapped es text with Files.parseMap 1 0 (lines text)
  ... | inj₁ (row , bad) = result invalidInput
    ("invalid source map at line " ++ showℕ row ++ ": " ++ bad)
  ... | inj₂ src with length src ≟ℕ length es
  ...   | yes _ = verdict es (just src)
  ...   | no _ = result invalidInput ("source map has " ++ showℕ (length src) ++
    " entries for " ++ showℕ (length es) ++ " events")

report : ℕ → String → Maybe String → Result
report k text source with Files.parseSession Parse.parseEvent text
... | inj₁ (row , bad) = result invalidInput ("parse error at line " ++ showℕ row ++ ": " ++ bad)
... | inj₂ (role , es) with source
...   | nothing = Check.verdict k role es nothing
...   | just src = Check.mapped k role es src
