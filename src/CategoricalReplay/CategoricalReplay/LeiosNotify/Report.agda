{-# OPTIONS --safe #-}

-- Bounded prototype LeiosNotify file reports driven by the categorical verifier.
module CategoricalReplay.LeiosNotify.Report where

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
import Cardano_network.Replay.LeiosNotifyPipeline as LN
import Cardano_network.Replay.LeiosNotifyParse as Parse
import CategoricalReplay.LeiosNotify.Checker as Checker
import CategoricalReplay.Files as Files
open Files public using
  (Status; acceptedPrefix; protocolRejected; invalidInput; Result; result
  ; status; message; tag; render)

-- Preserve the bounded prototype's outstanding-credit state in diagnostics.
showState : LN.St → String
showState (LN.openN n) = "notify open, outstanding " ++ showℕ n
showState (LN.quitting n) = "notify quitting, outstanding " ++ showℕ n
showState LN.closed = "notify closed"

module Check (k : ℕ) (role : Role) where
  module C = Checker k role

  -- Deterministic visible transitions locate the first error in one forward pass.
  -- The protocol verdict itself is always produced by the generic verifier.
  locate : ℕ → LN.St → List LN.E → Maybe (List ℕ) → String
  locate i state [] src = "rejected prefix (diagnostic unavailable)"
  locate i state (e ∷ es) src with LN.nextKind k role state (LN.forget e)
  ... | just next = locate (suc i) next es src
  ... | nothing = "rejected at index " ++ showℕ (suc i) ++
    " (" ++ Files.position (suc i) src ++ "): " ++ Parse.showEvent e ++
    "\nmodel state after " ++ showℕ i ++ " events: " ++ showState state

  verdict : List LN.E → Maybe (List ℕ) → Result
  verdict es src with C.checkSession es
  ... | yes _ = result acceptedPrefix ("accepted (" ++ showℕ (length es) ++ " events; bounded Notify depth " ++ showℕ k ++ ")")
  ... | no _ = result protocolRejected (locate 0 LN.idle es src)

  mapped : List LN.E → String → Result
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
