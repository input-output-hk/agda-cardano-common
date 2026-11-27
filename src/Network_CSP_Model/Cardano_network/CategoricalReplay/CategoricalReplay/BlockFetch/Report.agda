{-# OPTIONS --safe #-}

-- Role-selected BlockFetch control reports; verdicts come from the generic verifier.
module CategoricalReplay.BlockFetch.Report where

open import Data.List using (List; []; _∷_; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc)
open import Data.Nat.Properties renaming (_≟_ to _≟ℕ_) using ()
open import Data.Nat.Show renaming (show to showℕ) using ()
open import Data.Product using (_,_)
open import Data.String using (String; _++_; lines)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Nullary using (Dec; yes; no)
open import Cardano_network.Replay.Common using (client; server)
import Cardano_network.Replay.BlockFetchClientSession as BC
import Cardano_network.Replay.BlockFetchServerSession as BS
import Cardano_network.Replay.BlockFetchReport as Parse
import Cardano_network.Replay.BlockFetchServerReport as ServerParse
import CategoricalReplay.BlockFetch.Checker as Checker
import CategoricalReplay.Files as Files
open Files public using
  (Status; acceptedPrefix; protocolRejected; invalidInput; Result; result
  ; status; message; tag; render)

-- The two source models have different state carriers but share one wire language.
module Check {S : Set} {P : List BC.E → Set}
  (initial : S) (next : S → BC.E → Maybe S) (showState : S → String)
  (checkSession : (es : List BC.E) → Dec (P es)) where

  locate : ℕ → S → List BC.E → Maybe (List ℕ) → String
  locate i state [] src = "rejected prefix (diagnostic unavailable)"
  locate i state (e ∷ es) src with next state e
  ... | just nextState = locate (suc i) nextState es src
  ... | nothing = "rejected at index " ++ showℕ (suc i) ++
    " (" ++ Files.position (suc i) src ++ "): " ++ Parse.showEvent e ++
    "\nmodel state after " ++ showℕ i ++ " events: " ++ showState state

  verdict : List BC.E → Maybe (List ℕ) → Result
  verdict es src with checkSession es
  ... | yes _ = result acceptedPrefix ("accepted (" ++ showℕ (length es) ++ " events; BlockFetch control only)")
  ... | no _ = result protocolRejected (locate 0 initial es src)

  mapped : List BC.E → String → Result
  mapped es text with Files.parseMap 1 0 (lines text)
  ... | inj₁ (row , bad) = result invalidInput
    ("invalid source map at line " ++ showℕ row ++ ": " ++ bad)
  ... | inj₂ src with length src ≟ℕ length es
  ...   | yes _ = verdict es (just src)
  ...   | no _ = result invalidInput ("source map has " ++ showℕ (length src) ++
    " entries for " ++ showℕ (length es) ++ " events")

  report : List BC.E → Maybe String → Result
  report es nothing = verdict es nothing
  report es (just src) = mapped es src

module Client (k : ℕ) where
  module C = Checker.Client k
  open Check BC.initial C.next Parse.showState C.checkSession public

module Server where
  module C = Checker.Server
  open Check BS.idle C.next ServerParse.showState C.checkSession public

report : ℕ → String → Maybe String → Result
report k text source with Files.parseSession Parse.parseEvent text
... | inj₁ (row , bad) = result invalidInput ("parse error at line " ++ showℕ row ++ ": " ++ bad)
... | inj₂ (client , es) = Client.report k es source
... | inj₂ (server , es) = Server.report es source
