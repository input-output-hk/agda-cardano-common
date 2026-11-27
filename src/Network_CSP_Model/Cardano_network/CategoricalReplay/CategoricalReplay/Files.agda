{-# OPTIONS --safe #-}

-- Shared normalized-file framing, source coordinates, and verdict envelopes.
module CategoricalReplay.Files where

open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc)
open import Data.Nat.Properties using (_<?_)
open import Data.Nat.Show using (readMaybe) renaming (show to showℕ)
open import Data.Product using (_×_; _,_)
open import Data.String using (String; _++_; lines; words)
open import Data.Sum using (_⊎_; inj₁; inj₂; map₂)
open import Relation.Nullary using (yes; no)
open import Cardano_network.Replay.Common using (Role; client; server)

-- Status is independent of human-readable diagnostics.
data Status : Set where
  acceptedPrefix protocolRejected invalidInput : Status

record Result : Set where
  constructor result
  field
    status  : Status
    message : String
open Result public

tag : Status → String
tag acceptedPrefix = "accepted-prefix"
tag protocolRejected = "protocol-rejected"
tag invalidInput = "invalid-input"

render : Result → String
render r = tag (status r) ++ "\n" ++ message r

-- A source map has one positive, strictly increasing raw coordinate per event.
-- Remaining tokens (the normalizer's timestamp) are provenance metadata.
parseMap : ℕ → ℕ → List String → (ℕ × String) ⊎ List ℕ
parseMap _ _ [] = inj₂ []
parseMap row previous (text ∷ rest) with words text
... | [] = inj₁ (row , text)
... | first ∷ _ with readMaybe 10 first
...   | nothing = inj₁ (row , text)
...   | just raw with previous <? raw
...     | no _ = inj₁ (row , text)
...     | yes _ with parseMap (suc row) raw rest
...       | inj₁ err = inj₁ err
...       | inj₂ rs = inj₂ (raw ∷ rs)

-- Event indices are one-based; source maps do not include the role header.
rawAt : ℕ → List ℕ → Maybe ℕ
rawAt _ [] = nothing
rawAt 0 _ = nothing
rawAt 1 (r ∷ _) = just r
rawAt (suc (suc n)) (_ ∷ rs) = rawAt (suc n) rs

position : ℕ → Maybe (List ℕ) → String
position index nothing = "normalized line " ++ showℕ (suc index)
position index (just rs) with rawAt index rs
... | nothing = "normalized line " ++ showℕ (suc index)
... | just raw = "normalized line " ++ showℕ (suc index) ++ ", raw line " ++ showℕ raw

-- Role framing is common to normalized mini-protocol session files.
parseRole : String → Maybe Role
parseRole text with words text
... | "role" ∷ "client" ∷ [] = just client
... | "role" ∷ "server" ∷ [] = just server
... | _ = nothing

-- Protocol parsers retain authority over every event's grammar.
parseEvents : ∀ {E : Set} → (String → Maybe E) → ℕ → List String →
  (ℕ × String) ⊎ List E
parseEvents parse _ [] = inj₂ []
parseEvents parse row (text ∷ rest) with parse text
... | nothing = inj₁ (row , text)
... | just e = map₂ (e ∷_) (parseEvents parse (suc row) rest)

parseSession : ∀ {E : Set} → (String → Maybe E) → String →
  (ℕ × String) ⊎ (Role × List E)
parseSession parse text with lines text
... | [] = inj₁ (1 , "")
... | header ∷ rest with parseRole header
...   | nothing = inj₁ (1 , header)
...   | just role = map₂ (role ,_) (parseEvents parse 2 rest)
