{-# OPTIONS --safe #-}

-- Pure argument parsing for the unified categorical replay executable.
module CategoricalReplay.Arguments where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Nat.Show using (readMaybe)
open import Data.String using (String; toList)

data Protocol : Set where
  fetch chainsync blockfetch txsubmission2 notify : Protocol

defaultDepth : Protocol → ℕ
defaultDepth fetch = 150
defaultDepth chainsync = 300
defaultDepth blockfetch = 100
defaultDepth txsubmission2 = 4
defaultDepth notify = 1

record Options : Set where
  constructor options
  field
    protocol : Protocol
    file : String
    depth : ℕ
    sourceMap : Maybe String
open Options public

data Command : Set where
  help invalid : Command
  check : Options → Command

isOption : String → Bool
isOption text with toList text
... | '-' ∷ '-' ∷ _ = true
... | _ = false

-- A bound precedes its optional source map, matching the existing CLIs.
tail : Protocol → String → List String → Command
tail protocol file [] = check (options protocol file (defaultDepth protocol) nothing)
tail protocol file ("--source-map" ∷ map ∷ []) =
  check (options protocol file (defaultDepth protocol) (just map))
tail protocol file (bound ∷ []) with readMaybe 10 bound
... | nothing = invalid
... | just depth = check (options protocol file depth nothing)
tail protocol file (bound ∷ "--source-map" ∷ map ∷ []) with readMaybe 10 bound
... | nothing = invalid
... | just depth = check (options protocol file depth (just map))
tail _ _ _ = invalid

session : Protocol → List String → Command
session _ [] = invalid
session _ ("--help" ∷ []) = help
session _ ("-h" ∷ []) = help
session protocol (file ∷ rest) with isOption file
... | true = invalid
... | false = tail protocol file rest

-- A protocol flag is required before the filename; help needs no protocol.
parse : List String → Command
parse ("--notify" ∷ rest) = session notify rest
parse ("--txsubmission2" ∷ rest) = session txsubmission2 rest
parse ("--blockfetch" ∷ rest) = session blockfetch rest
parse ("--chainsync" ∷ rest) = session chainsync rest
parse ("--fetch" ∷ rest) = session fetch rest
parse ("--help" ∷ []) = help
parse ("-h" ∷ []) = help
parse _ = invalid
