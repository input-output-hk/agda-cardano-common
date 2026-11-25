{-# OPTIONS --guardedness #-}

-- Shared IO dispatch for single-session categorical mini-protocol checkers.
open import Data.Nat using (ℕ)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.String using (String; _++_; toList)
import CategoricalReplay.Files as Files

module CategoricalReplay.Cli
  (program : String) (defaultDepth : ℕ)
  (report : ℕ → String → Maybe String → Files.Result) where

open import Level using (0ℓ)
open import Data.Bool using (true; false; Bool)
open import Data.List using (List; []; _∷_)
open import Data.Nat.Show using (readMaybe) renaming (show to showℕ)
open import Data.Integer using (+_)
open import Data.Unit.Polymorphic using (⊤)
open import IO using (IO; Main; run; readFiniteFile; putStrLn; _>>_; _>>=_)
open import System.Environment using (getArgs)
open import System.Exit using (ExitCode; ExitSuccess; ExitFailure; exitWith)

usage : String
usage = "usage: " ++ program ++ " FILE [DEPTH] [--source-map MAP]\n" ++
  "       " ++ program ++ " --help\n" ++
  "FILE is a normalized session with a role client/server header.\n" ++
  "DEPTH is a decimal natural (default " ++ showℕ defaultDepth ++ ", including zero).\n" ++
  "MAP is the normalizer's matching .src file.\n" ++
  "Tags/exits: accepted-prefix/0, protocol-rejected/1, invalid-input/2.\n" ++
  "IO/runtime failures without a tag are inconclusive. Acceptance is a finite prefix."

code : Files.Status → ExitCode
code Files.acceptedPrefix = ExitSuccess
code Files.protocolRejected = ExitFailure (+ 1)
code Files.invalidInput = ExitFailure (+ 2)

emit : Files.Result → IO {0ℓ} (⊤ {0ℓ})
emit r = putStrLn (Files.render r) >> exitWith (code (Files.status r))

invalid : IO {0ℓ} (⊤ {0ℓ})
invalid = emit (Files.result Files.invalidInput usage)

checkFile : String → ℕ → Maybe String → IO {0ℓ} (⊤ {0ℓ})
checkFile file depth nothing =
  readFiniteFile file >>= λ text → emit (report depth text nothing)
checkFile file depth (just map) =
  readFiniteFile file >>= λ text →
  readFiniteFile map >>= λ source → emit (report depth text (just source))

fileArgs : String → List String → IO {0ℓ} (⊤ {0ℓ})
fileArgs file [] = checkFile file defaultDepth nothing
fileArgs file ("--source-map" ∷ map ∷ []) = checkFile file defaultDepth (just map)
fileArgs file (bound ∷ []) with readMaybe 10 bound
... | nothing = invalid
... | just depth = checkFile file depth nothing
fileArgs file (bound ∷ "--source-map" ∷ map ∷ []) with readMaybe 10 bound
... | nothing = invalid
... | just depth = checkFile file depth (just map)
fileArgs _ _ = invalid

isOption : String → Bool
isOption file with toList file
... | '-' ∷ '-' ∷ _ = true
... | _ = false

dispatch : List String → IO {0ℓ} (⊤ {0ℓ})
dispatch ("--help" ∷ []) = putStrLn usage
dispatch ("-h" ∷ []) = putStrLn usage
dispatch [] = invalid
dispatch (file ∷ args) with isOption file
... | true = invalid
... | false = fileArgs file args

runCli : Main
runCli = run (getArgs >>= dispatch)
