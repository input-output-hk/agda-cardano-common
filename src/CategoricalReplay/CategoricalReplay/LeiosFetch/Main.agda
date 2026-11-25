{-# OPTIONS --guardedness #-}

-- IO boundary for the isolated categorical Fetch checker; no new postulates.
module CategoricalReplay.LeiosFetch.Main where

open import Level using (0ℓ)
open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Nat.Show using (readMaybe)
open import Data.Integer using (+_)
open import Data.String using (String; _++_; toList)
open import Data.Unit.Polymorphic using (⊤)
open import IO using (IO; Main; run; readFiniteFile; putStrLn; _>>=_; _>>_)
open import System.Environment using (getArgs)
open import System.Exit using (exitWith; ExitCode; ExitSuccess; ExitFailure)
open import Cardano_network.Replay.LeiosFetchWire using (fetchDepth)
import CategoricalReplay.LeiosFetch.Report as Report

usage : String
usage = "usage: FetchReplay FILE [DEPTH] [--source-map MAP]\n" ++
  "       FetchReplay --help\n" ++
  "FILE is a normalized LeiosFetch session with a role client/server header.\n" ++
  "DEPTH is a decimal natural (default 150, including zero).\n" ++
  "MAP is the normalizer's matching .src file (one raw coordinate per event).\n" ++
  "First line: accepted-prefix (exit 0), protocol-rejected (1), invalid-input (2).\n" ++
  "IO/runtime failures can exit without a verdict tag and are inconclusive.\n" ++
  "Acceptance is a finite prefix, not proof of successful completion.\n" ++
  "For raw JSON captures, use tools/check_log.py --binary /path/to/FetchReplay test.log."

exitCode : Report.Status → ExitCode
exitCode Report.acceptedPrefix = ExitSuccess
exitCode Report.protocolRejected = ExitFailure (+ 1)
exitCode Report.invalidInput = ExitFailure (+ 2)

emit : Report.Result → IO {0ℓ} (⊤ {0ℓ})
emit r = putStrLn (Report.render r) >> exitWith (exitCode (Report.status r))

invalid : IO {0ℓ} (⊤ {0ℓ})
invalid = emit (Report.result Report.invalidInput usage)

-- Reject unknown options before trying to open them as filenames.
option : String → Bool
option s with toList s
... | '-' ∷ '-' ∷ _ = true
... | _ = false

checkFile : String → ℕ → Maybe String → IO {0ℓ} (⊤ {0ℓ})
checkFile file depth nothing =
  readFiniteFile file >>= λ text → emit (Report.report depth text nothing)
checkFile file depth (just source) =
  readFiniteFile file >>= λ text →
  readFiniteFile source >>= λ src → emit (Report.report depth text (just src))

-- Optional bound precedes the optional map; duplicate/unknown options are errors.
fileArgs : String → List String → IO {0ℓ} (⊤ {0ℓ})
fileArgs file [] = checkFile file fetchDepth nothing
fileArgs file ("--source-map" ∷ source ∷ []) = checkFile file fetchDepth (just source)
fileArgs file (bound ∷ []) with readMaybe 10 bound
... | nothing = invalid
... | just depth = checkFile file depth nothing
fileArgs file (bound ∷ "--source-map" ∷ source ∷ []) with readMaybe 10 bound
... | nothing = invalid
... | just depth = checkFile file depth (just source)
fileArgs _ _ = invalid

dispatch : List String → IO {0ℓ} (⊤ {0ℓ})
dispatch ("--help" ∷ []) = putStrLn usage
dispatch ("-h" ∷ []) = putStrLn usage
dispatch [] = invalid
dispatch (file ∷ args) with option file
... | true = invalid
... | false = fileArgs file args

main : Main
main = run (getArgs >>= dispatch)
