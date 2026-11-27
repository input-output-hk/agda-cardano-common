{-# OPTIONS --guardedness #-}

-- Unified IO boundary; protocol models and proof-carrying checkers are unchanged.
module CategoricalReplay.Main where

open import Level using (0ℓ)
open import Data.List using (List)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Integer using (+_)
open import Data.String using (String; _++_)
open import Data.Unit.Polymorphic using (⊤)
open import IO using (IO; Main; run; readFiniteFile; putStrLn; _>>=_; _>>_)
open import System.Environment using (getArgs)
open import System.Exit using (ExitCode; ExitSuccess; ExitFailure; exitWith)
import CategoricalReplay.Arguments as Args
import CategoricalReplay.Files as Files
import CategoricalReplay.LeiosFetch.Report as Fetch
import CategoricalReplay.ChainSync.Report as ChainSync
import CategoricalReplay.BlockFetch.Report as BlockFetch
import CategoricalReplay.TxSubmission2.Report as TxSubmission2
import CategoricalReplay.LeiosNotify.Report as Notify

usage : String
usage = "usage: CategoricalReplay --fetch FILE [DEPTH] [--source-map MAP]\n" ++
  "       CategoricalReplay --chainsync FILE [DEPTH] [--source-map MAP]\n" ++
  "       CategoricalReplay --blockfetch FILE [DEPTH] [--source-map MAP]\n" ++
  "       CategoricalReplay --txsubmission2 FILE [DEPTH] [--source-map MAP]\n" ++
  "       CategoricalReplay --notify FILE [DEPTH] [--source-map MAP]\n" ++
  "       CategoricalReplay --help\n" ++
  "A protocol flag is required before FILE.\n" ++
  "Fetch default 150; ChainSync default 300; BlockFetch default 100; TxSubmission2 default 4; Notify default 1. Bounds are decimal naturals, including zero.\n" ++
  "FILE begins with role client/server. MAP is the matching normalizer .src file.\n" ++
  "ChainSync and BlockFetch check control sequencing, not chain or block payloads.\n" ++
  "TxSubmission2 bounds the requester/server; submitter/client stays sequential.\n" ++
  "TxSubmission2 requires Blocking/NonBlocking and Empty/NonEmpty control evidence.\n" ++
  "Notify checks the bounded prototype, not implementation-lookahead Notify.\n" ++
  "Tags/exits: accepted-prefix/0, protocol-rejected/1, invalid-input/2.\n" ++
  "IO/runtime failures without a verdict tag are inconclusive.\n" ++
  "Acceptance is an allowed finite prefix, not proof of successful completion."

code : Files.Status → ExitCode
code Files.acceptedPrefix = ExitSuccess
code Files.protocolRejected = ExitFailure (+ 1)
code Files.invalidInput = ExitFailure (+ 2)

emit : Files.Result → IO {0ℓ} (⊤ {0ℓ})
emit r = putStrLn (Files.render r) >> exitWith (code (Files.status r))

report : Args.Protocol → ℕ → String → Maybe String → Files.Result
report Args.fetch = Fetch.report
report Args.chainsync = ChainSync.report
report Args.blockfetch = BlockFetch.report
report Args.txsubmission2 = TxSubmission2.report
report Args.notify = Notify.report

checkFile : Args.Options → IO {0ℓ} (⊤ {0ℓ})
checkFile opt with Args.sourceMap opt
... | nothing = readFiniteFile (Args.file opt) >>= λ text →
  emit (report (Args.protocol opt) (Args.depth opt) text nothing)
... | just map = readFiniteFile (Args.file opt) >>= λ text →
  readFiniteFile map >>= λ source →
  emit (report (Args.protocol opt) (Args.depth opt) text (just source))

dispatch : List String → IO {0ℓ} (⊤ {0ℓ})
dispatch args with Args.parse args
... | Args.help = putStrLn usage
... | Args.invalid = emit (Files.result Files.invalidInput usage)
... | Args.check opt = checkFile opt

main : Main
main = run (getArgs >>= dispatch)
