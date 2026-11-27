{-# OPTIONS --safe #-}

-- Enriched-control TxSubmission2 checking against the unchanged existing specification.
open import Data.Nat using (ℕ)
open import Data.List using (List)
open import Relation.Nullary using (Dec)
open import Cardano_network.Replay.Common using (Role)

module CategoricalReplay.TxSubmission2.Checker (k : ℕ) (role : Role) where

import Cardano_network.Replay.TxSubmission2Session as TS
import CategoricalReplay.FunctionalReplay as Functional

module Source = TS.Spec k role

-- Source.Step is definitionally successful execution of TS.next k role.
module Adapter = Functional.Check Source.model (TS.next k role) (λ pr → pr) (λ pr → pr) (λ ())
open Adapter public

initial : TS.St
initial = TS.initial

checkSession : (es : List TS.E) → Dec (Verified initial es)
checkSession = check initial
