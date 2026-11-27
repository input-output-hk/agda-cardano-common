{-# OPTIONS --safe #-}

-- Control-only ChainSync checking against the unchanged existing specification.
open import Data.Nat using (ℕ)
open import Data.List using (List)
open import Relation.Nullary using (Dec)
open import Cardano_network.Replay.Common using (Role)

module CategoricalReplay.ChainSync.Checker (k : ℕ) (role : Role) where

import Cardano_network.Replay.ChainSyncSession as CS
import CategoricalReplay.FunctionalReplay as Functional

module Source = CS.Spec k role

-- Source.Step is definitionally successful execution of CS.next k role.
module Adapter = Functional.Check Source.model (CS.next k role) (λ pr → pr) (λ pr → pr) (λ ())
open Adapter public

initial : CS.St
initial = CS.initial

checkSession : (es : List CS.E) → Dec (Verified initial es)
checkSession = check initial
