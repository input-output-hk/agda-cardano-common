{-# OPTIONS --safe #-}

-- Bounded prototype LeiosNotify checking against the unchanged existing specification.
open import Data.Nat using (ℕ)
open import Data.List using (List)
open import Relation.Nullary using (Dec)
open import Cardano_network.Replay.Common using (Role)

module CategoricalReplay.LeiosNotify.Checker (k : ℕ) (role : Role) where

import Cardano_network.Replay.LeiosNotifyPipeline as LN
import CategoricalReplay.FunctionalReplay as Functional

module Source = LN.Spec k role

-- Source.Step is definitionally successful nextKind after forgetting payloads.
module Adapter = Functional.Check Source.leiosNotify (λ s e → LN.nextKind k role s (LN.forget e)) (λ pr → pr) (λ pr → pr) (λ ())
open Adapter public

initial : LN.St
initial = LN.idle

checkSession : (es : List LN.E) → Dec (Verified initial es)
checkSession = check initial
