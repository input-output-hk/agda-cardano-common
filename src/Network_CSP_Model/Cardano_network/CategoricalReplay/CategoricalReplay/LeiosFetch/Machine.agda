{-# OPTIONS --safe #-}

-- LeiosFetch instance: use the existing log-level protocol specification.
-- Its PTree correspondence remains in the existing client/server bridges.
open import Data.Nat using (ℕ)

module CategoricalReplay.LeiosFetch.Machine (k : ℕ) where

import Cardano_network.Replay.LeiosFetchSession as Fetch
import CategoricalReplay.ReplayMachine as Generic

-- The adapter preserves the depth bound, silent rules, and all wire checks.
module Adapter = Generic.Adapt (Fetch.Spec.leiosFetch k)
open Adapter public

-- Local role selects the original initial state; it is not inferred from rows.
clientInitial : Fetch.St
clientInitial = Fetch.client₀

serverInitial : Fetch.St
serverInitial = Fetch.server₀
