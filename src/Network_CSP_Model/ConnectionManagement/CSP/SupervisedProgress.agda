{-# OPTIONS --guardedness #-}

-- Raw outer-runtime divergence freedom and its explicit completion boundary.
open import Data.Bool using (Bool)
open import Data.Nat using (ℕ)
open import ConnectionManagement.Domain using (ErrorId; HandleId)
module ConnectionManagement.CSP.SupervisedProgress
  (isBearerClosed isIOManagerError : ErrorId → Bool)
  (canInitiate : HandleId → ℕ → Bool) where

open import Data.Maybe using (nothing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Process_Trees using (ExtI)
import ConnectionManagement.CSP.Supervised as Supervised
import ConnectionManagement.CSP.DispatcherProgress as Progress
import ConnectionManagement.Rules.PoolRelays as Pool
module B = Supervised isBearerClosed isIOManagerError canInitiate
module O = B.O
open Progress O.Outer O.OuterAction O.outerStep public using (raw-divergence-free)
  renaming (all-disabled-stuck to raw-stuck; stuck-all-disabled to raw-disabled)
module Raw = Progress O.Outer O.OuterAction O.outerStep

open import Semantics.Deadlock {E = B.Channel} {I = ExtI B.Channel}
  using (HasDeadlock)

-- Successful owner return is terminal in the machine. The raw renderer has
-- no successful-termination tick, so CSP observes the state as stuck.
finished-disabled : ∀ i thread a →
  O.outerStep a (O.outer i (Pool.relaysState thread Pool.finished)) ≡ nothing
finished-disabled i thread (O.innerAct _) = refl
finished-disabled i thread (O.relaysAct _) = refl

-- Any actual run to finished relays witnesses a raw CSP deadlock at return.
finished-is-raw-deadlock : ∀ {s as i thread} →
  O.Executes s as (O.outer i (Pool.relaysState thread Pool.finished)) →
  HasDeadlock (B.Process s)
finished-is-raw-deadlock {i = i} {thread} run =
  Raw.reachable-stuck (B.to-raw run) (finished-disabled i thread)
