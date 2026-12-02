{-# OPTIONS --guardedness #-}

-- Termination-aware observation of the full supervised runtime.
open import Data.Bool using (Bool; true; false)
open import Data.Nat using (ℕ)
open import ConnectionManagement.Domain using (ErrorId; HandleId)
module ConnectionManagement.CSP.SupervisedBehavior
  (isBearerClosed isIOManagerError : ErrorId → Bool)
  (canInitiate : HandleId → ℕ → Bool) where

open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _,_)
open import Function using (case_of_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym)
open import Process_Trees using (ExtI)
import ConnectionManagement.CSP.SupervisedProgress as Raw
import ConnectionManagement.CSP.BehavioralDispatcher as Behavior
import ConnectionManagement.Rules.PoolRelays as Pool
import ConnectionManagement.Properties.PoolRelays as Relays
import ConnectionManagement.Properties.PoolRelaysProgress as Progress
import ConnectionManagement.ServerPeers as Peers
import ConnectionManagement.ServerAdmission as Server
import ConnectionManagement.ServerIGExit as Exit
module R = Raw isBearerClosed isIOManagerError canInitiate
module O = R.O
module K = Peers isBearerClosed isIOManagerError
module S = Server isBearerClosed
module E = Exit isBearerClosed
module RelaysValid = Relays.Certified O.V.advance O.runtimeReturned
module RelaysProgress = Progress.Combined O.V.advance O.runtimeReturned
open import Semantics.Deadlock {E = R.B.Channel} {I = ExtI R.B.Channel} using (DeadlockFree)

-- Whole-runtime completion is outer owner return, after the Server callback.
completed : O.Outer → Bool
completed (O.outer _ (Pool.relaysState _ Pool.finished)) = true
completed _ = false

-- No machine action is dropped by changing the finished residual to tick.
completed-disabled : ∀ s → completed s ≡ true → ∀ a → O.outerStep a s ≡ nothing
completed-disabled (O.outer i (Pool.relaysState r Pool.finished)) refl = R.finished-disabled i r
completed-disabled (O.outer i (Pool.relaysState r Pool.inside)) ()
completed-disabled (O.outer i (Pool.relaysState r Pool.cancelling)) ()

-- One behavioral policy hides monitor reads and retains the other observations.
monitorPolls : O.OuterAction → Bool
monitorPolls (O.innerAct (O.V.pollResults _ _)) = true
monitorPolls _ = false

module View (internal : O.OuterAction → Bool) where
  open Behavior O.Outer O.OuterAction O.outerStep completed completed-disabled internal public

-- Inspect the Server boundary of the shared runtime.
stage : O.V.Runtime → S.Stage
stage i = S.stage (E.base (K.server (O.V.base i)))

-- These scope actions need only the displayed Server stage. In serving, the
-- enabled external interrupt is an observation in the open model.
candidate : S.Stage → Maybe S.ScopeAction
candidate S.serving = just S.interruptServer
candidate S.actionBodyExited = just S.publishActionResult
candidate S.actionResultAvailable = just S.selectActionWinner
candidate S.closingAccept = just S.requestAcceptCancel
candidate S.acceptCancelRequested = just S.deliverAcceptAtWait
candidate S.acceptCancelDelivered = just S.closeListener
candidate S.acceptBodyExited = just S.publishAcceptResult
candidate S.acceptResultAvailable = just S.joinAccept
candidate S.acceptJoined = just S.traceStopped
candidate S.actionJoined = just S.requestIGCancel
candidate S.igJoined = just S.beginCM
candidate S.acceptFailed = just S.closeListener
candidate _ = nothing

-- The four waits that require a separate whole-system argument.
data Waiting : S.Stage → Set where
  accept-close : ∀ {sock err} → Waiting (S.acceptForkClosing sock err)
  peer-scopes : Waiting S.serverStopped
  inbound-governor : Waiting S.igCancelRequested
  connection-manager : Waiting S.closingCM

-- Classify every Server stage by its available local edge or wait boundary.
data Boundary (st : S.Stage) : Set where
  immediate : ∀ a → candidate st ≡ just a → Boundary st
  waiting : Waiting st → Boundary st
  returned : st ≡ S.serverReturned → Boundary st

boundary : ∀ st → Boundary st
boundary S.serving = immediate S.interruptServer refl
boundary S.actionBodyExited = immediate S.publishActionResult refl
boundary S.actionResultAvailable = immediate S.selectActionWinner refl
boundary S.closingAccept = immediate S.requestAcceptCancel refl
boundary S.acceptCancelRequested = immediate S.deliverAcceptAtWait refl
boundary S.acceptCancelDelivered = immediate S.closeListener refl
boundary S.acceptBodyExited = immediate S.publishAcceptResult refl
boundary S.acceptResultAvailable = immediate S.joinAccept refl
boundary S.acceptJoined = immediate S.traceStopped refl
boundary S.actionJoined = immediate S.requestIGCancel refl
boundary S.igJoined = immediate S.beginCM refl
boundary S.acceptFailed = immediate S.closeListener refl
boundary (S.acceptForkClosing _ _) = waiting accept-close
boundary S.serverStopped = waiting peer-scopes
boundary S.igCancelRequested = waiting inbound-governor
boundary S.closingCM = waiting connection-manager
boundary S.serverReturned = returned refl

-- Embed the Server scope observation into the full outer dispatcher.
scope-event : S.ScopeAction → O.OuterAction
scope-event a = O.innerAct (O.V.dispatch (K.serverStep (E.run (S.scope a))))

scope-enabled : ∀ st i thread a → candidate st ≡ just a → stage i ≡ st →
  Σ O.Outer (λ t → O.outerStep (scope-event a) (O.outer i (Pool.relaysState thread Pool.inside)) ≡ just t)
scope-enabled S.serving i thread .S.interruptServer refl at rewrite at = _ , refl
scope-enabled S.actionBodyExited i thread .S.publishActionResult refl at rewrite at = _ , refl
scope-enabled S.actionResultAvailable i thread .S.selectActionWinner refl at rewrite at = _ , refl
scope-enabled S.closingAccept i thread .S.requestAcceptCancel refl at rewrite at = _ , refl
scope-enabled S.acceptCancelRequested i thread .S.deliverAcceptAtWait refl at rewrite at = _ , refl
scope-enabled S.acceptCancelDelivered i thread .S.closeListener refl at rewrite at = _ , refl
scope-enabled S.acceptBodyExited i thread .S.publishAcceptResult refl at rewrite at = _ , refl
scope-enabled S.acceptResultAvailable i thread .S.joinAccept refl at rewrite at = _ , refl
scope-enabled S.acceptJoined i thread .S.traceStopped refl at rewrite at = _ , refl
scope-enabled S.actionJoined i thread .S.requestIGCancel refl at rewrite at = _ , refl
scope-enabled S.igJoined i thread .S.beginCM refl at rewrite at = _ , refl
scope-enabled S.acceptFailed i thread .S.closeListener refl at rewrite at = _ , refl
scope-enabled (S.acceptForkClosing _ _) i thread a ()
scope-enabled S.serverStopped i thread a ()
scope-enabled S.igCancelRequested i thread a ()
scope-enabled S.closingCM i thread a ()
scope-enabled S.serverReturned i thread a ()

-- The source return test is exactly the observed Server stage.
returned-of : ∀ i → stage i ≡ S.serverReturned → O.runtimeReturned i ≡ true
returned-of i at rewrite at = refl

-- This is the remaining whole-system obligation at the four wait boundaries.
UnwindProgress : O.V.Runtime → Bool → Set
UnwindProgress start scheduled = ∀ {as i thread} →
  O.Executes (O.outer start (Pool.initial scheduled)) as (O.outer i (Pool.relaysState thread Pool.inside)) →
  Waiting (stage i) →
  ¬ (∀ a → O.outerStep a (O.outer i (Pool.relaysState thread Pool.inside)) ≡ nothing)

-- Other inside states offer a Server or relays action. Reached cancelling
-- states belong to the post-return relays protocol.
before-completion : ∀ {start scheduled} → UnwindProgress start scheduled →
  ∀ {as t} → O.Executes (O.outer start (Pool.initial scheduled)) as t →
  completed t ≡ false → ¬ (∀ a → O.outerStep a t ≡ nothing)
before-completion {start} {scheduled} remain {t = O.outer i (Pool.relaysState thread Pool.inside)} path open-state disabled
  with boundary (stage i)
... | immediate a here with scope-enabled (stage i) i thread a here refl
...   | _ , taken = case trans (sym (disabled (scope-event a))) taken of λ ()
before-completion {start} {scheduled} remain {t = O.outer i (Pool.relaysState thread Pool.inside)} path open-state disabled
  | returned at with RelaysProgress.after-return-enabled i (Pool.relaysState thread Pool.inside)
    (returned-of i at) (RelaysProgress.reached-shape start scheduled path) (λ ())
...   | a , _ , taken = case trans (sym (disabled a)) taken of λ ()
before-completion remain {t = O.outer i (Pool.relaysState thread Pool.inside)} path open-state disabled | waiting wait =
  remain path wait disabled
before-completion {start} {scheduled} remain {t = O.outer i (Pool.relaysState thread Pool.cancelling)} path open-state disabled
  with RelaysProgress.after-return-enabled i (Pool.relaysState thread Pool.cancelling)
    (RelaysValid.exec-preserves path (RelaysValid.initial-valid start scheduled))
    (RelaysProgress.reached-shape start scheduled path) (λ ())
... | a , _ , taken = case trans (sym (disabled a)) taken of λ ()
before-completion remain {t = O.outer i (Pool.relaysState thread Pool.finished)} path ()

-- The CSP property for every hiding policy reduces to the same machine goal.
module Deadlock (internal : O.OuterAction → Bool) where
  open View internal

  deadlock-free-from-unwind : ∀ {start scheduled} → UnwindProgress start scheduled →
    DeadlockFree (Hidden (O.outer start (Pool.initial scheduled)))
  deadlock-free-from-unwind remain =
    no-deadlock λ run → before-completion remain (R.B.from-raw run)

  unwind-from-deadlock-free : ∀ {start scheduled} →
    DeadlockFree (Hidden (O.outer start (Pool.initial scheduled))) →
    UnwindProgress start scheduled
  unwind-from-deadlock-free free path _ =
    no-deadlock-inv free (R.B.to-raw path) refl
