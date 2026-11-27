{-# OPTIONS --safe #-}

-- Reconstruct original witnesses and check unhinted typed logs end to end.
module CategoricalReplay.LeiosFetch.ReconstructionTests where

open import Data.Bool using (true; false)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_,_)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (does; toWitnessFalse)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Cardano_network.Replay.Common using (client; server)
import Cardano_network.Replay.LeiosFetchSession as Fetch
import CategoricalReplay.LeiosFetch.Machine as FetchMachine
import CategoricalReplay.LeiosFetch.Checkable as Checker
import CategoricalReplay.LeiosFetch.Reconstruct as Reconstruct
import CategoricalReplay.LeiosFetch.Decide as Decide
import CategoricalReplay.LeiosFetch.Tests as Examples
import CategoricalReplay.LeiosFetch.VerifierTests as Explicit

open FetchMachine 2
open Checker 2
module R = Reconstruct 2
module D = Decide 2
module Zero = Decide 0
module Source = Fetch.Spec 2

-- Hints, actions, and output expectations are computed from original witnesses.
client-entries : R.entries Examples.clientRun ≡ Explicit.client
client-entries = refl

server-entries : R.entries Examples.serverRun ≡ Explicit.server
server-entries = refl

drain-entries : R.entries Examples.drainRun ≡ Explicit.draining
drain-entries = refl

server-outputs : R.expectations Examples.serverRun ≡ Explicit.serverOutputs
server-outputs = refl

-- Two source executions explain the same prefix but have different final states.
requestPrefix : List Fetch.E
requestPrefix = (Fetch.Recv , Fetch.MsgLeiosBlockRequest 1 10) ∷ []

readyRun : Original._⇒⟨_⟩_ serverInitial requestPrefix (Fetch.sReady (Fetch.blockReq 1 10))
readyRun = Original.vis Source.sRecvBlockReq (Original.tau Source.sServe Original.done)

thrownRun : Original._⇒⟨_⟩_ serverInitial requestPrefix Fetch.sThrown
thrownRun = Original.vis Source.sRecvBlockReq (Original.tau Source.sThrow Original.done)

-- Rechecking executes verifyTrace and reports its actual returned target.
target : Fetch.St → Verify.Trace → Maybe Fetch.St
target s xs with Verify.verifyTrace s xs
... | inj₁ _ = nothing
... | inj₂ (t , _) = just t

ready-target : target serverInitial (R.entries readyRun) ≡ just (Fetch.sReady (Fetch.blockReq 1 10))
ready-target = refl

thrown-target : target serverInitial (R.entries thrownRun) ≡ just Fetch.sThrown
thrown-target = refl

-- Even a silent-only EOF suffix is retained when preserving a witness's target.
emptyDrain : Original._⇒⟨_⟩_ clientInitial [] (Fetch.cDrain [])
emptyDrain = Original.tau Source.cStop Original.done

empty-drain-target : target clientInitial (R.entries emptyDrain) ≡ just (Fetch.cDrain [])
empty-drain-target = refl

empty-drain-rows : events (R.entries emptyDrain) ≡ []
empty-drain-rows = refl

empty-drain-outputs : R.expectations emptyDrain ≡ nothing ∷ []
empty-drain-outputs = refl

-- Reconstructed entries retain original rows, including the mismatching drain reply.
drain-rows : events (R.entries Examples.drainRun) ≡ Examples.drainEvents
drain-rows = R.preserves-events Examples.drainRun

opaque
  unfolding R.outputEq

  -- The complete typed-log path executes both reconstruction search and passing?.
  checked-client : does (D.check client Examples.clientEvents) ≡ true
  checked-client = refl

  checked-server : does (D.check server Examples.serverEvents) ≡ true
  checked-server = refl

  -- The unhinted log succeeds although wire-only hints failed in VerifierTests.
  checked-drain : does (D.check client Examples.drainEvents) ≡ true
  checked-drain = refl

  checked-prefix : does (D.check server requestPrefix) ≡ true
  checked-prefix = refl

  checked-empty : does (Zero.check client []) ≡ true
  checked-empty = refl

  bad-role : does (D.check server Examples.badServerEvents) ≡ false
  bad-role = refl

  zero-depth : does (Zero.check client
    ((Fetch.Send , Fetch.MsgLeiosBlockRequest 1 10) ∷ [])) ≡ false
  zero-depth = refl

  -- A drain cannot explain a mismatch followed by a new request.
  mismatch-then-request : does (D.check client
    ((Fetch.Send , Fetch.MsgLeiosBlockRequest 1 10) ∷
     (Fetch.Recv , Fetch.MsgLeiosBlock 2 1) ∷
     (Fetch.Send , Fetch.MsgLeiosBlockRequest 3 11) ∷ [])) ≡ false
  mismatch-then-request = refl

  -- Neither checking nor draining accepts the wrong response kind.
  wrong-kind : does (D.check client
    ((Fetch.Send , Fetch.MsgLeiosBlockRequest 1 10) ∷
     (Fetch.Recv , Fetch.MsgLeiosBlockTxs 1 1) ∷ [])) ≡ false
  wrong-kind = refl

-- Rejection is a refutation of all hinted reconstructions preserving these rows.
bad-role-impossible : ¬ D.Certified serverInitial Examples.badServerEvents
bad-role-impossible =
  toWitnessFalse {a? = D.check server Examples.badServerEvents} tt
