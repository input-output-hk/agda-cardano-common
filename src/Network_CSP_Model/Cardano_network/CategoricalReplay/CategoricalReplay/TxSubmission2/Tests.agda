{-# OPTIONS --safe #-}

-- Generic verification of enriched control traces, preserving both source roles.
module CategoricalReplay.TxSubmission2.Tests where

open import Data.Bool using (true; false)
open import Data.List using (List; []; _∷_; map)
open import Data.Product using (_,_)
open import Data.Unit using (tt)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (does; toWitnessFalse)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Cardano_network.Replay.TxSubmission2Session as TS
import CategoricalReplay.TxSubmission2.Checker as Checker
import CategoricalReplay.FunctionalReplay as Functional
import CategoricalReplay.BlockFetch.Tests

module Requester = Checker 2 TS.server
module Submitter = Checker 0 TS.client
module Shallow = Checker 1 TS.server
module Zero = Checker 0 TS.server

requesterRows : List TS.E
requesterRows =
  (TS.Recv , TS.init) ∷ (TS.Send , TS.requestNonBlocking) ∷
  (TS.Send , TS.requestTxs) ∷ (TS.Recv , TS.replyIdsEmpty) ∷
  (TS.Recv , TS.replyTxs) ∷ (TS.Send , TS.requestBlocking) ∷
  (TS.Recv , TS.doneK) ∷ []

submitterRows : List TS.E
submitterRows =
  (TS.Send , TS.init) ∷ (TS.Recv , TS.requestBlocking) ∷
  (TS.Send , TS.replyIdsNonEmpty) ∷ (TS.Recv , TS.requestTxs) ∷
  (TS.Send , TS.replyTxs) ∷ (TS.Recv , TS.requestBlocking) ∷
  (TS.Send , TS.doneK) ∷ []

-- Successful original next updates construct source executions, including closure.
requesterRun : Requester.Original._⇒⟨_⟩_ TS.initial requesterRows TS.closed
requesterRun = Requester.Original.vis refl (Requester.Original.vis refl
  (Requester.Original.vis refl (Requester.Original.vis refl
    (Requester.Original.vis refl (Requester.Original.vis refl
      (Requester.Original.vis refl Requester.Original.done))))))

submitterRun : Submitter.Original._⇒⟨_⟩_ TS.initial submitterRows TS.closed
submitterRun = Submitter.Original.vis refl (Submitter.Original.vis refl
  (Submitter.Original.vis refl (Submitter.Original.vis refl
    (Submitter.Original.vis refl (Submitter.Original.vis refl
      (Submitter.Original.vis refl Submitter.Original.done))))))

requesterCertificate : Requester.Verify.ValidTrace TS.initial
  (Requester.entries requesterRows) TS.closed
requesterCertificate = Requester.certificate requesterRun

submitterCertificate : Submitter.Verify.ValidTrace TS.initial
  (Submitter.entries submitterRows) TS.closed
submitterCertificate = Submitter.certificate submitterRun

rows-preserved : Requester.trace-events (Requester.entries requesterRows) ≡ requesterRows
rows-preserved = Requester.entries-events requesterRows

opaque
  unfolding Functional.Check.outputEq

  requester-accepted : does (Requester.checkSession requesterRows) ≡ true
  requester-accepted = refl

  submitter-accepted-at-zero : does (Submitter.checkSession submitterRows) ≡ true
  submitter-accepted-at-zero = refl

  mixed-queue-bound : does (Shallow.checkSession requesterRows) ≡ false
  mixed-queue-bound = refl

  -- Merely reversing a pipelined requester is not a valid sequential submitter.
  submitter-sequential : does (Submitter.checkSession (map TS.reverse requesterRows)) ≡ false
  submitter-sequential = refl

  empty-prefix : does (Zero.checkSession []) ≡ true
  empty-prefix = refl

  zero-blocking-prefix : does (Zero.checkSession
    ((TS.Recv , TS.init) ∷ (TS.Send , TS.requestBlocking) ∷ [])) ≡ true
  zero-blocking-prefix = refl

  zero-no-async : does (Zero.checkSession
    ((TS.Recv , TS.init) ∷ (TS.Send , TS.requestTxs) ∷ [])) ≡ false
  zero-no-async = refl

  missing-init : does (Requester.checkSession ((TS.Send , TS.requestBlocking) ∷ [])) ≡ false
  missing-init = refl

  repeated-init : does (Requester.checkSession
    ((TS.Recv , TS.init) ∷ (TS.Recv , TS.init) ∷ [])) ≡ false
  repeated-init = refl

  fifo : does (Requester.checkSession
    ((TS.Recv , TS.init) ∷ (TS.Send , TS.requestNonBlocking) ∷
     (TS.Send , TS.requestTxs) ∷ (TS.Recv , TS.replyTxs) ∷ [])) ≡ false
  fifo = refl

  blocking-exclusive : does (Requester.checkSession
    ((TS.Recv , TS.init) ∷ (TS.Send , TS.requestBlocking) ∷
     (TS.Send , TS.requestTxs) ∷ [])) ≡ false
  blocking-exclusive = refl

  blocking-requires-drained : does (Requester.checkSession
    ((TS.Recv , TS.init) ∷ (TS.Send , TS.requestTxs) ∷
     (TS.Send , TS.requestBlocking) ∷ [])) ≡ false
  blocking-requires-drained = refl

  empty-blocking : does (Requester.checkSession
    ((TS.Recv , TS.init) ∷ (TS.Send , TS.requestBlocking) ∷
     (TS.Recv , TS.replyIdsEmpty) ∷ [])) ≡ false
  empty-blocking = refl

  async-done : does (Requester.checkSession
    ((TS.Recv , TS.init) ∷ (TS.Send , TS.requestNonBlocking) ∷
     (TS.Recv , TS.doneK) ∷ [])) ≡ false
  async-done = refl

  wrong-done-agency : does (Requester.checkSession
    ((TS.Recv , TS.init) ∷ (TS.Send , TS.requestBlocking) ∷
     (TS.Send , TS.doneK) ∷ [])) ≡ false
  wrong-done-agency = refl

  -- A generic rejection entails impossibility in the original replay relation.
  missing-init-impossible : ¬ Requester.Original.HasTrace TS.initial
    ((TS.Send , TS.requestBlocking) ∷ [])
  missing-init-impossible run =
    toWitnessFalse {a? = Requester.checkSession ((TS.Send , TS.requestBlocking) ∷ [])}
      tt (Requester.from-original run)
