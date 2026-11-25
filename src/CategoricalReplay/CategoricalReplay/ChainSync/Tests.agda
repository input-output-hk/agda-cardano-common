{-# OPTIONS --safe #-}

-- Executable generic-verifier checks for ChainSync's existing control language.
module CategoricalReplay.ChainSync.Tests where

open import Data.Bool using (true; false)
open import Data.List using (List; []; _∷_)
open import Data.Product using (_,_)
open import Data.Unit using (tt)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (does; toWitnessFalse)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Cardano_network.Replay.ChainSyncSession as CS
import CategoricalReplay.ChainSync.Checker as Checker
import CategoricalReplay.FunctionalReplay as Functional
import CategoricalReplay.LeiosFetch.ReconstructionTests

module Client = Checker 2 CS.client
module Server = Checker 0 CS.server
module Zero = Checker 0 CS.client

clientRows : List CS.E
clientRows =
  (CS.Send , CS.requestNext) ∷ (CS.Recv , CS.awaitReply) ∷
  (CS.Recv , CS.rollForward) ∷ (CS.Send , CS.doneK) ∷ []

serverRows : List CS.E
serverRows =
  (CS.Recv , CS.requestNext) ∷ (CS.Send , CS.awaitReply) ∷
  (CS.Send , CS.rollBackward) ∷ (CS.Recv , CS.doneK) ∷ []

-- The exact existing CS.next rules justify the original execution.
clientRun : Client.Original._⇒⟨_⟩_ CS.initial clientRows CS.closed
clientRun = Client.Original.vis refl
  (Client.Original.vis refl (Client.Original.vis refl
    (Client.Original.vis refl Client.Original.done)))

-- Unit hints suffice, and the categorical certificate retains the final state.
clientCertificate : Client.Verify.ValidTrace CS.initial (Client.entries clientRows) CS.closed
clientCertificate = Client.certificate clientRun

rows-preserved : Client.trace-events (Client.entries clientRows) ≡ clientRows
rows-preserved = Client.entries-events clientRows

opaque
  unfolding Functional.Check.outputEq

  client-accepted : does (Client.checkSession clientRows) ≡ true
  client-accepted = refl

  -- Servers stay sequential even when the supplied client depth is zero.
  server-accepted : does (Server.checkSession serverRows) ≡ true
  server-accepted = refl

  pipelined : does (Client.checkSession
    ((CS.Send , CS.requestNext) ∷ (CS.Send , CS.requestNext) ∷
     (CS.Recv , CS.rollForward) ∷ (CS.Recv , CS.rollBackward) ∷ [])) ≡ true
  pipelined = refl

  duplicate-await : does (Client.checkSession
    ((CS.Send , CS.requestNext) ∷ (CS.Recv , CS.awaitReply) ∷
     (CS.Recv , CS.awaitReply) ∷ [])) ≡ false
  duplicate-await = refl

  depth-exceeded : does (Client.checkSession
    ((CS.Send , CS.requestNext) ∷ (CS.Send , CS.requestNext) ∷
     (CS.Send , CS.requestNext) ∷ [])) ≡ false
  depth-exceeded = refl

  zero-no-request : does (Zero.checkSession ((CS.Send , CS.requestNext) ∷ [])) ≡ false
  zero-no-request = refl

  zero-can-intersect : does (Zero.checkSession
    ((CS.Send , CS.findIntersect) ∷ (CS.Recv , CS.intersectNotFound) ∷
     (CS.Send , CS.doneK) ∷ [])) ≡ true
  zero-can-intersect = refl

  intersect-exclusive : does (Client.checkSession
    ((CS.Send , CS.requestNext) ∷ (CS.Send , CS.findIntersect) ∷ [])) ≡ false
  intersect-exclusive = refl

  pending-done : does (Client.checkSession
    ((CS.Send , CS.requestNext) ∷ (CS.Send , CS.doneK) ∷ [])) ≡ false
  pending-done = refl

  unsolicited : does (Client.checkSession ((CS.Recv , CS.rollForward) ∷ [])) ≡ false
  unsolicited = refl

  -- Generic rejection transfers back to impossibility in the source semantics.
  unsolicited-impossible : ¬ Client.Original.HasTrace CS.initial ((CS.Recv , CS.rollForward) ∷ [])
  unsolicited-impossible run =
    toWitnessFalse {a? = Client.checkSession ((CS.Recv , CS.rollForward) ∷ [])}
      tt (Client.from-original run)
