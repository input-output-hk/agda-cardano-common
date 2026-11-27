{-# OPTIONS --safe #-}

-- Generic-verifier computations and original-run certificates for both roles.
module CategoricalReplay.BlockFetch.Tests where

open import Data.Bool using (true; false)
open import Data.List using (List; []; _∷_)
open import Data.Nat using (s≤s; z≤n)
open import Data.Product using (_,_)
open import Data.Unit using (tt)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (does; toWitnessFalse)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Cardano_network.Replay.BlockFetchClientSession as BC
import Cardano_network.Replay.BlockFetchServerSession as BS
import CategoricalReplay.BlockFetch.Checker as Checker
import CategoricalReplay.FunctionalReplay as Functional
import CategoricalReplay.ChainSync.Tests

module Client = Checker.Client 2
module Zero = Checker.Client 0
module Server = Checker.Server

clientRows : List BC.E
clientRows =
  (BC.Send , BC.request) ∷ (BC.Recv , BC.startBatch) ∷
  (BC.Recv , BC.block) ∷ (BC.Recv , BC.batchDone) ∷
  (BC.Send , BC.clientDone) ∷ []

serverRows : List BC.E
serverRows =
  (BC.Recv , BC.request) ∷ (BC.Send , BC.startBatch) ∷
  (BC.Send , BC.block) ∷ (BC.Send , BC.batchDone) ∷
  (BC.Recv , BC.clientDone) ∷ []

clientRun : Client.Original._⇒⟨_⟩_ BC.initial clientRows BC.closed
clientRun = Client.Original.vis (BC.issue (s≤s z≤n))
  (Client.Original.vis BC.start (Client.Original.vis BC.body
    (Client.Original.vis BC.end (Client.Original.vis BC.close Client.Original.done))))

serverRun : Server.Original._⇒⟨_⟩_ BS.idle serverRows BS.closed
serverRun = Server.Original.vis BS.receive
  (Server.Original.vis BS.start (Server.Original.vis BS.body
    (Server.Original.vis BS.end (Server.Original.vis BS.close Server.Original.done))))

clientCertificate : Client.Verify.ValidTrace BC.initial (Client.entries clientRows) BC.closed
clientCertificate = Client.certificate clientRun

serverCertificate : Server.Verify.ValidTrace BS.idle (Server.entries serverRows) BS.closed
serverCertificate = Server.certificate serverRun

rows-preserved : Client.trace-events (Client.entries clientRows) ≡ clientRows
rows-preserved = Client.entries-events clientRows

opaque
  unfolding Functional.Check.outputEq

  client-accepted : does (Client.checkSession clientRows) ≡ true
  client-accepted = refl

  server-accepted : does (Server.checkSession serverRows) ≡ true
  server-accepted = refl

  pipeline : does (Client.checkSession
    ((BC.Send , BC.request) ∷ (BC.Send , BC.request) ∷
     (BC.Recv , BC.startBatch) ∷ (BC.Recv , BC.batchDone) ∷
     (BC.Recv , BC.noBlocks) ∷ (BC.Send , BC.clientDone) ∷ [])) ≡ true
  pipeline = refl

  request-during-stream : does (Client.checkSession
    ((BC.Send , BC.request) ∷ (BC.Recv , BC.startBatch) ∷
     (BC.Send , BC.request) ∷ (BC.Recv , BC.block) ∷ [])) ≡ true
  request-during-stream = refl

  depth-exceeded : does (Client.checkSession
    ((BC.Send , BC.request) ∷ (BC.Send , BC.request) ∷
     (BC.Send , BC.request) ∷ [])) ≡ false
  depth-exceeded = refl

  zero-no-request : does (Zero.checkSession ((BC.Send , BC.request) ∷ [])) ≡ false
  zero-no-request = refl

  zero-can-close : does (Zero.checkSession ((BC.Send , BC.clientDone) ∷ [])) ≡ true
  zero-can-close = refl

  empty-prefix : does (Zero.checkSession []) ≡ true
  empty-prefix = refl

  batch-prefix : does (Client.checkSession
    ((BC.Send , BC.request) ∷ (BC.Recv , BC.startBatch) ∷ [])) ≡ true
  batch-prefix = refl

  unsolicited-block : does (Client.checkSession ((BC.Recv , BC.block) ∷ [])) ≡ false
  unsolicited-block = refl

  duplicate-start : does (Client.checkSession
    ((BC.Send , BC.request) ∷ (BC.Recv , BC.startBatch) ∷
     (BC.Recv , BC.startBatch) ∷ [])) ≡ false
  duplicate-start = refl

  noBlocks-in-batch : does (Client.checkSession
    ((BC.Send , BC.request) ∷ (BC.Recv , BC.startBatch) ∷
     (BC.Recv , BC.noBlocks) ∷ [])) ≡ false
  noBlocks-in-batch = refl

  done-pending : does (Client.checkSession
    ((BC.Send , BC.request) ∷ (BC.Send , BC.clientDone) ∷ [])) ≡ false
  done-pending = refl

  server-sequential : does (Server.checkSession
    ((BC.Recv , BC.request) ∷ (BC.Recv , BC.request) ∷ [])) ≡ false
  server-sequential = refl

  -- Generic rejection refutes every source execution of these exact rows.
  unsolicited-impossible : ¬ Client.Original.HasTrace BC.initial ((BC.Recv , BC.block) ∷ [])
  unsolicited-impossible run =
    toWitnessFalse {a? = Client.checkSession ((BC.Recv , BC.block) ∷ [])}
      tt (Client.from-original run)
