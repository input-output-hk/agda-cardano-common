{-# OPTIONS --safe #-}

-- Bounded prototype Notify: generic checking and original-run correspondence.
module CategoricalReplay.LeiosNotify.Tests where

open import Data.Bool using (true; false)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (nothing; just)
open import Data.Product using (_,_)
open import Data.Unit using (tt)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (does; toWitnessFalse)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Cardano_network.Replay.LeiosNotifySession as Log
import Cardano_network.Replay.LeiosNotifyPipeline as LN
import CategoricalReplay.LeiosNotify.Checker as Checker
import CategoricalReplay.FunctionalReplay as Functional
import CategoricalReplay.TxSubmission2.Tests

module Client = Checker 2 LN.client
module Server = Checker 2 LN.server
module One = Checker 1 LN.client
module Zero = Checker 0 LN.client

clientRows : List LN.E
clientRows =
  (LN.Send , Log.RequestNext) ∷ (LN.Send , Log.RequestNext) ∷
  (LN.Send , Log.Quit) ∷ (LN.Recv , Log.BlockAnnouncement (just (10 , 20 , 30))) ∷
  (LN.Recv , Log.Votes ((11 , 2) ∷ [])) ∷ (LN.Recv , Log.Done) ∷ []

serverRows : List LN.E
serverRows =
  (LN.Recv , Log.RequestNext) ∷ (LN.Recv , Log.RequestNext) ∷
  (LN.Recv , Log.Quit) ∷ (LN.Send , Log.Canceled) ∷
  (LN.Send , Log.Canceled) ∷ (LN.Send , Log.Done) ∷ []

clientRun : Client.Original._⇒⟨_⟩_ LN.idle clientRows LN.closed
clientRun = Client.Original.vis refl (Client.Original.vis refl
  (Client.Original.vis refl (Client.Original.vis refl
    (Client.Original.vis refl (Client.Original.vis refl Client.Original.done)))))

serverRun : Server.Original._⇒⟨_⟩_ LN.idle serverRows LN.closed
serverRun = Server.Original.vis refl (Server.Original.vis refl
  (Server.Original.vis refl (Server.Original.vis refl
    (Server.Original.vis refl (Server.Original.vis refl Server.Original.done)))))

clientCertificate : Client.Verify.ValidTrace LN.idle (Client.entries clientRows) LN.closed
clientCertificate = Client.certificate clientRun

serverCertificate : Server.Verify.ValidTrace LN.idle (Server.entries serverRows) LN.closed
serverCertificate = Server.certificate serverRun

-- Retained metadata is echoed exactly even though control steps inspect only kinds.
rows-preserved : Client.trace-events (Client.entries clientRows) ≡ clientRows
rows-preserved = Client.entries-events clientRows

opaque
  unfolding Functional.Check.outputEq

  client-accepted : does (Client.checkSession clientRows) ≡ true
  client-accepted = refl

  server-accepted : does (Server.checkSession serverRows) ≡ true
  server-accepted = refl

  depth-exceeded : does (One.checkSession clientRows) ≡ false
  depth-exceeded = refl

  zero-can-quit : does (Zero.checkSession
    ((LN.Send , Log.Quit) ∷ (LN.Recv , Log.Done) ∷ [])) ≡ true
  zero-can-quit = refl

  zero-no-request : does (Zero.checkSession ((LN.Send , Log.RequestNext) ∷ [])) ≡ false
  zero-no-request = refl

  normal-canceled : does (Client.checkSession
    ((LN.Send , Log.RequestNext) ∷ (LN.Recv , Log.Canceled) ∷ [])) ≡ true
  normal-canceled = refl

  offers : does (Client.checkSession
    ((LN.Send , Log.RequestNext) ∷ (LN.Recv , Log.BlockOffer 1 2 3) ∷
     (LN.Send , Log.RequestNext) ∷ (LN.Recv , Log.BlockTxsOffer 1 2) ∷ [])) ≡ true
  offers = refl

  announcement-prefix : does (Client.checkSession
    ((LN.Send , Log.RequestNext) ∷ (LN.Recv , Log.BlockAnnouncement nothing) ∷ [])) ≡ true
  announcement-prefix = refl

  pending-prefix : does (Client.checkSession ((LN.Send , Log.RequestNext) ∷ [])) ≡ true
  pending-prefix = refl

  empty-prefix : does (Zero.checkSession []) ≡ true
  empty-prefix = refl

  unsolicited : does (Client.checkSession ((LN.Recv , Log.Votes []) ∷ [])) ≡ false
  unsolicited = refl

  done-before-drained : does (Client.checkSession
    ((LN.Send , Log.RequestNext) ∷ (LN.Send , Log.Quit) ∷ (LN.Recv , Log.Done) ∷ [])) ≡ false
  done-before-drained = refl

  server-no-normal-after-quit : does (Server.checkSession
    ((LN.Recv , Log.RequestNext) ∷ (LN.Recv , Log.Quit) ∷
     (LN.Send , Log.Votes []) ∷ [])) ≡ false
  server-no-normal-after-quit = refl

  no-new-request-after-quit : does (Client.checkSession
    ((LN.Send , Log.Quit) ∷ (LN.Send , Log.RequestNext) ∷ [])) ≡ false
  no-new-request-after-quit = refl

  unsolicited-impossible : ¬ Client.Original.HasTrace LN.idle ((LN.Recv , Log.Votes []) ∷ [])
  unsolicited-impossible run =
    toWitnessFalse {a? = Client.checkSession ((LN.Recv , Log.Votes []) ∷ [])}
      tt (Client.from-original run)
