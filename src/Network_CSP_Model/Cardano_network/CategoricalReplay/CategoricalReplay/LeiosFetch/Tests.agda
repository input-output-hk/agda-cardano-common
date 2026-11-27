{-# OPTIONS --safe #-}

-- Semantic checks for the first adapter milestone, before hint reconstruction.
module CategoricalReplay.LeiosFetch.Tests where

open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_)
open import Data.Nat using (s≤s; z≤n)
open import Data.Product using (_×_; _,_; Σ-syntax)
open import Relation.Nullary using (¬_)
import Cardano_network.Replay.LeiosFetchSession as Fetch
import CategoricalReplay.LeiosFetch.Machine as FetchMachine

open FetchMachine 2
open Fetch.Spec 2 using
  (cSendBlockReq; cRecvBlock; cSendDone; cStop; cDrainBlock; cDrainDone
  ; sRecvBlockReq; sServe; sSendBlock; sRecvDone)

-- A checked client exchanges one block, then ends with no outstanding request.
clientEvents : List Fetch.E
clientEvents =
  (Fetch.Send , Fetch.MsgLeiosBlockRequest 1 10) ∷
  (Fetch.Recv , Fetch.MsgLeiosBlock 1 1) ∷
  (Fetch.Send , Fetch.MsgLeiosDone) ∷ []

clientRun : Original._⇒⟨_⟩_ clientInitial clientEvents Fetch.cClosed
clientRun =
  Original.vis (cSendBlockReq (s≤s z≤n))
    (Original.vis (cRecvBlock (s≤s z≤n))
      (Original.vis cSendDone Original.done))

-- The expansion is a real Machine.Trace.Run and preserves the closed target.
clientExpansion : Σ[ ls ∈ Labels ]
  (MachineTrace.Run clientInitial ls Fetch.cClosed × Observes ls clientEvents)
clientExpansion = realize clientRun

-- Server application service is an explicit internal action, absent from rows.
serverEvents : List Fetch.E
serverEvents =
  (Fetch.Recv , Fetch.MsgLeiosBlockRequest 1 10) ∷
  (Fetch.Send , Fetch.MsgLeiosBlock 1 1) ∷
  (Fetch.Recv , Fetch.MsgLeiosDone) ∷ []

serverRun : Original._⇒⟨_⟩_ serverInitial serverEvents Fetch.sClosed
serverRun =
  Original.vis sRecvBlockReq
    (Original.tau sServe
      (Original.vis sSendBlock (Original.vis sRecvDone Original.done)))

serverExpansion : Σ[ ls ∈ Labels ]
  (MachineTrace.Run serverInitial ls Fetch.sClosed × Observes ls serverEvents)
serverExpansion = realize serverRun

-- A silent stop permits a mismatching hash only along the original drain path.
drainEvents : List Fetch.E
drainEvents =
  (Fetch.Send , Fetch.MsgLeiosBlockRequest 1 10) ∷
  (Fetch.Recv , Fetch.MsgLeiosBlock 2 1) ∷
  (Fetch.Send , Fetch.MsgLeiosDone) ∷ []

drainRun : Original._⇒⟨_⟩_ clientInitial drainEvents Fetch.cClosed
drainRun =
  Original.vis (cSendBlockReq (s≤s z≤n))
    (Original.tau cStop
      (Original.vis (cDrainBlock (s≤s z≤n))
        (Original.vis cDrainDone Original.done)))

drainExpansion : Σ[ ls ∈ Labels ]
  (MachineTrace.Run clientInitial ls Fetch.cClosed × Observes ls drainEvents)
drainExpansion = realize drainRun

-- An idle server cannot send an initiator request, even after silent expansion.
badServerEvents : List Fetch.E
badServerEvents = (Fetch.Send , Fetch.MsgLeiosBlockRequest 1 10) ∷ []

badServerImpossible : ¬ Original.HasTrace serverInitial badServerEvents
badServerImpossible (_ , Original.tau () _)
badServerImpossible (_ , Original.vis () _)

-- The same negative control excludes ALL explicit machine reconstructions.
badMachineImpossible : ObservedRun serverInitial badServerEvents → ⊥
badMachineImpossible (_ , t , run , obs) =
  badServerImpossible (t , sound run obs)
