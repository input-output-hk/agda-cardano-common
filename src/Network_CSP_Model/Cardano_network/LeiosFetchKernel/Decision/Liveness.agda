{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness where

import Cardano_network.LeiosFetchKernel.Decision.Liveness.Conditions as Conditions
import Cardano_network.LeiosFetchKernel.Decision.Liveness.BodyProcessing as Processing

import Cardano_network.LeiosFetchKernel.Decision.Liveness.ChargedProgress as FromCharge
import Cardano_network.LeiosFetchKernel.Decision.Liveness.DecisionLock as Locking
import Cardano_network.LeiosFetchKernel.Decision.Liveness.PendingStart as Start
import Cardano_network.LeiosFetchKernel.Decision.Liveness.DecisionCharge as Charge
import Cardano_network.LeiosFetchKernel.Decision.Liveness.NoBodyInvariant as EBInvariant
import Cardano_network.LeiosFetchKernel.Decision.Liveness.Publication as Publish
import Cardano_network.LeiosFetchKernel.Decision.Liveness.PipelineProgress as Pipeline
import Cardano_network.LeiosFetchKernel.Decision.Liveness.ProcessingProgress as BodyProgress
import Cardano_network.LeiosFetchKernel.Decision.Liveness.Settlement as Settling
import Cardano_network.LeiosFetchKernel.Decision.Liveness.WitnessFairness as WitnessFair
import Cardano_network.LeiosFetchKernel.Decision.Liveness.WitnessProgress as WitnessScan
import Cardano_network.LeiosFetchKernel.Decision.Liveness.PendingFrame as Frame
import Cardano_network.LeiosFetchKernel.Decision.Liveness.DecisionTarget as Target
import Cardano_network.LeiosFetchKernel.Decision.Liveness.PendingProgress as S1

-- Export the generic task interface with the machine's parameters.
module Guarantee = Conditions

-- Export the generic body-reply case of the EB state invariant.
module BodyProcessing = Processing

-- Export the checked decision snapshot.
module DecisionCharge = Charge.Snapshot
-- Export the reachable-run acquisition invariant for EB states.
module NoBodyInvariant = EBInvariant

-- Export the facts about the empty pending state.
module PendingStart = Start.Start
-- Export the decision-lock invariant.
module DecisionLock = Locking.Lock
-- Export the S2–S6 composition from a charged decision.
module ChargedProgress = FromCharge.Charged

-- Export the S1 standing facts.
module PendingFrame = Frame.Standing
-- Export the target charge of the locked decision.
module DecisionTarget = Target.Target
-- Export the S1 phase composition.
module PendingProgress = S1.Progress

-- Export the assembled conditional AcquiredEb liveness theorem at the pending boundary.
module Theorem = S1.Theorem

-- Export publication progress.
module Publication = Publish.Stage
-- Export pipeline progress.
module PipelineProgress = Pipeline.Stages
-- Export body-processing progress.
module ProcessingProgress = BodyProgress.Stage
-- Export settlement progress.
module Settlement = Settling.Stage

-- Export the witness fairness encoding.
module WitnessFairness = WitnessFair
-- Export the witness-fairness tail lemma.
module WitnessProgress = WitnessScan

-- Export the concrete delivery and starvation certificates.
module Example where
  open import Cardano_network.LeiosFetchKernel.Decision.Liveness.Concrete public
  open import Cardano_network.LeiosFetchKernel.Decision.Liveness.Delivery public
    using (pending-reachable; pending-delivers; delivery-allowed; delivery-well-formed
          ; deliveryPrefix; deliveryWord; pendingState; deliveredState)
  open import Cardano_network.LeiosFetchKernel.Decision.Liveness.FairDelivery public using (pending-delivers-fair)
  open import Cardano_network.LeiosFetchKernel.Decision.Liveness.StoppedClient public using (stopped-client-starves; failed-pending-pop-blocked)
  open import Cardano_network.LeiosFetchKernel.Decision.Liveness.FailingClient public using (failing-client-starves; failing-client-pop-blocked)
  open import Cardano_network.LeiosFetchKernel.Decision.Liveness.FailureHistory public using (failure-pending-flags)
  open import Cardano_network.LeiosFetchKernel.Decision.Liveness.PendingWriteHistory public
    using (pending-write-pending; pending-write-history-run; pending-write-token)
  open import Cardano_network.LeiosFetchKernel.Decision.Liveness.PendingWrite public
    using (pending-write-starves; pending-write-reply-blocked; pending-write-can-unblock)
  open import Cardano_network.LeiosFetchKernel.Decision.Liveness.FairnessStrength public
    using (liveness-implies-markov; wake-prerequisite-conflict)
  open import Cardano_network.LeiosFetchKernel.Decision.Liveness.StaleIndex public
    using (stale-index-state; stale-index-reachable; stale-index-no-charge; stale-index-body
          ; stale-index-skips; stale-index-window-closes; stale-index-cleared-on-removal)
