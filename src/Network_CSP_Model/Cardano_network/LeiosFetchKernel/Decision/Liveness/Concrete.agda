{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.Concrete where

open import Data.Bool using (true)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (just; nothing; maybe′)
import Data.Nat as Nat
open Nat using (ℕ; _≤_)
open import Data.Product using (_,_)

import Cardano_network.LeiosFetchKernel.Decision.Liveness.Conditions as Conditions

-- MODEL-LEVEL: The fixture has synthetic three-byte EBs and a five-byte cap, with the node's depth of 150.
-- Haskell: leiosFetchPipelineDepth N/Network/LeiosFetch.hs:20-21; leiosFetchClient N/Network/NodeToNode/LeiosFetch.hs:87-92
open Conditions ℕ ℕ Nat._≟_ Nat._≟_ (λ n → n) (λ _ → 5) 150
  (λ _ → true) (λ _ → 3) public

-- Read the target of a computed transition, with the run checking success.
advance : St → Act → St
advance s a = maybe′ (λ t → t) s (machineStep s a)

-- Evaluate the endpoint of a concrete schedule.
runWord : St → List Act → St
runWord s [] = s
runWord s (a ∷ as) = runWord (advance s a) as

-- Point seven's sole offer has the LeiosNotify shape: a body size and no bound.
-- Haskell: leiosNotifyClient/MsgLeiosBlockOffer N/Network/NodeToNode/LeiosNotify.hs:149-153
offer7 : Act
offer7 = offer 0 7 nothing (Offered.body 3)

-- Use the stored offer order for point seven's only peer, with a nine-byte forecast bound.
-- Haskell: leiosFetchDecisionLoop/forecastEbBounds LF/Kernel.hs:564; assignBody/eEbBounds LF/Decision.hs:1041-1043
decide7 : Act
decide7 = decide (λ _ → just 9) (λ _ jobs → jobs)
  (λ { 0 → (7 , nothing , Offered.body 3) ∷ [] ; _ → [] })

-- Three bytes fit both the cap and the forecast bound.
fit5 : 3 ≤ 5
fit5 = Nat.s≤s (Nat.s≤s (Nat.s≤s Nat.z≤n))

-- The three-byte body also fits the declared nine-byte bound.
fit9 : 3 ≤ 9
fit9 = Nat.s≤s (Nat.s≤s (Nat.s≤s Nat.z≤n))
