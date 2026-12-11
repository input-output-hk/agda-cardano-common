{-# OPTIONS --guardedness #-}

open import Data.Bool using (Bool)
open import Data.Nat using (ℕ)
open import Relation.Binary using (DecidableEquality)

module Cardano_network.LeiosFetchKernel.Decision.Liveness.EnabledStages
  (Peer Point : Set)
  (_≟ᵖ_ : DecidableEquality Peer)
  (_≟ᴾ_ : DecidableEquality Point)
  (slotOf : Point → ℕ)
  (cap : Peer → ℕ)
  (depth : ℕ)
  (wellFormed : Point → Bool)
  (bodySize : Point → ℕ)
  where

open import Cardano_network.LeiosFetchKernel.Decision.Liveness.Conditions
  Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
open import Data.Bool using (true; false; T)
open import Data.List using ([]; _∷_)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (zero; suc; _≤_; _<ᵇ_; _⊔_)
open import Data.Nat.Properties using (≤⇒≤ᵇ)
open import Data.Product using (Σ-syntax; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (does; yes; no)
open import Relation.Nullary.Negation using (contradiction)
open import Semantics.LTL.Fairness {E = Inst.Events} {I = Inst.Branches} using (WEnabled)
open import Semantics.WeakBisim {E = Inst.Events} {I = Inst.Branches}
  using (wev; τ*-refl)

-- A true Boolean guard lifts the propositional evidence to a dispatcher equation.
guard-true : ∀ {b} → T b → b ≡ true
guard-true {true} _ = refl
guard-true {false} ()

-- A successful dispatcher transition is a weak visible enabling witness.
enable : ∀ {s a} {C : Event → Set} → C (event a) →
  (Σ[ t ∈ St ] MachineStep s a t) → WEnabled C (Sys s)
enable {a = a} fires (t , move) =
  event a , Sys t , wev τ*-refl (Inst.visible-intro move) τ*-refl , fires

-- S1 can consume the signal once the previous publication has finished.
wake-enabled : ∀ {s} → ready s ≡ true → deciding s ≡ false →
  toPublish s ≡ [] → dropsToPublish s ≡ [] → WEnabled (Exact wake) (Sys s)
wake-enabled {s} signal unlocked requests drops =
  enable {s = s} {a = wake} {C = Exact wake} refl (outcome signal unlocked requests drops)
  where
  -- Compute the unique state that consumes the signal and holds the decision lock.
  outcome : ready s ≡ true → deciding s ≡ false →
    toPublish s ≡ [] → dropsToPublish s ≡ [] → Σ[ t ∈ St ] MachineStep s wake t
  outcome r d p f rewrite r | d | p | f = _ , refl

-- S1 can take the locked snapshot with any inputs, with Allowed restricting the observed decision.
decide-enabled : ∀ {s} → deciding s ≡ true → WEnabled Decision (Sys s)
decide-enabled {s} locked =
  enable {s = s} {a = decide fc pick order} {C = Decision}
    (fc , pick , order , refl) (outcome locked)
  where
  -- These inputs only witness an enabled decision and carry no trace assumption.
  fc : Point → Data.Maybe.Maybe ℕ
  fc _ = nothing

  -- The enabling decision keeps the existing job order.
  pick : Point → JobPool → JobPool
  pick _ jobs = jobs

  -- The enabling decision uses the stored order.
  order : Peer → Data.List.List Offer
  order q = lookup′ q (offers s)

  -- The dispatcher guard depends only on the held decision lock.
  outcome : deciding s ≡ true → Σ[ t ∈ St ] MachineStep s (decide fc pick order) t
  outcome d rewrite d = _ , refl

-- S2 publication is enabled as long as the charged batch contains a request.
publish-enabled : ∀ {s r rs} → toPublish s ≡ r ∷ rs →
  WEnabled (Exact publish) (Sys s)
publish-enabled {s} {r} {rs} pending =
  enable {s = s} {a = publish} {C = Exact publish} refl (outcome pending)
  where
  -- A nonempty batch takes the publishing branch.
  outcome : toPublish s ≡ r ∷ rs → Σ[ t ∈ St ] MachineStep s publish t
  outcome batch rewrite batch = _ , refl

-- The client can take a queued request when its local held slot is free.
pop-enabled : ∀ {s q r rs} → PeerMap.findWithDefault false q (clientUp s) ≡ true →
  PeerMap.findWithDefault false q (failing s) ≡ false →
  lookup′ q (held s) ≡ [] → lookup′ q (queue s) ≡ r ∷ rs →
  WEnabled (Exact (pop q)) (Sys s)
pop-enabled {s} {q} {r} {rs} up healthy free queued =
  enable {s = s} {a = pop q} {C = Exact (pop q)} refl (outcome up healthy free queued)
  where
  -- The guard covers the two health flags and the heads of the two client stages.
  outcome : PeerMap.findWithDefault false q (clientUp s) ≡ true →
    PeerMap.findWithDefault false q (failing s) ≡ false →
    lookup′ q (held s) ≡ [] → lookup′ q (queue s) ≡ r ∷ rs →
    Σ[ t ∈ St ] MachineStep s (pop q) t
  outcome u h f x rewrite u | h | f | x = _ , refl

-- A head callback for the requested point is enabled with the successful verdict.
process-enabled : ∀ {s q p r rs size bound} → lookup′ q (arrived s) ≡ r ∷ rs →
  kind r ≡ Req₀.body p size bound → wellFormed p ≡ true → bodySize p ≤ bound →
  WEnabled (ProcessBody q p) (Sys s)
process-enabled {s} {q} {p} {r} {rs} {size} {bound} head kind′ formed fits =
  enable {s = s} {a = processBody q p true} {C = ProcessBody q p}
    (true , refl) (outcome head kind′ formed (guard-true (≤⇒≤ᵇ fits)))
  where
  -- Point matching with the requested head uses reflexivity of the key test.
  same : does (p ≟ᴾ p) ≡ true
  same with p ≟ᴾ p
  ... | yes _ = refl
  ... | no different = contradiction refl different

  -- A6 and the stored request bound let the dispatcher accept the callback.
  outcome : lookup′ q (arrived s) ≡ r ∷ rs → kind r ≡ Req₀.body p size bound →
    wellFormed p ≡ true → (bodySize p Data.Nat.≤ᵇ bound) ≡ true →
    Σ[ t ∈ St ] MachineStep s (processBody q p true) t
  outcome arrived′ kind′ formed′ bound′ rewrite arrived′ | kind′ | same | formed′ | bound′ = _ , refl

-- The dispatcher clamps the configured pipeline depth to one or more.
positive-depth : ∀ n → (0 <ᵇ (1 ⊔ n)) ≡ true
positive-depth zero = refl
positive-depth (suc _) = refl

-- S3 sends from the held slot when the otherwise idle pipe has capacity.
send-enabled : ∀ {s q r} → PeerMap.findWithDefault false q (clientUp s) ≡ true →
  PeerMap.findWithDefault false q (failing s) ≡ false →
  lookup′ q (held s) ≡ r ∷ [] →
  lookup′ q (inflight s) ≡ [] → lookup′ q (arrived s) ≡ [] →
  lookup′ q (writing s) ≡ [] → PeerMap.lookup q (written s) ≡ nothing →
  WEnabled (Exact (send q)) (Sys s)
send-enabled {s} {q} {r} up healthy held′ flight arrival write returned =
  enable {s = s} {a = send q} {C = Exact (send q)} refl
    (outcome up healthy held′ flight arrival write returned)
  where
  -- With no outstanding work the minimum one-entry depth permits this send.
  outcome : PeerMap.findWithDefault false q (clientUp s) ≡ true →
    PeerMap.findWithDefault false q (failing s) ≡ false →
    lookup′ q (held s) ≡ r ∷ [] →
    lookup′ q (inflight s) ≡ [] → lookup′ q (arrived s) ≡ [] →
    lookup′ q (writing s) ≡ [] → PeerMap.lookup q (written s) ≡ nothing →
    Σ[ t ∈ St ] MachineStep s (send q) t
  outcome u h d f a w e rewrite u | h | d | f | a | w | e | positive-depth depth = _ , refl

-- S4 can receive the oldest in-flight request while its callback slot is free.
reply-enabled : ∀ {s q r rs} → PeerMap.findWithDefault false q (clientUp s) ≡ true →
  PeerMap.findWithDefault false q (failing s) ≡ false →
  lookup′ q (inflight s) ≡ r ∷ rs → lookup′ q (arrived s) ≡ [] →
  lookup′ q (writing s) ≡ [] → PeerMap.lookup q (written s) ≡ nothing →
  WEnabled (Exact (reply q)) (Sys s)
reply-enabled {s} {q} {r} {rs} up healthy flight arrival write returned =
  enable {s = s} {a = reply q} {C = Exact (reply q)} refl
    (outcome up healthy flight arrival write returned)
  where
  -- Reply requires both healthy flags, a pipeline head, and a free receiver.
  outcome : PeerMap.findWithDefault false q (clientUp s) ≡ true →
    PeerMap.findWithDefault false q (failing s) ≡ false →
    lookup′ q (inflight s) ≡ r ∷ rs → lookup′ q (arrived s) ≡ [] →
    lookup′ q (writing s) ≡ [] → PeerMap.lookup q (written s) ≡ nothing →
    Σ[ t ∈ St ] MachineStep s (reply q) t
  outcome u h f a w e rewrite u | h | f | a | w | e = _ , refl

-- A named write can return when it is at the head of the writing stage.
write-enabled : ∀ {s q r rs} → lookup′ q (writing s) ≡ r ∷ rs →
  WEnabled (Exact (writeDone q (pt r))) (Sys s)
write-enabled {s} {q} {r} {rs} writing′ =
  enable {s = s} {a = writeDone q (pt r)} {C = Exact (writeDone q (pt r))} refl
    (outcome writing′)
  where
  -- The default write return leaves an empty local job pool.
  outcome : lookup′ q (writing s) ≡ r ∷ rs →
    Σ[ t ∈ St ] MachineStep s (writeDone q (pt r)) t
  outcome w rewrite w with pt r ≟ᴾ pt r
  ... | yes _ = _ , refl
  ... | no different = contradiction refl different

-- S6 can settle the returned body while its point is still missing.
settle-enabled : ∀ {s q p r jobs size bound} →
  PeerMap.lookup q (written s) ≡ just (r , jobs) →
  kind r ≡ Req₀.body p size bound →
  PointMap.lookup p (ebState (out s)) ≡ just noBody →
  WEnabled (Acquisition p) (Sys s)
settle-enabled {s} {q} {p} {r} {jobs} {size} {bound} returned kind′ missing =
  enable {s = s} {a = settleBody q p} {C = Acquisition p}
    (q , refl) (outcome returned kind′ missing)
  where
  -- Settlement is enabled independent of the post-settlement size check.
  outcome : PeerMap.lookup q (written s) ≡ just (r , jobs) →
    kind r ≡ Req₀.body p size bound →
    PointMap.lookup p (ebState (out s)) ≡ just noBody →
    Σ[ t ∈ St ] MachineStep s (settleBody q p) t
  outcome w k m rewrite w | k | m with p ≟ᴾ p
  ... | yes _ = _ , refl
  ... | no different = contradiction refl different
