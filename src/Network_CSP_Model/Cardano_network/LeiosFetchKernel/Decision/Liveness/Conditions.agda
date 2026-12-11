{-# OPTIONS --guardedness #-}

open import Data.Bool using (Bool)
open import Data.Nat using (ℕ)
open import Relation.Binary using (DecidableEquality)

module Cardano_network.LeiosFetchKernel.Decision.Liveness.Conditions
  (Peer Point : Set)
  (_≟ᵖ_ : DecidableEquality Peer)
  (_≟ᴾ_ : DecidableEquality Point)
  (slotOf : Point → ℕ)
  (cap : Peer → ℕ)
  (depth : ℕ)
  (wellFormed : Point → Bool)
  (bodySize : Point → ℕ)
  where

open import Data.Bool using (false; true)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; findᵇ)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.Maybe using (Maybe; just; nothing; maybe′)
open import Data.Nat using (suc; zero; _<ᵇ_; _≤_)
open import Data.Product using (Σ-syntax; _,_; _×_; proj₁; proj₂)
open import Data.Sum using (_⊎_)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Nullary using (does)

open import Cardano_network.LeiosFetchKernel.Decision.Machine
  Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize public
  renaming (step to machineStep)
open Inst.LTS using (Event; evl; ev; evLabel) public
open import Semantics.LTL.Traces_Based {E = Inst.Events} {I = Inst.Branches}
  using (Trace; ∞Trace; force; step; frameOf; IsTerminator; atom; ◇ᵗ) public
open import Semantics.LTL.Fairness {E = Inst.Events} {I = Inst.Branches}
  using (Fair; Fires) public
open import Cardano_network.LeiosFetchKernel.Decision.Liveness.WitnessFairness
  {E = Inst.Events} {I = Inst.Branches} using (FiresOrDisabled; FairW; FairW⇒Fair) public
open import Semantics.WeakBisim {E = Inst.Events} {I = Inst.Branches}
  using (_═[_]═►_)

-- Reachability uses the machine's operational runs.
Reachable : St → Set
Reachable s = Σ[ w ∈ List Act ] Run s₀ w s

-- The offer includes the body at the given advertised size.
OffersBody : ℕ → Offered → Set
OffersBody n o = (o ≡ Offered.body n) ⊎ (o ≡ bodyAndClosure n)

-- Conditions shared by the delivery premise and the starvation controls.
record PendingWork (p : Point) (q : Peer) (s : St) : Set where
  field
    -- The target lifetime is registered.
    registered : q ∈ registry s
    -- The stored offer is solely for the target point and includes its body.
    sole-offer : Σ[ b ∈ Maybe ℕ ] Σ[ o ∈ Offered ]
      PeerMap.lookup q (offers s) ≡ just ((p , b , o) ∷ []) × OffersBody (bodySize p) o
    -- A5 applies to the initial offer too.
    initial-fit : bodySize p ≤ cap q
    -- The target point is tracked as needing the body.
    missing : PointMap.lookup p (ebState (out s)) ≡ just noBody
    -- The decision walk considers the target point.
    in-focus : focused (out s) p ≡ true
    -- There is no live charge owned by the target lifetime.
    no-live : ∀ {r} → r ∈ live s → owner r ≢ q
    -- The previous publication batch is empty.
    unpublished-empty : toPublish s ≡ []
    -- The target client's FIFOs and pending writes are empty.
    queue-empty : lookup′ q (queue s) ≡ []
    held-empty : lookup′ q (held s) ≡ []
    inflight-empty : lookup′ q (inflight s) ≡ []
    arrived-empty : lookup′ q (arrived s) ≡ []
    writing-empty : lookup′ q (writing s) ≡ []
    -- The decision thread starts signalled and outside a decision.
    signalled : ready s ≡ true
    outside-decision : deciding s ≡ false

-- An idle lifetime has no byte or request index entries and no saved offer drop.
record IdleIndices (p : Point) (q : Peer) (s : St) : Set where
  field
    body-peer-absent : q ∉ PointMap.findWithDefault [] p (requestedEbPeers (out s))
    body-index-absent : PeerMap.lookup q (requestedEbsPerPeer (out s)) ≡ nothing
    -- No job is recorded for the lifetime; an emptied inner map may remain at its key.
    job-index-absent : ∀ point →
      maybe′ (PointMap.findWithDefault [] point) [] (PeerMap.lookup q (requestedJobsPerPeer (out s))) ≡ []
    byte-index-absent : PeerMap.lookup q (requestedBytes (out s)) ≡ nothing
    drops-absent : ∀ {pd} → (q , pd) ∉ dropsToPublish s

-- The stopped-client control requires all pipeline stages to be idle.
record PendingWithoutRunning (p : Point) (q : Peer) (s : St) : Set where
  field
    work : PendingWork p q s
    written-empty : PeerMap.lookup q (written s) ≡ nothing
    idle-indices : IdleIndices p q s

  open PendingWork work public
  open IdleIndices idle-indices public

-- The running-client control still permits a prior failure in this lifetime.
record PendingWithoutFailure (p : Point) (q : Peer) (s : St) : Set where
  field
    pending-work : PendingWithoutRunning p q s
    client-running : PeerMap.findWithDefault false q (clientUp s) ≡ true

  open PendingWithoutRunning pending-work public

-- The pending condition requires both lifetime health flags to permit progress.
record Pending (p : Point) (q : Peer) (s : St) : Set where
  field
    running-work : PendingWithoutFailure p q s
    client-healthy : PeerMap.findWithDefault false q (failing s) ≡ false

  open PendingWithoutFailure running-work public

-- The returned-write control permits a token from a prior request.
record PendingWithoutWritten (p : Point) (q : Peer) (s : St) : Set where
  field
    work : PendingWork p q s
    idle-indices : IdleIndices p q s
    client-running : PeerMap.findWithDefault false q (clientUp s) ≡ true
    client-healthy : PeerMap.findWithDefault false q (failing s) ≡ false

  open PendingWork work public
  open IdleIndices idle-indices public

-- Request bounds prefer the stored offer's bound to the decision forecast.
effectiveBound : Point → Peer → St → (Point → Maybe ℕ) → Maybe ℕ
effectiveBound p q s fc =
  maybe′ (λ entry → maybe′ just (fc p) (proj₁ (proj₂ entry))) (fc p)
    (findᵇ (λ entry → does (p ≟ᴾ proj₁ entry)) (lookup′ q (offers s)))

-- Trace assumptions interpreted at the source of each actual machine action.
Allowed : Point → Peer → St → Act → Set
-- A1 preserves focus and keeps the target point at or above both prune cutoffs.
Allowed p q s (unfocus p′) = p′ ≢ p
Allowed p q s (prune n) = (slotOf p <ᵇ n) ≡ false
Allowed p q s sweepOffers = maybe′ (λ n → (slotOf p <ᵇ n) ≡ false) ⊤ (pendingSweep s)
-- A2 protects the target lifetime against client shutdown and unregistering.
Allowed p q s (release l) = l ≢ q
Allowed p q s (fail l) = l ≢ q
Allowed p q s (stopClient l) = l ≢ q
Allowed p q s (exitLater l) = l ≡ q → l ∉ registry s
-- A3 requires a usable bound for the target on every decision.
-- realisability restriction R1 (not an assumption about the code): the target
-- lifetime ranks a permutation of its stored offers, exact for a singleton.
Allowed p q s (decide fc pick order) =
  (Σ[ b ∈ ℕ ] (effectiveBound p q s fc ≡ just b × bodySize p ≤ b)) ×
  (order q ↭ lookup′ q (offers s))
-- A4 keeps this lifetime's offers on the target point.
-- A5 requires each such offer to include a body that fits the empty cap.
Allowed p q s (offer l p′ b o) =
  l ≡ q → p′ ≡ p × (Σ[ n ∈ ℕ ] (OffersBody n o × n ≤ cap q))
-- A9 rules out bounds rejection for the target point at every peer.
Allowed p q s (processBody l p′ ok) = p′ ≡ p → ok ≡ true
Allowed p q s _ = ⊤

-- A legal step computes the stated successor.
MachineStep : St → Act → St → Set
MachineStep s a t = machineStep s a ≡ just t

-- A finite operational run carries the assumptions at every source boundary.
data CheckedRun (p : Point) (q : Peer) : St → List Act → St → Set where
  end : ∀ {s} → CheckedRun p q s [] s
  next : ∀ {s a t w u} → MachineStep s a t → Allowed p q s a →
    CheckedRun p q t w u → CheckedRun p q s (a ∷ w) u

-- A finite observed prefix carries the matching states and action restrictions.
data CheckedPrefix (p : Point) (q : Peer) : ℕ → St → ∀ {t} → Trace ⊥ t → Set₁ where
  empty : ∀ {s} {tr : Trace ⊥ (Sys s)} → CheckedPrefix p q zero s tr
  leaf : ∀ {n s} {tr : Trace ⊥ (Sys s)} → IsTerminator (frameOf tr) →
    CheckedPrefix p q n s tr
  more : ∀ {n s a t}
    {move : Sys s ═[ ev (evl (event a)) ]═► Sys t} {rest : ∞Trace ⊥ (Sys t)} →
    MachineStep s a t → Allowed p q s a → CheckedPrefix p q n t (force rest) →
    CheckedPrefix p q (suc n) s (step move rest)

-- The point is well formed and every finite prefix satisfies the action clauses.
record Assume (p : Point) (q : Peer) {s : St} (tr : Trace ⊥ (Sys s)) : Set₁ where
  field
    -- A6 requires well-formed body bytes at the target.
    well-formed : wellFormed p ≡ true
    -- A1–A5, A9 and R1 hold on the whole trace.
    on-prefix : ∀ n → CheckedPrefix p q n s tr

-- Operation labels carry the complete machine action.
OnAction : (Act → Set) → Event → Set
OnAction C (evLabel _ Inst.operation a) = C a

-- This class is the single named operation.
Exact : Act → Event → Set
Exact a = OnAction (_≡ a)

-- The single decision thread can choose its snapshot inputs.
Decision : Event → Set
Decision = OnAction λ a →
  Σ[ fc ∈ (Point → Maybe ℕ) ] Σ[ pick ∈ (Point → JobPool → JobPool) ]
  Σ[ order ∈ (Peer → List Offer) ] a ≡ decide fc pick order

-- A processing completion for this client and point, including either verdict.
ProcessBody : Peer → Point → Event → Set
ProcessBody q p = OnAction λ a → Σ[ ok ∈ Bool ] a ≡ processBody q p ok

-- First settlement for the target point is the native acquisition event.
Acquisition : Point → Event → Set
Acquisition p = OnAction (AcqEb p)

-- Weak fairness for the decision thread and the fixed acquisition target.
record FairClasses (Service : (Event → Set) → Set₁) (p : Point) (q : Peer) : Set₁ where
  field
    -- A7 covers the wake and locked decision as distinct operations.
    fair-wake : Service (Exact wake)
    fair-decide : Service Decision
    -- A7 covers the publishing decision thread and the fixed client's pop/send.
    fair-publish : Service (Exact publish)
    fair-pop : Service (Exact (pop q))
    fair-send : Service (Exact (send q))
    -- A8 covers the fixed client's peer reply.
    fair-reply : Service (Exact (reply q))
    -- A7 covers body processing at the fixed client and point.
    fair-process : Service (ProcessBody q p)
    -- A8 covers the fixed client's write return for the point.
    fair-write : Service (Exact (writeDone q p))
    -- A7 covers first settlement at the fixed point.
    fair-settle : Service (Acquisition p)

-- A7 and A8 provide a finite firing-or-disabled witness at each suffix.
Fairness : Point → Peer → ∀ {t} → Trace ⊥ t → Set₁
Fairness p q tr = FairClasses (λ C → FairW C tr) p q

-- Retain the original fairness for the constructive-strength control.
WeakFairness : Point → Peer → ∀ {t} → Trace ⊥ t → Set₁
WeakFairness p q tr = FairClasses (λ C → Fair C tr) p q

-- The original implication used only continuous-enabledness fairness.
WeakAcquiredEbLive : Set₁
WeakAcquiredEbLive =
  ∀ {p q s} → Reachable s → Pending p q s →
  (tr : Trace ⊥ (Sys s)) → Assume p q tr → WeakFairness p q tr →
  ◇ᵗ (atom (Fires (Acquisition p))) tr

-- The liveness proposition at the chosen starting-state condition.
AcquiredEbLiveFrom : (Point → Peer → St → Set) → Set₁
AcquiredEbLiveFrom Start =
  ∀ {p q s} → Reachable s → Start p q s →
  (tr : Trace ⊥ (Sys s)) → Assume p q tr → Fairness p q tr →
  ◇ᵗ (atom (Fires (Acquisition p))) tr

-- The requested liveness proposition uses the corrected pending condition.
AcquiredEbLive : Set₁
AcquiredEbLive = AcquiredEbLiveFrom Pending

-- The original proposition serves as the statement for the stopped-client control.
AcquiredEbLiveWithoutRunning : Set₁
AcquiredEbLiveWithoutRunning = AcquiredEbLiveFrom PendingWithoutRunning

-- The previous proposition serves as the statement for the failing-client control.
AcquiredEbLiveWithoutFailure : Set₁
AcquiredEbLiveWithoutFailure = AcquiredEbLiveFrom PendingWithoutFailure

-- This proposition omits the returned-write check for the corresponding control.
AcquiredEbLiveWithoutWritten : Set₁
AcquiredEbLiveWithoutWritten = AcquiredEbLiveFrom PendingWithoutWritten
