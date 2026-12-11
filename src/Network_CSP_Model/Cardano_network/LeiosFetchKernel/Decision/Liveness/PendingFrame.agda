{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.PendingFrame where

open import Data.Bool using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import Data.Bool.Properties using (∨-zeroʳ)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; filterᵇ; foldl)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe as Maybe using (Maybe; just; nothing; maybe′)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat using (ℕ; zero; suc; _<ᵇ_; _≤_; _≤ᵇ_; _⊔_; _≡ᵇ_)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; sym; trans; subst)
open import Relation.Nullary using (does; Dec; yes; no; ¬_)
import Cardano_network.LeiosFetchKernel.Decision.Liveness.MachineParts as MachineParts

-- The S1 facts that persist from the pending boundary to the target lifetime's charge.
module Standing
  (Peer Point : Set)
  (_≟ᵖ_ : DecidableEquality Peer)
  (_≟ᴾ_ : DecidableEquality Point)
  (slotOf : Point → ℕ)
  (cap : Peer → ℕ)
  (depth : ℕ)
  (wellFormed : Point → Bool)
  (bodySize : Point → ℕ)
  (p : Point)
  (q : Peer)
  where

  open MachineParts.Parts Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize

  -- The target lifetime stores a singleton offer for the target point whose body fits its cap.
  CurrentOffer : Maybe (List Offer) → Set
  CurrentOffer entry = Σ[ b ∈ Maybe ℕ ] Σ[ o ∈ Offered ] Σ[ size ∈ ℕ ]
    (entry ≡ just ((p , b , o) ∷ [])) × OffersBody size o × size ≤ cap q

  -- The standing facts, indexed by exactly the state projections they read.
  record StandingOn (reg : List Peer) (entry : Maybe (List Offer)) (inFocus : Bool)
    (requesters : List Peer) (lv : List Req) (drops : List (Peer × (Point × Drop))) : Set where
    constructor standing
    field
      -- A2 keeps the target lifetime registered.
      registered′ : q ∈ reg
      -- A4/A5 keep a fitting singleton body offer for the target point.
      offered : CurrentOffer entry
      -- A1 keeps the target point focused.
      focused′ : inFocus ≡ true
      -- Before its first charge the target lifetime is absent from the point's body requesters.
      unrequested : q ∉ requesters
      -- Before its first charge the target lifetime owns no live request.
      no-live′ : ∀ {r} → r ∈ lv → owner r ≢ q
      -- No staged offer drop belongs to the target lifetime.
      no-drop : ∀ {pd} → (q , pd) ∉ drops

  open StandingOn public

  -- Read the standing facts at a machine state.
  Standing : St → Set
  Standing s = StandingOn (registry s) (PeerMap.lookup q (offers s)) (focused (out s) p)
    (PointMap.findWithDefault [] p (requestedEbPeers (out s))) (live s) (dropsToPublish s)

  -- The decision-thread fields that only wake, decision and publication change.
  Calm : St → St → Set
  Calm s t = (deciding t ≡ deciding s) × (toPublish t ≡ toPublish s) ×
    (dropsToPublish t ≡ dropsToPublish s) × (ready s ≡ true → ready t ≡ true)

  -- The pending boundary establishes the standing facts.
  pending-standing : ∀ {s} → Pending p q s → Standing s
  pending-standing pending with Pending.sole-offer pending
  ... | b , o , stored , ob = standing (Pending.registered pending)
    (b , o , bodySize p , stored , ob , Pending.initial-fit pending)
    (Pending.in-focus pending) (Pending.body-peer-absent pending)
    (Pending.no-live pending) (Pending.drops-absent pending)

  -- A failed dispatcher guard cannot identify a successor.
  success : ∀ b {s t : St} → (if b then just s else nothing) ≡ just t → s ≡ t
  success true = just-injective
  success false ()

  -- A false dispatcher guard has no successor.
  guard-false : ∀ {b} {u t : St} → b ≡ false → (if b then just u else nothing) ≡ just t → ⊥
  guard-false refl ()

  private
    -- Transport the frame result along the dispatcher's computed successor.
    arrive : ∀ {s u t} → u ≡ t → Standing u × Calm s u → Standing t × Calm s t
    arrive refl result = result

    -- Filtering keeps only members of the original list.
    filter-sub : ∀ {A : Set} (f : A → Bool) {x} xs → x ∈ filterᵇ f xs → x ∈ xs
    filter-sub f [] ()
    filter-sub f (y ∷ ys) mem with f y
    ... | false = there (filter-sub f ys mem)
    ... | true with mem
    ...   | here eq = here eq
    ...   | there rest = there (filter-sub f ys rest)

    -- An element passing the test survives filtering.
    filter-keep : ∀ {A : Set} (f : A → Bool) {x} xs → f x ≡ true → x ∈ xs → x ∈ filterᵇ f xs
    filter-keep f [] keep ()
    filter-keep f (y ∷ ys) keep (here refl) rewrite keep = here refl
    filter-keep f (y ∷ ys) keep (there mem) with f y
    ... | true = there (filter-keep f ys keep mem)
    ... | false = filter-keep f ys keep mem

    -- Unregistering a different lifetime keeps the target registered.
    keep-registered : ∀ l xs → l ≢ q → q ∈ xs → q ∈ filterᵇ (λ other → not (does (l ≟ᵖ other))) xs
    keep-registered l xs differ mem = filter-keep _ xs test mem
      where
      -- The filter test passes at the target lifetime.
      test : not (does (l ≟ᵖ q)) ≡ true
      test with l ≟ᵖ q
      ... | yes same = ⊥-elim (differ same)
      ... | no _ = refl

    -- Filtering the live list keeps the target lifetime without live requests.
    live-filter : ∀ (f : Req → Bool) xs → (∀ {r} → r ∈ xs → owner r ≢ q) →
      ∀ {r} → r ∈ filterᵇ f xs → owner r ≢ q
    live-filter f xs none mem = none (filter-sub f xs mem)

    -- Removing one peer's body request keeps the target lifetime absent.
    drop-absent : ∀ l m point → q ∉ PointMap.findWithDefault [] p m →
      q ∉ PointMap.findWithDefault [] p (dropEbPeer l m point)
    drop-absent l m point absent with point ≟ᴾ p
    ... | no _ = absent
    ... | yes refl with m p
    ...   | nothing = λ ()
    ...   | just xs with filterᵇ (λ y → not (does (l ≟ᵖ y))) xs in kept
    ...     | [] = λ ()
    ...     | y ∷ ys = λ mem → absent (filter-sub _ xs (subst (q ∈_) (sym kept) mem))

    -- Bulk removal of one peer keeps the target lifetime absent.
    drops-absent-all : ∀ l m points → q ∉ PointMap.findWithDefault [] p m →
      q ∉ PointMap.findWithDefault [] p (foldl (dropEbPeer l) m points)
    drops-absent-all l m [] absent = absent
    drops-absent-all l m (point ∷ points) absent =
      drops-absent-all l (dropEbPeer l m point) points (drop-absent l m point absent)

    -- A body refund keeps the focus and keeps the target lifetime absent.
    body-refund : ∀ l point size o → focused o p ≡ true →
      q ∉ PointMap.findWithDefault [] p (requestedEbPeers o) →
      (focused (refundEbRequest l point size o) p ≡ true) ×
      (q ∉ PointMap.findWithDefault [] p (requestedEbPeers (refundEbRequest l point size o)))
    body-refund l point size o foc absent with PeerMap.member l (requestedBytes o)
    ... | false = foc , absent
    ... | true = foc , drop-absent l (requestedEbPeers o) point absent

    -- A transaction refund touches neither focus nor body requesters.
    tx-refund : ∀ l n o →
      (focused (refundTxRequest l n o) ≡ focused o) ×
      (requestedEbPeers (refundTxRequest l n o) ≡ requestedEbPeers o)
    tx-refund l n o with PeerMap.member l (requestedBytes o)
    ... | false = refl , refl
    ... | true = refl , refl

    -- Merging halves keeps the newly announced body size.
    merged-body : ∀ {n o} o₀ → OffersBody n o → OffersBody n (mergeHalves o o₀)
    merged-body (Offered.body _) (inj₁ refl) = inj₁ refl
    merged-body closure (inj₁ refl) = inj₂ refl
    merged-body (bodyAndClosure _) (inj₁ refl) = inj₂ refl
    merged-body o₀ (inj₂ refl) = inj₂ refl

    -- A merged offer from the target lifetime is again a fitting singleton for the target point.
    merge-current : ∀ m b o n → OffersBody n o → n ≤ cap q → CurrentOffer m →
      CurrentOffer (maybe′ (λ old → just (mergeOffer (p , b , o) old)) (just ((p , b , o) ∷ [])) m)
    merge-current m b o n ob fits (b₀ , o₀ , _ , refl , _ , _) with p ≟ᴾ p
    ... | no self = ⊥-elim (self refl)
    ... | yes _ = _ , mergeHalves o o₀ , n , refl , merged-body o₀ ob , fits

    -- An insertion at the target key or elsewhere keeps the current offer under A4/A5.
    insert-current : ∀ l p′ b o s → Dec (l ≡ q) → Allowed p q s (offer l p′ b o) →
      CurrentOffer (PeerMap.lookup q (offers s)) →
      CurrentOffer (PeerMap.lookup q (PeerMap.insertWith (λ _ old → mergeOffer (p′ , b , o) old)
        l ((p′ , b , o) ∷ []) (offers s)))
    insert-current l p′ b o s (no differ) _ cur =
      subst CurrentOffer (sym (PeerMap.lookup-insertWith-other (λ _ old → mergeOffer (p′ , b , o) old)
        l q ((p′ , b , o) ∷ []) (offers s) differ)) cur
    insert-current l p′ b o s (yes refl) allowed cur with allowed refl
    ... | refl , n , ob , fits =
      subst CurrentOffer (sym (PeerMap.lookup-insertWith-same (λ _ old → mergeOffer (p , b , o) old)
        q ((p , b , o) ∷ []) (offers s)))
        (merge-current (PeerMap.lookup q (offers s)) b o n ob fits cur)

    -- An announcement keeps the current offer, whether or not it is recorded.
    offer-current : ∀ l p′ b o s → Allowed p q s (offer l p′ b o) →
      CurrentOffer (PeerMap.lookup q (offers s)) →
      CurrentOffer (PeerMap.lookup q (if registered l s ∧ not (slotOf p′ <ᵇ offerPrunedSlot s)
        then PeerMap.insertWith (λ _ old → mergeOffer (p′ , b , o) old) l ((p′ , b , o) ∷ []) (offers s)
        else offers s))
    offer-current l p′ b o s allowed cur with registered l s ∧ not (slotOf p′ <ᵇ offerPrunedSlot s)
    ... | false = cur
    ... | true = insert-current l p′ b o s (l ≟ᵖ q) allowed cur

    -- A sweep that spares the target slot keeps the current offer.
    sweep-current : ∀ n m → (slotOf p <ᵇ n) ≡ false → CurrentOffer m →
      CurrentOffer (Maybe.map (filterᵇ (λ entry → not (slotOf (proj₁ entry) <ᵇ n))) m)
    sweep-current n m kept (b , o , size , refl , ob , fits) rewrite kept =
      b , o , size , refl , ob , fits

    -- Staged drops of other lifetimes leave the target's stored offers unchanged.
    drops-keep : ∀ ds m → (∀ {pd} → (q , pd) ∉ ds) →
      PeerMap.lookup q (foldl applyDrop m ds) ≡ PeerMap.lookup q m
    drops-keep [] m _ = refl
    drops-keep ((l , pd) ∷ ds) m none =
      trans (drops-keep ds (applyDrop m (l , pd)) (λ mem → none (there mem)))
        (PeerMap.lookup-alter-other _ l q m
          (λ same → none (subst (λ x → (x , pd) ∈ ((l , pd) ∷ ds)) same (here refl))))

    -- Removing focus from another point keeps the target focused.
    unfocus-keeps : ∀ p′ o → p′ ≢ p → focused o p ≡ true →
      not (does (p′ ≟ᴾ p)) ∧ focused o p ≡ true
    unfocus-keeps p′ o differ foc with p′ ≟ᴾ p
    ... | yes same = ⊥-elim (differ same)
    ... | no _ = foc

    -- A prune that spares the target slot keeps the target focused.
    prune-keeps : ∀ n o → (slotOf p <ᵇ n) ≡ false → focused o p ≡ true →
      (if slotOf p <ᵇ n then false else focused o p) ≡ true
    prune-keeps n o kept foc rewrite kept = foc

    -- Focusing any point keeps the target focused, whether or not the point is pruned.
    focus-standing : ∀ (b : Bool) s (o′ : Outstanding) → focused o′ p ≡ true →
      requestedEbPeers o′ ≡ requestedEbPeers (out s) → Standing s →
      Standing (record s { ready = true ; out = if b then out s else o′ })
    focus-standing true s o′ _ _ sd = sd
    focus-standing false s o′ foc same sd =
      standing (registered′ sd) (offered sd) foc
        (subst (λ m → q ∉ PointMap.findWithDefault [] p m) (sym same) (unrequested sd))
        (no-live′ sd) (no-drop sd)

    -- Checking the returned body size preserves the standing facts.
    finish-standing : ∀ l r s u → Standing u × Calm s u →
      Standing (finishBody l r u) × Calm s (finishBody l r u)
    finish-standing l r s u result with bodySize (pt r) ≡ᵇ charge r
    ... | true = result
    ... | false = result

    -- Either body verdict preserves the standing facts.
    disposition-standing : ∀ l r ok s u → Standing u × Calm s u →
      Standing (bodyDisposition l r ok u) × Calm s (bodyDisposition l r ok u)
    disposition-standing l r false s u result = result
    disposition-standing l r true s u result with PointMap.lookup (pt r) (ebState (out u))
    ... | just noBody = result
    ... | just (bodyAcquired _) = finish-standing l r s u result
    ... | nothing = finish-standing l r s u result

    -- Retiring a request with a refunded snapshot preserves the standing facts.
    retire-standing : ∀ l r rs o s → Standing s → focused o p ≡ true →
      q ∉ PointMap.findWithDefault [] p (requestedEbPeers o) →
      Standing (retire l r rs o s) × Calm s (retire l r rs o s)
    retire-standing l r rs o s sd foc absent =
      standing (registered′ sd) (offered sd) foc absent
        (live-filter _ (live s) (no-live′ sd)) (no-drop sd) ,
      refl , refl , refl , λ _ → refl

  -- A bracket exit by a different lifetime preserves the frame and the decision thread.
  exit-standing : ∀ l s → l ≢ q → Standing s → Standing (exitBracket l s) × Calm s (exitBracket l s)
  exit-standing l s differ sd with holderCount l s
  ... | zero = sd , refl , refl , refl , λ _ → refl
  ... | suc _ with registered l s
  ...   | false = sd , refl , refl , refl , λ _ → refl
  ...   | true =
    standing (keep-registered l (registry s) differ (registered′ sd))
      (subst CurrentOffer (sym (PeerMap.lookup-delete-other l q (offers s) differ)) (offered sd))
      (focused′ sd)
      (drops-absent-all l (requestedEbPeers (out s))
        (PeerMap.findWithDefault [] l (requestedEbsPerPeer (out s))) (unrequested sd))
      (live-filter _ (live s) (no-live′ sd)) (no-drop sd) ,
    refl , refl , refl , λ _ → refl

  -- Every checked step other than wake, decision and publication preserves the standing facts.
  step-standing : ∀ {s a t} → Standing s → Allowed p q s a → ¬ Decision (event a) →
    a ≢ wake → a ≢ publish → MachineStep s a t → Standing t × Calm s t
  step-standing {s} {register l} sd _ _ _ _ eq with registered l s
  ... | true = arrive {s} (just-injective eq) (sd , refl , refl , refl , λ r → r)
  ... | false with clientUp s l
  ...   | nothing = arrive {s} (just-injective eq)
    (standing (∈-++⁺ˡ (registered′ sd)) (offered sd) (focused′ sd) (unrequested sd)
      (no-live′ sd) (no-drop sd) , refl , refl , refl , λ r → r)
  ...   | just _ with eq
  ...     | ()
  step-standing {s} {release l} sd differ _ _ _ eq =
    arrive {s} (success (registered l s ∧ (0 <ᵇ holderCount l s)) eq) (exit-standing l s differ sd)
  step-standing {s} {exitLater l} sd outside _ _ _ eq with l ≟ᵖ q
  ... | yes refl = ⊥-elim (outside refl (registered′ sd))
  ... | no differ =
    arrive {s} (success (not (registered l s) ∧ (0 <ᵇ holderCount l s)) eq) (exit-standing l s differ sd)
  step-standing {s} {stopClient l} sd _ _ _ _ eq =
    arrive {s} (success (running l s ∧ not (nonEmpty (lookup′ l (held s))) ∧ not (mustFail l s)) eq)
      (sd , refl , refl , refl , λ r → r)
  step-standing {s} {offer l p′ b o} sd allowed _ _ _ eq =
    arrive {s} (success (PeerMap.member l (clientUp s)) eq)
      (standing (registered′ sd) (offer-current l p′ b o s allowed (offered sd)) (focused′ sd)
        (unrequested sd) (no-live′ sd) (no-drop sd) , refl , refl , refl , λ _ → refl)
  step-standing {s} {focus p′} sd _ _ _ _ eq =
    arrive {s} (just-injective eq)
      (focus-standing (slotOf p′ <ᵇ prunedSlot (out s)) s
        (record (out s)
          { ebState = PointMap.insertWith (λ _ old → old) p′ noBody (ebState (out s))
          ; focused = λ x → does (p′ ≟ᴾ x) ∨ focused (out s) x })
        (trans (cong (does (p′ ≟ᴾ p) ∨_) (focused′ sd)) (∨-zeroʳ _)) refl sd ,
       refl , refl , refl , λ _ → refl)
  step-standing {s} {unfocus p′} sd differ _ _ _ eq =
    arrive {s} (just-injective eq)
      (standing (registered′ sd) (offered sd) (unfocus-keeps p′ (out s) differ (focused′ sd))
        (unrequested sd) (no-live′ sd) (no-drop sd) , refl , refl , refl , λ _ → refl)
  step-standing {s} {prune n} sd kept _ _ _ eq with pendingSweep s
  ... | nothing = arrive {s} (just-injective eq)
    (standing (registered′ sd) (offered sd) (prune-keeps n (out s) kept (focused′ sd))
      (unrequested sd) (no-live′ sd) (no-drop sd) , refl , refl , refl , λ r → r)
  ... | just _ with eq
  ...   | ()
  step-standing {s} {sweepOffers} sd kept _ _ _ eq with pendingSweep s
  ... | just n = arrive {s} (just-injective eq)
    (standing (registered′ sd) (sweep-current n (PeerMap.lookup q (offers s)) kept (offered sd))
      (focused′ sd) (unrequested sd) (no-live′ sd) (no-drop sd) , refl , refl , refl , λ r → r)
  ... | nothing with eq
  ...   | ()
  step-standing {a = wake} _ _ _ no-wake _ _ = ⊥-elim (no-wake refl)
  step-standing {a = decide fc pick order} _ _ quiet _ _ _ = ⊥-elim (quiet (fc , pick , order , refl))
  step-standing {a = publish} _ _ _ _ no-publish _ = ⊥-elim (no-publish refl)
  step-standing {s} {pop l} sd _ _ _ _ eq
    with running l s ∧ not (mustFail l s) | lookup′ l (held s) | lookup′ l (queue s)
  ... | true | [] | _ ∷ _ = arrive {s} (just-injective eq) (sd , refl , refl , refl , λ r → r)
  ... | false | _ | _ with eq
  ...   | ()
  step-standing {s} {pop l} sd _ _ _ _ eq | true | _ ∷ _ | _ with eq
  ... | ()
  step-standing {s} {pop l} sd _ _ _ _ eq | true | [] | [] with eq
  ... | ()
  step-standing {s} {send l} sd _ _ _ _ eq
    with running l s ∧ not (mustFail l s) ∧ (pipeUsage l s <ᵇ (1 ⊔ depth)) | lookup′ l (held s)
  ... | true | _ ∷ [] = arrive {s} (just-injective eq) (sd , refl , refl , refl , λ r → r)
  ... | false | _ with eq
  ...   | ()
  step-standing {s} {send l} sd _ _ _ _ eq | true | [] with eq
  ... | ()
  step-standing {s} {send l} sd _ _ _ _ eq | true | _ ∷ _ ∷ _ with eq
  ... | ()
  step-standing {s} {reply l} sd _ _ _ _ eq
    with running l s ∧ not (mustFail l s) ∧ not (busy l s) | lookup′ l (inflight s)
  ... | true | _ ∷ _ = arrive {s} (just-injective eq) (sd , refl , refl , refl , λ r → r)
  ... | false | _ with eq
  ...   | ()
  step-standing {s} {reply l} sd _ _ _ _ eq | true | [] with eq
  ... | ()
  step-standing {s} {processBody l p′ ok} sd _ _ _ _ eq with lookup′ l (arrived s)
  ... | [] with eq
  ...   | ()
  step-standing {s} {processBody l p′ ok} sd _ _ _ _ eq | r ∷ rs with kind r
  ... | txs _ _ with eq
  ...   | ()
  step-standing {s} {processBody l p′ ok} sd _ _ _ _ eq | r ∷ rs | Req₀.body point size bound
    with body-refund l point size (out s) (focused′ sd) (unrequested sd)
  ... | foc , absent =
    arrive {s} (success (does (p′ ≟ᴾ point) ∧ wellFormed point ∧
        (if ok then bodySize point ≤ᵇ bound else not (bodySize point ≤ᵇ bound))) eq)
      (disposition-standing l r ok s (retire l r rs (refundEbRequest l point size (out s)) s)
        (retire-standing l r rs (refundEbRequest l point size (out s)) s sd foc absent))
  step-standing {s} {processTxs l p′ ok} sd _ _ _ _ eq with lookup′ l (arrived s)
  ... | [] with eq
  ...   | ()
  step-standing {s} {processTxs l p′ ok} sd _ _ _ _ eq | r ∷ rs with kind r
  ... | Req₀.body _ _ _ with eq
  ...   | ()
  step-standing {s} {processTxs l p′ ok} sd _ _ _ _ eq | r ∷ rs | txs point jobs
    with does (p′ ≟ᴾ point) ∧ (ok ∨ hasPendingJob point jobs (refundTxRequest l (charge r) (out s)))
  ... | false with eq
  ...   | ()
  step-standing {s} {processTxs l p′ ok} sd _ _ _ _ eq | r ∷ rs | txs point jobs | true
    with tx-refund l (charge r) (out s)
  ... | same-focus , same-peers
    with retire-standing l r rs (refundTxRequest l (charge r) (out s)) s sd
      (trans (cong (λ f → f p) same-focus) (focused′ sd))
      (subst (λ m → q ∉ PointMap.findWithDefault [] p m) (sym same-peers) (unrequested sd))
  ...   | retired with ok
  ...     | true = arrive {s} (just-injective eq) retired
  ...     | false = arrive {s} (just-injective eq) retired
  step-standing {s} {fail l} sd differ _ _ _ eq =
    arrive {s} (success (running l s ∨ busy l s ∨ mustFail l s) eq) (exit-standing l s differ sd)
  step-standing {s} {writeDone l p′} sd _ _ _ _ eq with lookup′ l (writing s)
  ... | [] with eq
  ...   | ()
  step-standing {s} {writeDone l p′} sd _ _ _ _ eq | r ∷ _ =
    arrive {s} (success (does (p′ ≟ᴾ pt r)) eq) (sd , refl , refl , refl , λ r → r)
  step-standing {s} {writeDoneWithJobs l p′ jobs} sd _ _ _ _ eq with lookup′ l (writing s)
  ... | [] with eq
  ...   | ()
  step-standing {s} {writeDoneWithJobs l p′ jobs} sd _ _ _ _ eq | r ∷ _ =
    arrive {s} (success (isBodyAt p′ r ∧ nonEmpty jobs ∧ validPool jobs) eq) (sd , refl , refl , refl , λ r → r)
  step-standing {s} {settleBody l p′} sd _ _ _ _ eq with PeerMap.lookup l (written s)
  ... | nothing with eq
  ...   | ()
  step-standing {s} {settleBody l p′} sd _ _ _ _ eq | just (r , jobs) =
    arrive {s} (success (isBodyAt p′ r ∧ needsBody p′ s) eq)
      (finish-standing l r s
        (record s { out = acquireEbBody p′ jobs (out s) ; written = PeerMap.delete l (written s) ; ready = true })
        (sd , refl , refl , refl , λ _ → refl))
  step-standing {s} {settleExtra l p′} sd _ _ _ _ eq with PeerMap.lookup l (written s)
  ... | nothing with eq
  ...   | ()
  step-standing {s} {settleExtra l p′} sd _ _ _ _ eq | just (r , _) =
    arrive {s} (success (isBodyAt p′ r ∧ not (needsBody p′ s)) eq)
      (finish-standing l r s (record s { written = PeerMap.delete l (written s) ; ready = true })
        (sd , refl , refl , refl , λ _ → refl))
  step-standing {s} {settleTxs l p′} sd _ _ _ _ eq
    with Maybe.map (λ entry → kind (proj₁ entry)) (PeerMap.lookup l (written s))
  ... | nothing with eq
  ...   | ()
  step-standing {s} {settleTxs l p′} sd _ _ _ _ eq | just (Req₀.body _ _ _) with eq
  ... | ()
  step-standing {s} {settleTxs l p′} sd _ _ _ _ eq | just (txs point _) =
    arrive {s} (success (does (p′ ≟ᴾ point)) eq) (sd , refl , refl , refl , λ _ → refl)

  -- Publication of drops of other lifetimes keeps the standing facts and clears both batches.
  publish-standing : ∀ {s t} → Standing s → MachineStep s publish t →
    Standing t × (toPublish t ≡ []) × (dropsToPublish t ≡ []) ×
    (ready t ≡ ready s) × (deciding t ≡ deciding s)
  publish-standing {s} sd eq with success (nonEmpty (toPublish s) ∨ nonEmpty (dropsToPublish s)) eq
  ... | refl =
    standing (registered′ sd)
      (subst CurrentOffer (sym (drops-keep (dropsToPublish s) (offers s) (no-drop sd))) (offered sd))
      (focused′ sd) (unrequested sd) (no-live′ sd) (λ ()) ,
    refl , refl , refl , refl

  -- Consuming the signal keeps the standing facts and takes the decision lock.
  wake-standing : ∀ {s t} → Standing s → MachineStep s wake t →
    Standing t × (deciding t ≡ true) × (toPublish t ≡ toPublish s) × (dropsToPublish t ≡ dropsToPublish s)
  wake-standing {s} sd eq
    with success (ready s ∧ not (deciding s) ∧ not (nonEmpty (toPublish s)) ∧
      not (nonEmpty (dropsToPublish s))) eq
  ... | refl = sd , refl , refl , refl
