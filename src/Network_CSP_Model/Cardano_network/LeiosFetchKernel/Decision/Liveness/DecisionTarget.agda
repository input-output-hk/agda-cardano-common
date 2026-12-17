{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.DecisionTarget where

open import Data.Bool using (Bool; true; false; not; _∧_; if_then_else_)
open import Data.Bool.ListAction using (any)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; filterᵇ; map; length)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing; maybe′)
open import Data.Nat as Nat using (ℕ; zero; suc; _+_; _<ᵇ_; _≤_)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; sym; trans; subst)
open import Relation.Nullary using (does; yes; no)
import Cardano_network.LeiosFetchKernel.Decision.Conservation as Conservation
import Cardano_network.LeiosFetchKernel.Decision.Liveness.ChargedProgress as ChargedProgress
import Cardano_network.LeiosFetchKernel.Decision.Liveness.DecisionCharge as DecisionCharge
import Cardano_network.LeiosFetchKernel.Decision.Liveness.MachineParts as MachineParts
import Cardano_network.LeiosFetchKernel.Decision.Liveness.PendingFrame as PendingFrame
import Cardano_network.LeiosFetchKernel.Decision.Liveness.PendingStart as PendingStart
import Cardano_network.LeiosFetchKernel.Decision.Liveness.WaitingParts as WaitingParts

-- The locked decision charges the target lifetime's singleton body for the target point.
module Target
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
  open DecisionCharge.Snapshot Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
    using (resolve-singleton; singleton-charges-body)
  open PendingFrame.Standing Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize p q
    using (Standing; registered′; offered; focused′; unrequested; no-live′; success)
  open ChargedProgress.Charged Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize p q
    using (Head)
  open WaitingParts.FIFO Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize using (owned)
  open Conservation.Guarantees Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
    using (conserved)
  open PendingStart.Start Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
    using (zero-charges)

  -- The target's view of the accounting state, which other lifetimes' assignments keep.
  OutFrame : Outstanding → Set
  OutFrame o = (focused o p ≡ true) × (PointMap.lookup p (ebState o) ≡ just noBody) ×
    (q ∉ PointMap.findWithDefault [] p (requestedEbPeers o)) × (balance q o ≡ 0)

  private
    -- The job IDs held at the peer exclude those candidates from the new request.
    eligible : Peer → Point → JobPool → Outstanding → JobPool
    eligible l pt jobs o = filterᵇ (λ entry → not (any (λ i → does (proj₁ entry Nat.≟ i)) held-ids)) jobs
      where
      -- Read the current per-point job index of the selected peer.
      held-ids : List JobId
      held-ids = maybe′ (PointMap.findWithDefault [] pt) [] (PeerMap.lookup l (requestedJobsPerPeer o))

    -- Feed the user's preference and the omitted eligible jobs to the real ordering.
    ordered : (Point → JobPool → JobPool) → Peer → Point → JobPool → Outstanding → JobPool
    ordered pick l pt jobs o = orderJobs (pick pt candidates ++ candidates) candidates
      where
      -- Use exactly the eligible candidates of this offer.
      candidates : JobPool
      candidates = eligible l pt jobs o

    -- Adding a different peer to a union cannot add the target lifetime.
    absent-if : ∀ {l old} b → l ≢ q → q ∉ old → q ∉ (if b then old else l ∷ old)
    absent-if true _ absent = absent
    absent-if false differ absent (here same) = differ (sym same)
    absent-if false differ absent (there mem) = absent mem

    -- Charging a different peer keeps the target lifetime out of every body request set.
    union-absent : ∀ l pt m → l ≢ q → q ∉ PointMap.findWithDefault [] p m →
      q ∉ PointMap.findWithDefault [] p (PointMap.insertWith (union _≟ᵖ_) pt (l ∷ []) m)
    union-absent l pt m differ absent with pt ≟ᴾ p
    ... | no _ = absent
    ... | yes refl with m p
    ...   | nothing = λ { (here same) → differ (sym same) ; (there ()) }
    ...   | just old = absent-if _ differ absent

    -- Charging a different peer keeps the target's byte balance.
    balance-other : ∀ l n m → l ≢ q →
      PeerMap.findWithDefault 0 q (PeerMap.insertWith _+_ l n m) ≡ PeerMap.findWithDefault 0 q m
    balance-other l n m differ with l ≟ᵖ q
    ... | yes same = ⊥-elim (differ same)
    ... | no _ = refl

    -- A body charge of a different peer keeps the target's frame.
    charged : ∀ l pt n o → l ≢ q → OutFrame o →
      OutFrame (record o
        { requestedEbPeers = PointMap.insertWith (union _≟ᵖ_) pt (l ∷ []) (requestedEbPeers o)
        ; requestedEbsPerPeer = PeerMap.insertWith (union _≟ᴾ_) l (pt ∷ []) (requestedEbsPerPeer o)
        ; requestedBytes = PeerMap.insertWith _+_ l n (requestedBytes o)
        })
    charged l pt n o differ (foc , eb , absent , bal) =
      foc , eb , union-absent l pt (requestedEbPeers o) differ absent ,
      trans (balance-other l n (requestedBytes o) differ) bal

    -- A closure charge of a different peer keeps the target's frame.
    closure-other : ∀ l pt jobs o → l ≢ q → OutFrame o → OutFrame (assignClosure l pt jobs o)
    closure-other l pt [] o differ fr = fr
    closure-other l pt (j ∷ js) o differ (foc , eb , absent , bal) =
      foc , eb , absent , trans (balance-other l _ (requestedBytes o) differ) bal

    -- One classified offer of a different peer keeps the target's frame.
    classify-other : ∀ l os fc pick initial entry rest o → l ≢ q → OutFrame o →
      OutFrame (offer-state (classify l os fc pick initial entry rest o))
    classify-other l os fc pick initial (pt , b , offered₀) rest o differ fr with focused o pt
    ... | false = fr
    ... | true with PointMap.lookup pt (ebState o) | offered₀
    ...   | nothing | _ = fr
    ...   | just noBody | closure = fr
    ...   | just (bodyAcquired _) | Offered.body _ = fr
    classify-other l os fc pick initial (pt , b , offered₀) rest o differ fr
      | true | just noBody | Offered.body n′
      with any (λ k → does (l ≟ᵖ k)) (PointMap.findWithDefault [] pt (requestedEbPeers o))
    ... | true = fr
    ... | false with b
    ...   | just b′ with cap l <ᵇ (balance l o + n′)
    ...     | true = fr
    ...     | false = charged l pt n′ o differ fr
    classify-other l os fc pick initial (pt , b , offered₀) rest o differ fr
      | true | just noBody | Offered.body n′ | false | nothing with fc pt
    ... | nothing = fr
    ... | just b′ with cap l <ᵇ (balance l o + n′)
    ...   | true = fr
    ...   | false = charged l pt n′ o differ fr
    classify-other l os fc pick initial (pt , b , offered₀) rest o differ fr
      | true | just noBody | bodyAndClosure n′
      with any (λ k → does (l ≟ᵖ k)) (PointMap.findWithDefault [] pt (requestedEbPeers o))
    ... | true = fr
    ... | false with b
    ...   | just b′ with cap l <ᵇ (balance l o + n′)
    ...     | true = fr
    ...     | false = charged l pt n′ o differ fr
    classify-other l os fc pick initial (pt , b , offered₀) rest o differ fr
      | true | just noBody | bodyAndClosure n′ | false | nothing with fc pt
    ... | nothing = fr
    ... | just b′ with cap l <ᵇ (balance l o + n′)
    ...   | true = fr
    ...   | false = charged l pt n′ o differ fr
    classify-other l os fc pick initial (pt , b , offered₀) rest o differ fr
      | true | just (bodyAcquired jobs) | closure
      with pickFitting (cap l) (balance l o) (ordered pick l pt jobs o)
    ... | selected , saturated with pick-stop-cases saturated
    ...   | inj₁ refl = closure-other l pt selected o differ fr
    ...   | inj₂ refl = closure-other l pt selected o differ fr
    classify-other l os fc pick initial (pt , b , offered₀) rest o differ fr
      | true | just (bodyAcquired jobs) | bodyAndClosure n′
      with pickFitting (cap l) (balance l o) (ordered pick l pt jobs o)
    ... | selected , saturated with pick-stop-cases saturated
    ...   | inj₁ refl = closure-other l pt selected o differ fr
    ...   | inj₂ refl = closure-other l pt selected o differ fr

    -- Walking a different peer's remaining offers keeps the target's frame.
    walk-other : ∀ l os fc pick initial rest o → l ≢ q → OutFrame o →
      OutFrame (proj₁ (walk l os fc pick initial rest o))

    -- The walk continuation keeps the frame established by the classified offer.
    continue-other : ∀ l os fc pick initial entry rest o after request drop saturated →
      l ≢ q → OutFrame after →
      OutFrame (proj₁ (walk-classified l os fc pick initial entry rest o
        (offer-step after request drop saturated)))
    continue-other l os fc pick initial entry rest o after request drop true differ fr = fr
    continue-other l os fc pick initial entry rest o after request drop false differ fr
      with walk l os fc pick initial rest after | walk-other l os fc pick initial rest after differ fr
    ... | final , rs , drops | kept = kept

    walk-other l os fc pick initial [] o differ fr = fr
    walk-other l os fc pick initial (entry ∷ rest) o differ fr =
      continue-other l os fc pick initial entry rest o
        (offer-state c) (offer-request c) (offer-drop c) (offer-stopped c) differ
        (classify-other l os fc pick initial entry rest o differ fr)
      where
      -- The checked classifier record has constructor η.
      c : OfferStep
      c = classify l os fc pick initial entry rest o

  -- Assigning a different peer's offers keeps the target's frame.
  assign-peer-other : ∀ l os fc pick o → l ≢ q → OutFrame o →
    OutFrame (proj₁ (assignPeer l os fc pick o))
  assign-peer-other l os fc pick o = walk-other l os fc pick o os o

  private
    -- Queue filtering distributes over appending another batch.
    filter-append : ∀ (f : Req → Bool) xs ys →
      filterᵇ f (xs ++ ys) ≡ filterᵇ f xs ++ filterᵇ f ys
    filter-append f [] ys = refl
    filter-append f (r ∷ rs) ys with f r
    ... | true = cong (r ∷_) (filter-append f rs ys)
    ... | false = filter-append f rs ys

    -- Requests minted for a different peer are not owned by the target.
    mint-other : ∀ l n reqs → l ≢ q → filterᵇ (owned q) (mint l n reqs) ≡ []
    mint-other l n [] differ = refl
    mint-other l n (Req₀.body pt size b ∷ rest) differ with q ≟ᵖ l
    ... | yes same = ⊥-elim (differ (sym same))
    ... | no _ = mint-other l (suc n) rest differ
    mint-other l n (txs pt jobs ∷ rest) differ with q ≟ᵖ l
    ... | yes same = ⊥-elim (differ (sym same))
    ... | no _ = mint-other l (suc n) rest differ

    -- A fresh request of the target after no earlier target request heads its subsequence.
    head-fresh : ∀ xs i pt k c → filterᵇ (owned q) xs ≡ [] →
      Head (req i q pt k c) (xs ++ req i q pt k c ∷ [])
    head-fresh xs i pt k c none
      rewrite filter-append (owned q) xs (req i q pt k c ∷ []) | none with q ≟ᵖ q
    ... | yes _ = [] , refl
    ... | no self = ⊥-elim (self refl)

    -- Appending a later batch keeps the head of the target's subsequence.
    head-after : ∀ {r xs} {T : List Req} → (Σ[ added ∈ List Req ] T ≡ xs ++ added) → Head r xs → Head r T
    head-after {r} {xs} (added , refl) (rest , first) =
      rest ++ filterᵇ (owned q) added ,
      trans (filter-append (owned q) xs added) (cong (_++ filterᵇ (owned q) added) first)

    -- Membership in a list headed by a different peer is membership in its tail.
    tail-member : ∀ {l ls} → q ∈ l ∷ ls → l ≢ q → q ∈ ls
    tail-member (here same) differ = ⊥-elim (differ (sym same))
    tail-member (there mem) _ = mem

    -- An absent target makes the duplicate-request test false.
    absent-any : ∀ xs → q ∉ xs → any (λ l → does (q ≟ᵖ l)) xs ≡ false
    absent-any [] _ = refl
    absent-any (x ∷ xs) absent with q ≟ᵖ x
    ... | yes same = ⊥-elim (absent (here same))
    ... | no _ = absent-any xs (λ mem → absent (there mem))

  -- The locked fold only appends to the unpublished batch.
  fold-extends : ∀ (fc : Point → Maybe ℕ) (pick : Point → JobPool → JobPool) (order : Peer → List Offer)
    ls s →
    Σ[ added ∈ List Req ] toPublish (assignAll fc pick order ls s) ≡ toPublish s ++ added
  fold-extends fc pick order [] s = [] , sym (++-identityʳ (toPublish s))
  fold-extends fc pick order (l ∷ ls) s
    with assignPeer l (orderOffers (order l) (lookup′ l (offers s))) fc pick (out s)
  ... | nxt , reqs , drops with fold-extends fc pick order ls (record s
      { out = nxt
      ; toPublish = toPublish s ++ mint l (nextId s) reqs
      ; dropsToPublish = dropsToPublish s ++ map (l ,_) drops
      ; live = mint l (nextId s) reqs ++ live s
      ; nextId = nextId s + length reqs
      })
  ...   | added , extended =
    mint l (nextId s) reqs ++ added , trans extended (++-assoc (toPublish s) (mint l (nextId s) reqs) added)

  -- At its own turn the target lifetime is charged exactly its singleton body.
  charge-shape : ∀ (fc : Point → Maybe ℕ) (pick : Point → JobPool → JobPool) (order : Peer → List Offer)
    s {b o size bound} → OutFrame (out s) →
    lookup′ q (offers s) ≡ (p , b , o) ∷ [] → OffersBody size o → size ≤ cap q →
    maybe′ just (fc p) b ≡ just bound →
    proj₁ (proj₂ (assignPeer q (orderOffers (order q) (lookup′ q (offers s))) fc pick (out s))) ≡
      Req₀.body p size bound ∷ []
  charge-shape fc pick order s {b} {o} {size} {bound} (foc , eb , absent , bal) stored ob fits usable
    = trans
      (cong (λ os → proj₁ (proj₂ (assignPeer q os fc pick (out s))))
        (trans (cong (orderOffers (order q)) stored) (resolve-singleton (p , b , o) (order q))))
      (singleton-charges-body q p b fc pick (out s) o size bound ob foc eb
        (absent-any (PointMap.findWithDefault [] p (requestedEbPeers (out s))) absent) usable
        (subst (λ n → n + size ≤ cap q) (sym bal) fits))

  -- The target's own turn charges its body, and the rest of the fold only appends.
  fold-own : ∀ (fc : Point → Maybe ℕ) (pick : Point → JobPool → JobPool) (order : Peer → List Offer)
    ls s {b o size bound} →
    OutFrame (out s) → filterᵇ (owned q) (toPublish s) ≡ [] →
    lookup′ q (offers s) ≡ (p , b , o) ∷ [] → OffersBody size o → size ≤ cap q →
    maybe′ just (fc p) b ≡ just bound →
    Σ[ r ∈ Req ] Head r (toPublish (assignAll fc pick order (q ∷ ls) s)) × (kind r ≡ Req₀.body p size bound)
  fold-own fc pick order ls s {b} {o} {size} {bound} fr none stored ob fits usable
    with assignPeer q (orderOffers (order q) (lookup′ q (offers s))) fc pick (out s)
       | charge-shape fc pick order s fr stored ob fits usable
  ... | nxt , reqs , drops | refl =
    req (nextId s) q p (Req₀.body p size bound) size ,
    head-after (fold-extends fc pick order ls (record s
      { out = nxt
      ; toPublish = toPublish s ++ mint q (nextId s) (Req₀.body p size bound ∷ [])
      ; dropsToPublish = dropsToPublish s ++ map (q ,_) drops
      ; live = mint q (nextId s) (Req₀.body p size bound ∷ []) ++ live s
      ; nextId = nextId s + length (Req₀.body p size bound ∷ [])
      }))
      (head-fresh (toPublish s) (nextId s) p (Req₀.body p size bound) size none) ,
    refl

  -- Folding over a registry that contains the target charges its body, first among its requests.
  fold-charges : ∀ (fc : Point → Maybe ℕ) (pick : Point → JobPool → JobPool) (order : Peer → List Offer)
    ls s {b o size bound} →
    q ∈ ls → OutFrame (out s) → filterᵇ (owned q) (toPublish s) ≡ [] →
    lookup′ q (offers s) ≡ (p , b , o) ∷ [] → OffersBody size o → size ≤ cap q →
    maybe′ just (fc p) b ≡ just bound →
    Σ[ r ∈ Req ] Head r (toPublish (assignAll fc pick order ls s)) × (kind r ≡ Req₀.body p size bound)
  fold-charges fc pick order (l ∷ ls) s {b} {o} {size} {bound} member fr none stored ob fits usable
    with l ≟ᵖ q
  ... | yes refl = fold-own fc pick order ls s fr none stored ob fits usable
  fold-charges fc pick order (l ∷ ls) s {b} {o} {size} {bound} member fr none stored ob fits usable
    | no differ
    with assignPeer l (orderOffers (order l) (lookup′ l (offers s))) fc pick (out s)
       | assign-peer-other l (orderOffers (order l) (lookup′ l (offers s))) fc pick (out s) differ fr
  ... | nxt , reqs , drops | kept =
    fold-charges fc pick order ls (record s
      { out = nxt
      ; toPublish = toPublish s ++ mint l (nextId s) reqs
      ; dropsToPublish = dropsToPublish s ++ map (l ,_) drops
      ; live = mint l (nextId s) reqs ++ live s
      ; nextId = nextId s + length reqs
      })
      (tail-member member differ) kept
      (trans (filter-append (owned q) (toPublish s) (mint l (nextId s) reqs))
        (trans (cong (_++ filterᵇ (owned q) (mint l (nextId s) reqs)) none) (mint-other l (nextId s) reqs differ)))
      stored ob fits usable

  private
    -- A stored singleton turns the effective bound into the bound read by the walk.
    bound-of : ∀ s fc {b o} → lookup′ q (offers s) ≡ (p , b , o) ∷ [] →
      maybe′ just (fc p) b ≡ effectiveBound p q s fc
    bound-of s fc stored rewrite stored with p ≟ᴾ p
    ... | yes _ = refl
    ... | no self = ⊥-elim (self refl)

    -- The defaulted lookup returns the stored singleton.
    stored-list : ∀ (m : PeerMap.Map Peer (List Offer)) {xs} → PeerMap.lookup q m ≡ just xs →
      lookup′ q m ≡ xs
    stored-list m eq with PeerMap.lookup q m | eq
    ... | just _ | refl = refl

  -- A checked locked decision from the standing state charges the target's body for the target point.
  decide-charges : ∀ {s fc pick order t} → Reachable s → Standing s →
    PointMap.lookup p (ebState (out s)) ≡ just noBody → toPublish s ≡ [] →
    Allowed p q s (decide fc pick order) → MachineStep s (decide fc pick order) t →
    Σ[ r ∈ Req ] Σ[ size ∈ ℕ ] Σ[ bound ∈ ℕ ]
      Head r (toPublish t) × (kind r ≡ Req₀.body p size bound) × (bodySize p ≤ bound)
  decide-charges {s} {fc} {pick} {order} (_ , run) sd missing unpublished ((bound , effective , covers) , _) eq
    with offered sd
  ... | b , o , size , stored , ob , fits
    with fold-charges fc pick order (registry s) (record s { deciding = false })
      (registered′ sd) (focused′ sd , missing , unrequested sd ,
        trans (proj₁ (conserved run) q) (zero-charges q (live s) (no-live′ sd)))
      (cong (filterᵇ (owned q)) unpublished) (stored-list (offers s) stored) ob fits
      (trans (bound-of s fc (stored-list (offers s) stored)) effective)
  ...   | r , first , shape =
    r , size , bound , subst (λ u → Head r (toPublish u)) (success (deciding s) eq) first , shape , covers
