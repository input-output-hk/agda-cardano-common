{-# OPTIONS --guardedness #-}

open import Data.Bool using (Bool)
open import Data.Nat using (ℕ)
open import Relation.Binary using (DecidableEquality)

module Cardano_network.LeiosFetchKernel.Decision.Machine
  (Peer Point : Set)
  (_≟ᵖ_ : DecidableEquality Peer)
  (_≟ᴾ_ : DecidableEquality Point)
  (slotOf : Point → ℕ)
  (cap : Peer → ℕ)
  (depth : ℕ)
  (wellFormed : Point → Bool)
  (bodySize : Point → ℕ)
  where

open import Data.Bool using (false; true; not; _∧_; _∨_; if_then_else_)
open import Data.Bool.ListAction using (any)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; _++_; all; concatMap; filterᵇ; findᵇ; foldl; length; map; sum)
import Data.Maybe as Maybe
open Maybe using (Maybe; nothing; just; maybe′)
import Data.Nat as Nat
open Nat using (suc; _+_; _⊔_; _<ᵇ_; _≤ᵇ_; _≡ᵇ_)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)
open import Relation.Nullary using (does)

import Cardano_network.LeiosFetchKernel.Decision.Outstanding as Accounting
import Cardano_network.mini-protocols.node2node.LeiosNotifyPipeLookahead.OperationalTree as OperationalTree

-- Use the same definitions for the generic machine and concrete runs.
module Kernel
  (Peer Point : Set)
  (_≟ᵖ_ : DecidableEquality Peer)
  (_≟ᴾ_ : DecidableEquality Point)
  (slotOf : Point → ℕ)
  (cap : Peer → ℕ)
  (depth : ℕ)
  (wellFormed : Point → Bool)
  (bodySize : Point → ℕ)
  where

  open Accounting Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap public
  open PeerMap using (Map)

  -- The list representation of a point-indexed peer offer.
  -- Haskell: PeerOffer LF/Decision.hs:178-189; lfpOfferings LF/Kernel.hs:306-310
  Offer : Set
  Offer = Point × Maybe ℕ × Offered

  -- Each assigned request has its own ghost identity and declared charge.
  -- Haskell: LeiosFetchRequest LF/Decision.hs:97-124; assignBody LF/Decision.hs:1025-1026; assignClosure LF/Decision.hs:1111-1120
  record Req : Set where
    constructor req
    field
      rid : ℕ
      owner : Peer
      pt : Point
      kind : Req₀
      charge : ℕ

  open Req public

  -- The machine state records a decision batch, per-client FIFO stages, and ghost charges.
  record St : Set where
    constructor st
    field
      out : Outstanding
      registry : List Peer
      holders : Map Peer ℕ
      offers : Map Peer (List Offer)
      offerPrunedSlot : ℕ
      pendingSweep : Maybe ℕ
      ready : Bool
      deciding : Bool
      toPublish : List Req
      dropsToPublish : List (Peer × (Point × Drop))
      queue held inflight arrived writing : Map Peer (List Req)
      written : Map Peer (Req × JobPool)
      clientUp : Map Peer Bool
      failing : Map Peer Bool
      live released : List Req
      nextId : ℕ

  open St public

  -- The scheduler observes each operation with its peer, point, or decision inputs.
  data Act : Set where
    register release exitLater stopClient pop send reply fail : Peer → Act
    offer : Peer → Point → Maybe ℕ → Offered → Act
    focus unfocus : Point → Act
    prune : ℕ → Act
    sweepOffers wake : Act
    decide : (fc : Point → Maybe ℕ) →
             (pick : Point → JobPool → List (JobId × Job)) →
             (order : Peer → List Offer) → Act
    publish : Act
    processBody processTxs : Peer → Point → Bool → Act
    writeDone settleBody settleExtra settleTxs : Peer → Point → Act
    writeDoneWithJobs : Peer → Point → JobPool → Act

  -- Initially there are no lifetimes, tracked EBs, pending actions, or charges.
  -- Haskell: emptyLeiosOutstanding LF/Decision.hs:293-309
  s₀ : St
  s₀ = record
    { out = outstanding PointMap.empty (λ _ → false) 0 PointMap.empty
                        PeerMap.empty PeerMap.empty PeerMap.empty
    ; registry = []
    ; holders = PeerMap.empty
    ; offers = PeerMap.empty
    ; offerPrunedSlot = 0
    ; pendingSweep = nothing
    ; ready = false
    ; deciding = false
    ; toPublish = []
    ; dropsToPublish = []
    ; queue = PeerMap.empty
    ; held = PeerMap.empty
    ; inflight = PeerMap.empty
    ; arrived = PeerMap.empty
    ; writing = PeerMap.empty
    ; written = PeerMap.empty
    ; clientUp = PeerMap.empty
    ; failing = PeerMap.empty
    ; live = []
    ; released = []
    ; nextId = 0
    }

  -- Absent FIFO entries represent an empty list.
  -- Haskell: nextLeiosFetchJob LF/Client/Replies.hs:253-258
  lookup′ : ∀ {A : Set} → Peer → Map Peer (List A) → List A
  lookup′ = PeerMap.findWithDefault []

  private
    -- Test whether a list has any entries.
    nonEmpty : ∀ {A : Set} → List A → Bool
    nonEmpty [] = false
    nonEmpty (_ ∷ _) = true

    -- Test lifetime membership in the registry.
    -- Haskell: withLeiosFetchPeer/register LF/Kernel.hs:273-284
    registered : Peer → St → Bool
    registered l s = any (λ other → does (l ≟ᵖ other)) (registry s)

    -- Count bracket holders, including those still active after unregistering.
    -- Haskell: withLeiosFetchPeer LF/Kernel.hs:241-261,273-294
    holderCount : Peer → St → ℕ
    holderCount l s = PeerMap.findWithDefault 0 l (holders s)

    -- Read the client's own running flag.
    -- Haskell: leiosFetchClientPeerPipelined/go2 LF/Client.hs:109-113
    running : Peer → St → Bool
    running l s = PeerMap.findWithDefault false l (clientUp s)

    -- A failed callback awaits teardown before the client can make progress.
    -- Haskell: processLeiosBlock LF/Client/Replies.hs:337-353; processLeiosBlockTxs/invalidReply LF/Client/Replies.hs:692-696
    mustFail : Peer → St → Bool
    mustFail l s = PeerMap.findWithDefault false l (failing s)

    -- Append one element at the tail of a lifetime's FIFO.
    -- Haskell: leiosFetchDecisionLoop LF/Kernel.hs:601-603; send LF/Client.hs:132-137
    enqueue : ∀ {A : Set} → Peer → A → Map Peer (List A) → Map Peer (List A)
    enqueue l x = PeerMap.insertWith (λ new old → old ++ new) l (x ∷ [])

    -- Remove registration and cancel all current charges for the lifetime.
    -- Haskell: withLeiosFetchPeer/unregister LF/Kernel.hs:290-294
    unregister : Peer → St → St
    unregister l s = record s
      { out = removePeerFromOutstanding l (out s)
      ; registry = filterᵇ (λ other → not (does (l ≟ᵖ other))) (registry s)
      ; offers = PeerMap.delete l (offers s)
      ; live = filterᵇ (λ r → not (owned r)) (live s)
      ; released = filterᵇ owned (live s) ++ released s
      }
      where
      -- Test the owner of a ghost request against the released lifetime.
      owned : Req → Bool
      owned r = does (l ≟ᵖ owner r)

    -- Finish one bracket, cancelling on the first exit and signalling on every exit.
    -- Haskell: withLeiosFetchPeer/unregister LF/Kernel.hs:261,290-294
    exitBracket : Peer → St → St
    exitBracket l s with holderCount l s
    -- The client can still unwind after release consumed the last recorded holder.
    ... | 0 = record s { ready = true }
    ... | suc n = record (if registered l s then unregister l s else s)
      { holders = PeerMap.insert l n (holders s)
      ; ready = true
      }

    -- Merge halves using the newer advertised size when both announce a body.
    -- Haskell: OfferedHalves.(<>) LF/Decision.hs:164-176
    mergeHalves : Offered → Offered → Offered
    mergeHalves (Offered.body n) (Offered.body _) = Offered.body n
    mergeHalves (Offered.body n) closure = bodyAndClosure n
    mergeHalves (Offered.body n) (bodyAndClosure _) = bodyAndClosure n
    mergeHalves closure (Offered.body n) = bodyAndClosure n
    mergeHalves closure other = other
    mergeHalves (bodyAndClosure n) _ = bodyAndClosure n

    -- Use the newer bound if present, inheriting the older bound otherwise.
    -- Haskell: PeerOffer.(<>) LF/Decision.hs:219-227
    mergeBound : Maybe ℕ → Maybe ℕ → Maybe ℕ
    mergeBound nothing old = old
    mergeBound (just n) _ = just n

    -- Insert or merge the single stored offer for this point.
    -- Haskell: recordLeiosOffer LF/Kernel.hs:306-311; PeerOffer.(<>) LF/Decision.hs:222-227
    mergeOffer : Offer → List Offer → List Offer
    mergeOffer new [] = new ∷ []
    mergeOffer (p , b , o) ((q , b′ , o′) ∷ rest) with does (p ≟ᴾ q)
    ... | true = (p , mergeBound b b′ , mergeHalves o o′) ∷ rest
    ... | false = (q , b′ , o′) ∷ mergeOffer (p , b , o) rest

    -- Resolve each point to its stored offer and use it at most once.
    -- Haskell: fetchPriorityTiers LF/Decision.hs:851-880; assignPeer LF/Decision.hs:895-924
    orderOffers : List Offer → List Offer → List Offer
    orderOffers [] remaining = remaining
    orderOffers ((p , _) ∷ choices) remaining with findᵇ (λ entry → does (p ≟ᴾ proj₁ entry)) remaining
    ... | nothing = orderOffers choices remaining
    ... | just entry = entry ∷ orderOffers choices
        (filterᵇ (λ other → not (does (p ≟ᴾ proj₁ other))) remaining)

    -- Interpret a drop against the offer present at publication time.
    -- Haskell: pruneOffers LF/Decision.hs:207-217
    pruneOfferAt : Point → Drop → List Offer → List Offer
    pruneOfferAt p drop [] = []
    pruneOfferAt p drop ((q , bound , offered) ∷ rest) with does (p ≟ᴾ q) | drop | offered
    ... | false | _ | _ = (q , bound , offered) ∷ pruneOfferAt p drop rest
    ... | true | pruneOffer | _ = rest
    ... | true | pruneOfferedBody | Offered.body _ = rest
    ... | true | pruneOfferedBody | closure = (q , bound , closure) ∷ rest
    ... | true | pruneOfferedBody | bodyAndClosure _ = (q , bound , closure) ∷ rest

    -- Apply one saved drop to the current offers of its original lifetime.
    -- Haskell: leiosFetchDecisionLoop LF/Kernel.hs:590-594
    applyDrop : Map Peer (List Offer) → Peer × (Point × Drop) → Map Peer (List Offer)
    applyDrop table (l , p , drop) = PeerMap.alter (Maybe.map (pruneOfferAt p drop)) l table

    -- Number and annotate the requests that assignPeer has charged.
    -- Haskell: assignBody LF/Decision.hs:1021-1037; batchTxsRequests LF/Decision.hs:1157-1178
    mint : Peer → ℕ → List Req₀ → List Req
    mint l n [] = []
    mint l n (r@(Req₀.body p size _) ∷ rest) = req n l p r size ∷ mint l (suc n) rest
    mint l n (r@(txs p jobs) ∷ rest) =
      req n l p r (sum (map (λ jobEntry → bytes (proj₂ jobEntry)) jobs)) ∷ mint l (suc n) rest

    -- Fold the locked iteration over the registry and remember its output for publication.
    -- Haskell: leiosFetchDecisionLoop LF/Kernel.hs:540-589; leiosFetchLogicIteration LF/Decision.hs:810-832
    assignAll : (Point → Maybe ℕ) → (Point → JobPool → JobPool) →
                (Peer → List Offer) → List Peer → St → St
    assignAll fc pick order [] s = s
    assignAll fc pick order (l ∷ ls) s
      with assignPeer l (orderOffers (order l) (lookup′ l (offers s))) fc pick (out s)
    ... | next , reqs , drops =
      let fresh = mint l (nextId s) reqs
      in assignAll fc pick order ls (record s
           { out = next
           ; toPublish = toPublish s ++ fresh
           ; dropsToPublish = dropsToPublish s ++ map (l ,_) drops
           ; live = fresh ++ live s
           ; nextId = nextId s + length reqs
           })

    -- An entered callback occupies the receiver until its disposition or settle finishes.
    -- Haskell: processLeiosBlock LF/Client/Replies.hs:337-348; processLeiosBlockTxs LF/Client/Replies.hs:659-675
    busy : Peer → St → Bool
    busy l s = nonEmpty (lookup′ l (arrived s)) ∨ nonEmpty (lookup′ l (writing s)) ∨
               PeerMap.member l (written s)

    -- Count all sent requests whose receiver has yet to return.
    -- Haskell: leiosFetchClientPeerPipelined/go1/go2 LF/Client.hs:94-125
    pipeUsage : Peer → St → ℕ
    pipeUsage l s = length (lookup′ l (inflight s)) + (if busy l s then 1 else 0)

    -- Release a processed live request, including one with no remaining balance entry.
    -- Haskell: refundEbRequest/refundTxRequest LF/Decision.hs:649-677
    retire : Peer → Req → List Req → Outstanding → St → St
    retire l r rest next s = record s
      { out = next
      ; arrived = PeerMap.insert l rest (arrived s)
      ; ready = true
      ; live = filterᵇ (λ other → not (sameId other)) (live s)
      ; released = if any sameId (live s)
                   then r ∷ released s else released s
      }
      where
      -- Identify the processed request in the live list.
      sameId : Req → Bool
      sameId other = rid r ≡ᵇ rid other

    -- The failed callback must throw before this peer starts another operation.
    -- Haskell: processLeiosBlock LF/Client/Replies.hs:337-341,349-353; invalidReply LF/Client/Replies.hs:692-696
    markFailure : Peer → St → St
    markFailure l s = record s { failing = PeerMap.insert l true (failing s) }

    -- A body with a mismatched declared size throws after the normal disposition.
    -- Haskell: processLeiosBlock LF/Client/Replies.hs:349-353
    finishBody : Peer → Req → St → St
    finishBody l r s = if bodySize (pt r) ≡ᵇ charge r then s else markFailure l s

    -- Apply the body disposition after its refund in the same step.
    -- The false disposition is shared by encoded-body-size and declared-closure-size rejection.
    -- Haskell: processLeiosBlock LF/Client/Replies.hs:314-353; checkedEb LF/Client/Replies.hs:366-376
    bodyDisposition : Peer → Req → Bool → St → St
    bodyDisposition l r false s =
      markFailure l (record s { out = acquireEbBody (pt r) [] (out s) })
    bodyDisposition l r true s with PointMap.lookup (pt r) (ebState (out s))
    ... | just noBody = record s { writing = enqueue l r (writing s) }
    ... | just (bodyAcquired _) = finishBody l r s
    ... | nothing = finishBody l r s

    -- Check the requested point, well-formedness and scalar body bound before refunding.
    -- Haskell: processLeiosBlock LF/Client/Replies.hs:304-336,362-376
    processBodyAt : Peer → Point → Bool → List Req → St → Maybe St
    processBodyAt l p ok (r ∷ rest) s with kind r
    ... | Req₀.body point size bound =
      if does (p ≟ᴾ point) ∧ wellFormed point ∧
         (if ok then bodySize point ≤ᵇ bound else not (bodySize point ≤ᵇ bound))
      then just (bodyDisposition l r ok (retire l r rest (refundEbRequest l point size (out s)) s))
      else nothing
    ... | txs _ _ = nothing
    processBodyAt l p ok [] s = nothing

    -- Check whether any requested job ID remains in the refunded snapshot.
    -- Haskell: processLeiosBlockTxs LF/Client/Replies.hs:641-658; restrictToPending LF/Jobs.hs:169-174
    hasPendingJob : Point → JobPool → Outstanding → Bool
    hasPendingJob p jobs snapshot with PointMap.lookup p (ebState snapshot)
    ... | just (bodyAcquired pending) =
      any (λ requested → any (λ j → proj₁ requested ≡ᵇ proj₁ j) pending) jobs
    ... | _ = false

    -- Refund a tx reply before either starting its write or recording a commitment failure.
    -- Haskell: processLeiosBlockTxs LF/Client/Replies.hs:641-664,685-696
    processTxsAt : Peer → Point → Bool → List Req → St → Maybe St
    processTxsAt l p ok (r ∷ rest) s with kind r
    ... | txs point jobs =
      let refunded = refundTxRequest l (charge r) (out s)
          next = retire l r rest refunded s
      in if does (p ≟ᴾ point) ∧ (ok ∨ hasPendingJob point jobs refunded)
         then just (if ok then record next { writing = enqueue l r (writing next) }
                          else markFailure l next)
         else nothing
    ... | Req₀.body _ _ _ = nothing
    processTxsAt l p ok [] s = nothing

    -- Record the completed write and the remaining job pool supplied by a body write.
    -- Haskell: processLeiosBlock LF/Client/Replies.hs:343-348; processLeiosBlockTxs LF/Client/Replies.hs:659-675
    finishWrite : Peer → Req → List Req → JobPool → St → St
    finishWrite l r rest jobs s = record s
      { writing = PeerMap.insert l rest (writing s)
      ; written = PeerMap.insert l (r , jobs) (written s)
      }

    -- Test uniqueness of IDs or offsets in a projected list.
    distinct : List ℕ → Bool
    distinct [] = true
    distinct (n ∷ ns) = not (any (λ other → n ≡ᵇ other) ns) ∧ distinct ns

    -- Check the keyed, disjoint job shape of the abstract pool.
    -- Haskell: newLeiosJobPool LF/Decision.hs:350-356; mkJobPool LF/Jobs.hs:111-158
    validPool : JobPool → Bool
    validPool jobs =
      distinct (map proj₁ jobs) ∧
      all (λ j → nonEmpty (offsets (proj₂ j))) jobs ∧
      distinct (concatMap (λ j → offsets (proj₂ j)) jobs)

    -- Test whether a completed request is the body of the named point.
    isBodyAt : Point → Req → Bool
    isBodyAt p r with kind r
    ... | Req₀.body point _ _ = does (p ≟ᴾ point)
    ... | txs _ _ = false

    -- Distinguish a first body settlement from an extra or evicted write.
    -- Haskell: settleBody LF/Client/Replies.hs:411-419
    needsBody : Point → St → Bool
    needsBody p s with PointMap.lookup p (ebState (out s))
    ... | just noBody = true
    ... | _ = false

    -- Finishing the callback clears its written token and signals the decision loop.
    -- Haskell: settleBody/settleTxs LF/Client/Replies.hs:443,727
    finishSettle : Peer → St → St
    finishSettle l s = record s { written = PeerMap.delete l (written s) ; ready = true }

  -- Dispatch each observable action at the corresponding lock or client boundary.
  step : St → Act → Maybe St
  -- Haskell: withLeiosFetchPeer/register LF/Kernel.hs:265-284
  step s (register l) =
    if registered l s then
      just (record s { holders = PeerMap.insert l (suc (holderCount l s)) (holders s) })
    else if PeerMap.member l (clientUp s) then nothing
    else just (record s { registry = registry s ++ (l ∷ [])
                        ; holders = PeerMap.insert l 1 (holders s)
                        ; clientUp = PeerMap.insert l true (clientUp s) })
  -- Haskell: withLeiosFetchPeer/unregister LF/Kernel.hs:290-294
  step s (release l) =
    if registered l s ∧ (0 <ᵇ holderCount l s) then just (exitBracket l s) else nothing
  -- Haskell: withLeiosFetchPeer/unregister LF/Kernel.hs:290-294
  step s (exitLater l) =
    if not (registered l s) ∧ (0 <ᵇ holderCount l s) then just (exitBracket l s) else nothing
  -- Enter the drain; a subsequent bracket exit signals via release or exitLater.
  -- Haskell: awaitTerminate LF/Client/Replies.hs:233-240; go2/drainThePipe LF/Client.hs:109-112,154-168
  step s (stopClient l) =
    if running l s ∧ not (nonEmpty (lookup′ l (held s))) ∧ not (mustFail l s)
    then just (record s { clientUp = PeerMap.insert l false (clientUp s)
                        ; inflight = PeerMap.delete l (inflight s) })
    else nothing
  -- Haskell: recordLeiosOffer LF/Kernel.hs:299-357
  step s (offer l p b o) =
    if PeerMap.member l (clientUp s) then
      just (record s
        { ready = true
        ; offers = if registered l s ∧ not (slotOf p <ᵇ offerPrunedSlot s)
                   then PeerMap.insertWith (λ _ old → mergeOffer (p , b , o) old)
                          l ((p , b , o) ∷ []) (offers s)
                   else offers s
        })
    else nothing
  -- Haskell: onNewLeiosAnnouncement LF/Kernel.hs:486-512; leiosFetchCertificateFocuser LF/Kernel.hs:629-641
  step s (focus p) =
    just (record s { ready = true ; out = if slotOf p <ᵇ prunedSlot (out s) then out s
      else record (out s)
        { ebState = PointMap.insertWith (λ _ old → old) p noBody (ebState (out s))
        ; focused = λ q → does (p ≟ᴾ q) ∨ focused (out s) q
        } })
  -- Haskell: leiosFetchCertificateFocuser LF/Kernel.hs:629-641; focusElection LF/Decision.hs:545-550
  step s (unfocus p) =
    just (record s { ready = true ; out = record (out s)
      { focused = λ q → not (does (p ≟ᴾ q)) ∧ focused (out s) q } })
  -- Haskell: pruneLeiosFetchToImmTip LF/Kernel.hs:655-657
  step s (prune n) with pendingSweep s
  ... | nothing = just (record s { out = pruneOutstandingToImmTip n (out s) ; pendingSweep = just n })
  ... | just _ = nothing
  -- Haskell: pruneLeiosFetchToImmTip LF/Kernel.hs:658-667
  step s sweepOffers with pendingSweep s
  ... | nothing = nothing
  ... | just n =
    just (record s
      { offerPrunedSlot = offerPrunedSlot s ⊔ n
      ; pendingSweep = nothing
      ; offers = λ l → Maybe.map (filterᵇ (λ entry → not (slotOf (proj₁ entry) <ᵇ n))) (offers s l)
      })
  -- Haskell: leiosFetchDecisionLoop LF/Kernel.hs:537-539
  step s wake =
    if ready s ∧ not (deciding s) ∧ not (nonEmpty (toPublish s)) ∧ not (nonEmpty (dropsToPublish s))
    then just (record s { ready = false ; deciding = true })
    else nothing
  -- Haskell: leiosFetchDecisionLoop LF/Kernel.hs:540-589; leiosFetchLogicIteration LF/Decision.hs:783-1178
  step s (decide fc pick order) =
    if deciding s
    then just (assignAll fc pick order (registry s) (record s { deciding = false }))
    else nothing
  -- Haskell: leiosFetchDecisionLoop LF/Kernel.hs:590-611; pruneOffers LF/Decision.hs:207-217
  step s publish =
    if nonEmpty (toPublish s) ∨ nonEmpty (dropsToPublish s)
    then just (record s
      { queue = foldl (λ table r → enqueue (owner r) r table) (queue s) (toPublish s)
      ; offers = foldl applyDrop (offers s) (dropsToPublish s)
      ; toPublish = []
      ; dropsToPublish = []
      })
    else nothing
  -- Haskell: leiosFetchClientPeerPipelined/go2 LF/Client.hs:76-125; nextLeiosFetchJob LF/Client/Replies.hs:242-280
  step s (pop l) with running l s ∧ not (mustFail l s) | lookup′ l (held s) | lookup′ l (queue s)
  ... | true | [] | r ∷ rest =
    just (record s { queue = PeerMap.insert l rest (queue s)
                   ; held = PeerMap.insert l (r ∷ []) (held s) })
  ... | _ | _ | _ = nothing
  -- Haskell: leiosFetchClientPeerPipelined/go2/send LF/Client.hs:104-137
  step s (send l) with running l s ∧ not (mustFail l s) ∧ (pipeUsage l s <ᵇ (1 ⊔ depth))
                     | lookup′ l (held s)
  ... | true | r ∷ [] =
    just (record s { held = PeerMap.delete l (held s)
                   ; inflight = enqueue l r (inflight s) })
  ... | _ | _ = nothing
  -- Haskell: leiosFetchClientPeerPipelined/receiver/handler LF/Client.hs:139-158; nextLeiosFetchJob/toJob LF/Client/Replies.hs:260-280
  step s (reply l) with running l s ∧ not (mustFail l s) ∧ not (busy l s) | lookup′ l (inflight s)
  ... | true | r ∷ rest =
    just (record s { inflight = PeerMap.insert l rest (inflight s)
                   ; arrived = enqueue l r (arrived s) })
  ... | _ | _ = nothing
  -- Haskell: processLeiosBlock LF/Client/Replies.hs:296-376
  step s (processBody l p ok) = processBodyAt l p ok (lookup′ l (arrived s)) s
  -- Haskell: processLeiosBlockTxs LF/Client/Replies.hs:612-696
  step s (processTxs l p ok) = processTxsAt l p ok (lookup′ l (arrived s)) s
  -- Haskell: processLeiosBlock LF/Client/Replies.hs:305-308,337-353; invalidReply LF/Client/Replies.hs:692-696; withLeiosFetchPeer LF/Kernel.hs:261,290-294
  -- Routing decode failures through fail is a fidelity limit because LF/Client/Replies.hs:314-322,366-373 records a rejected body before throwing.
  step s (fail l) =
    if running l s ∨ busy l s ∨ mustFail l s
    then just (record (exitBracket l s)
      { clientUp = PeerMap.insert l false (clientUp s)
      ; held = PeerMap.delete l (held s)
      ; inflight = PeerMap.delete l (inflight s)
      ; arrived = PeerMap.delete l (arrived s)
      ; writing = PeerMap.delete l (writing s)
      ; written = PeerMap.delete l (written s)
      ; failing = PeerMap.delete l (failing s)
      })
    else nothing
  -- Haskell: writeBodyWithLocalTxs LF/Client/Replies.hs:509-528; processLeiosBlockTxs LF/Client/Replies.hs:659-675
  step s (writeDone l p) with lookup′ l (writing s)
  ... | r ∷ rest = if does (p ≟ᴾ pt r) then just (finishWrite l r rest [] s) else nothing
  ... | [] = nothing
  -- Haskell: writeBodyWithLocalTxs/settleBody LF/Client/Replies.hs:343-348,410-432,509-528
  step s (writeDoneWithJobs l p jobs) with lookup′ l (writing s)
  ... | r ∷ rest =
    if isBodyAt p r ∧ nonEmpty jobs ∧ validPool jobs
    then just (finishWrite l r rest jobs s) else nothing
  ... | [] = nothing
  -- Haskell: settleBody LF/Client/Replies.hs:410-432,443; processLeiosBlock LF/Client/Replies.hs:349-353
  step s (settleBody l p) with PeerMap.lookup l (written s)
  ... | just (r , jobs) =
    if isBodyAt p r ∧ needsBody p s
    then just (finishBody l r (finishSettle l (record s { out = acquireEbBody p jobs (out s) })))
    else nothing
  ... | nothing = nothing
  -- Haskell: settleBody LF/Client/Replies.hs:410-414,443; processLeiosBlock LF/Client/Replies.hs:349-353
  step s (settleExtra l p) with PeerMap.lookup l (written s)
  ... | just (r , _) =
    if isBodyAt p r ∧ not (needsBody p s) then just (finishBody l r (finishSettle l s)) else nothing
  ... | nothing = nothing
  -- Haskell: settleTxs LF/Client/Replies.hs:711-727
  step s (settleTxs l p) with Maybe.map (λ entry → kind (proj₁ entry)) (PeerMap.lookup l (written s))
  ... | just (txs point jobs) =
    if does (p ≟ᴾ point)
    then just (finishSettle l (record s { out = completeTxRequest l point (map proj₁ jobs) (out s) }))
    else nothing
  ... | _ = nothing

  private
    -- Pair a candidate target with the equation identifying it as the step result.
    visible-result : ∀ {s a} (target : Maybe St) → step s a ≡ target →
      Maybe (Σ[ t ∈ St ] step s a ≡ just t)
    visible-result nothing _ = nothing
    visible-result (just t) eq = just (t , eq)

    -- Forgetting the step equation recovers the original candidate.
    visible-result-target : ∀ {s a} (target : Maybe St) (eq : step s a ≡ target) →
      Maybe.map proj₁ (visible-result {s} {a} target eq) ≡ target
    visible-result-target nothing _ = refl
    visible-result-target (just _) _ = refl

    -- A successful application of step gives the target and its transition proof.
    visible : (s : St) (a : Act) → Maybe (Σ[ t ∈ St ] step s a ≡ just t)
    visible s a = visible-result {s} {a} (step s a) refl

    -- Every successful step appears in the visible offer map.
    visible-complete : ∀ {s a t} → step s a ≡ just t →
      Maybe.map proj₁ (visible s a) ≡ just t
    visible-complete {s} {a} eq =
      trans (visible-result-target {s} {a} (step s a) refl) eq

    -- There are no scheduler choices apart from the visible actions.
    hidden : (s : St) → ⊥ → Maybe (Σ[ t ∈ St ] ⊥)
    hidden s ()

    -- Completeness for hidden moves follows from their empty relation.
    hidden-complete : ∀ {s t} → ⊥ → Σ[ c ∈ ⊥ ] Maybe.map proj₁ (hidden s c) ≡ just t
    hidden-complete ()

  -- Compile enabled actions into operation-labelled process-tree transitions.
  module Inst =
    OperationalTree St Act ⊥ ⊥ (λ s a t → step s a ≡ just t) (λ _ _ → ⊥)
      visible hidden
      (λ {s a t} → visible-complete {s} {a} {t})
      (λ {s t} → hidden-complete {s} {t})
      (λ _ → nothing) (λ _ → refl) (λ _ → refl)

  open Inst public using (Run; stop; internal; visibleStep; run-intro; run-elim)

  -- Start the decision kernel at the supplied state.
  Sys : St → Inst.Proc
  Sys = Inst.tree

  -- Observe an action as the compiler's operation event.
  event : Act → Inst.LTS.Event
  event = Inst.event

  -- The compiler's termination-free trace relation.
  module Traces = Inst.Traces

  -- Only the first body settlement emits AcquiredEb for this point.
  AcqEb : Point → Act → Set
  AcqEb p a = Σ[ l ∈ Peer ] a ≡ settleBody l p

-- MODEL-LEVEL: Small computation witnesses use a three-byte EB, five-byte cap and one-entry pipeline.
module Example where
  open Kernel ℕ ℕ Nat._≟_ Nat._≟_ (λ n → n) (λ _ → 5) 1 (λ _ → true) (λ _ → 3) public

  private
    -- The peer offers a three-byte body with a known bound of nine.
    offer7 : Act
    offer7 = offer 0 7 (just 9) (Offered.body 3)

    -- Preserve job order and rank the single offered point.
    decide7 : Act
    decide7 = decide (λ _ → nothing) (λ _ jobs → jobs)
                     (λ _ → (7 , just 9 , Offered.body 3) ∷ [])

    -- Read the computed state, with successful transitions checked separately in the runs.
    advance : St → Act → St
    advance s a = maybe′ (λ t → t) s (step s a)

    -- Register lifetime zero.
    registered0 : St
    registered0 = advance s₀ (register 0)

    -- Release lifetime zero through another holder's bracket exit.
    released0 : St
    released0 = advance registered0 (release 0)

    -- Consume the release signal before the client fails.
    wokenAfterRelease : St
    wokenAfterRelease = advance released0 wake

    -- The client exits after its lifetime is already unregistered.
    failedAfterRelease : St
    failedAfterRelease = advance wokenAfterRelease (fail 0)

    -- Check that all four transitions in the regression trace are enabled.
    fail-after-release-run :
      Run s₀ (register 0 ∷ release 0 ∷ wake ∷ fail 0 ∷ []) failedAfterRelease
    fail-after-release-run =
      visibleStep {t = registered0} refl $
      visibleStep {t = released0} refl $
      visibleStep {t = wokenAfterRelease} refl $
      visibleStep {t = failedAfterRelease} refl stop

    -- Track and focus point seven.
    focused7 : St
    focused7 = advance registered0 (focus 7)

    -- Consume the focus signal before taking the decision snapshot.
    woken7 : St
    woken7 = advance focused7 wake

    -- Record lifetime zero's offer while the decision is waiting for the lock.
    offered7 : St
    offered7 = advance woken7 offer7

  -- Unwinding the client bracket raises a fresh signal after the release was consumed.
  fail-after-release-signals : ready failedAfterRelease ≡ true
  fail-after-release-signals = refl

  -- Register, focus, wake and offer before the locked assignment.
  wc : List Act
  wc = register 0 ∷ focus 7 ∷ wake ∷ offer7 ∷ decide7 ∷ []

  -- The charged request is live and has yet to be published.
  tc : St
  tc = advance offered7 decide7

  -- Exhibit a run reaching a charged request before publication.
  charge-run : Run s₀ wc tc
  charge-run =
    visibleStep {t = registered0} refl $
    visibleStep {t = focused7} refl $
    visibleStep {t = woken7} refl $
    visibleStep {t = offered7} refl $
    visibleStep {t = tc} refl stop

  -- The accounting balance equals the offered body's three-byte charge.
  charge-balance : balance 0 (out tc) ≡ 3
  charge-balance = refl

  private
    -- The signal raised by the offer remains pending after the locked decision.
    charge-ready : ready tc ≡ true
    charge-ready = refl

  -- The freshly minted ID zero accounts for that charge.
  charge-live : live tc ≡ (req 0 0 7 (Req₀.body 7 3 9) 3 ∷ [])
  charge-live = refl

  private
    -- Extend the charged prefix through publication, reply processing and durable settlement.
    happy-tail : List Act
    happy-tail =
      publish ∷ pop 0 ∷ send 0 ∷ reply 0 ∷ processBody 0 7 true ∷
      writeDone 0 7 ∷ settleBody 0 7 ∷ []

    -- Append the batch to the client queue.
    published : St
    published = advance tc publish

    -- Move the queue head to the sender's held slot.
    popped : St
    popped = advance published (pop 0)

    -- Send the held request.
    sent : St
    sent = advance popped (send 0)

    -- Begin handling the FIFO reply.
    replied : St
    replied = advance sent (reply 0)

    -- Refund the charge and start writing the accepted body.
    processed : St
    processed = advance replied (processBody 0 7 true)

    -- Record the returned write before settling the body.
    written7 : St
    written7 = advance processed (writeDone 0 7)

  -- A complete word ending in AcquiredEb for point seven.
  wh : List Act
  wh = wc ++ happy-tail

  -- After settlement, point seven has a body and no pending jobs.
  th : St
  th = advance written7 (settleBody 0 7)

  -- Exhibit the body acquisition along the machine's normal client path.
  happy-run : Run s₀ wh th
  happy-run =
    visibleStep {t = registered0} refl $
    visibleStep {t = focused7} refl $
    visibleStep {t = woken7} refl $
    visibleStep {t = offered7} refl $
    visibleStep {t = tc} refl $
    visibleStep {t = published} refl $
    visibleStep {t = popped} refl $
    visibleStep {t = sent} refl $
    visibleStep {t = replied} refl $
    visibleStep {t = processed} refl $
    visibleStep {t = written7} refl $
    visibleStep {t = th} refl stop

open Kernel Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize public
open Example public using (wc; tc; charge-run; charge-balance; charge-live; wh; th; happy-run)
