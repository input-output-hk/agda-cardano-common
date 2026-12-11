open import Data.Nat using (ℕ)
open import Relation.Binary using (DecidableEquality)

module Cardano_network.LeiosFetchKernel.Decision.Outstanding
  (Peer Point : Set)
  (_≟ᵖ_ : DecidableEquality Peer)
  (_≟ᴾ_ : DecidableEquality Point)
  (slotOf : Point → ℕ)
  (cap : Peer → ℕ)
  where

open import Data.Bool using (Bool; false; true; not; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; any; filterᵇ; findᵇ; foldl; foldr; map; reverse; sum)
open import Data.Maybe using (Maybe; nothing; just; maybe′; _>>=_)
import Data.Maybe as Maybe
import Data.Nat as Nat
open Nat using (_+_; _∸_; _<ᵇ_; _⊔_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (does)

import Cardano_network.LeiosFetchKernel.Decision.Maps as Maps

-- Share the accounting definitions between the public API and the concrete checks.
module Accounting
  (Peer Point : Set)
  (_≟ᵖ_ : DecidableEquality Peer)
  (_≟ᴾ_ : DecidableEquality Point)
  (slotOf : Point → ℕ)
  (cap : Peer → ℕ)
  where

  -- Use peer equality to update per-peer entries.
  -- Haskell: Data.Map.insertWith LF/Decision.hs:1024-1026
  module PeerMap = Maps _≟ᵖ_

  -- Use point equality to update per-EB entries.
  -- Haskell: Data.Map.insertWith LF/Decision.hs:1022
  module PointMap = Maps _≟ᴾ_
  open PeerMap using (Map)

  -- A job is identified by its natural-number index within an EB's job pool.
  -- Haskell: LeiosJobId LF/Jobs.hs:97-101
  JobId : Set
  JobId = ℕ

  -- The accounting projection of a job carries its offsets and byte charge.
  -- Haskell: LeiosJob LF/Jobs.hs:81-95
  record Job : Set where
    constructor job
    field
      offsets : List ℕ
      bytes : ℕ

  open Job public

  -- Pending jobs are keyed by ID, with multiplicities omitted.
  -- Haskell: LeiosJobPool LF/Jobs.hs:111-123
  JobPool : Set
  JobPool = List (JobId × Job)

  -- Track whether the EB body is missing or has a pool of pending jobs.
  -- Haskell: EbFetchState LF/Decision.hs:325-343
  data EbFetch : Set where
    noBody : EbFetch
    bodyAcquired : JobPool → EbFetch

  -- The accounting state uses pointwise focus and functional maps.
  -- Haskell: LeiosOutstanding LF/Decision.hs:233-291
  record Outstanding : Set where
    constructor outstanding
    field
      ebState : Map Point EbFetch
      focused : Point → Bool
      prunedSlot : ℕ
      requestedEbPeers : Map Point (List Peer)
      requestedEbsPerPeer : Map Peer (List Point)
      requestedBytes : Map Peer ℕ
      requestedJobsPerPeer : Map Peer (Map Point (List JobId))

  open Outstanding public

  -- Read the recorded byte balance, defaulting to zero.
  -- Haskell: peerBudget LF/Decision.hs:841-849
  balance : Peer → Outstanding → ℕ
  balance peer o = PeerMap.findWithDefault 0 peer (requestedBytes o)

  private
    -- Membership for the lists that represent Haskell sets.
    -- Haskell: Data.Set.member LF/Decision.hs:1008
    contains : ∀ {A : Set} → DecidableEquality A → A → List A → Bool
    contains eq x = any (λ y → does (eq x y))

    -- Add the new list's elements to the old list, keeping each key at most once.
    -- Haskell: assignBody LF/Decision.hs:1022-1024
    union : ∀ {A : Set} → DecidableEquality A → List A → List A → List A
    union {A} eq new old = foldr add old new
      where
      -- Use the existing entry when the key is already present.
      -- Haskell: assignBody LF/Decision.hs:1022-1024
      add : A → List A → List A
      add x xs = if contains eq x xs then xs else x ∷ xs

    -- Remove a key and use an absent entry when the resulting list is empty.
    -- Haskell: delIf LF/Decision.hs:591-593
    deleteFromSet : ∀ {A : Set} → DecidableEquality A → A → List A → Maybe (List A)
    deleteFromSet eq x xs with filterᵇ (λ y → not (does (eq x y))) xs
    ... | [] = nothing
    ... | y ∷ ys = just (y ∷ ys)

    -- Drop one peer's entry for a requested body, leaving other requesters in place.
    -- Haskell: removePeerFromOutstanding LF/Decision.hs:609-613
    dropEbPeer : Peer → Map Point (List Peer) → Point → Map Point (List Peer)
    dropEbPeer peer peers point =
      PointMap.alter (λ old → old >>= deleteFromSet _≟ᵖ_ peer) point peers

    -- Compare the resulting charge with the cap, including for a zero-byte request.
    -- When balance ≤ cap, cap < balance + size is equivalent to size > cap ∸ balance.
    -- Haskell: peerBudget LF/Decision.hs:841-849; assignBody LF/Decision.hs:1017; pickJobs LF/Decision.hs:1137-1149
    exceedsCap : (limit charged size : ℕ) → Bool
    exceedsCap limit charged size = limit <ᵇ (charged + size)

    -- Keep the new balance only if it is nonzero.
    -- Haskell: refundEbRequest LF/Decision.hs:649-653; refundTxRequest LF/Decision.hs:671-675
    subtractBalance : ℕ → ℕ → Maybe ℕ
    subtractBalance amount old with old ∸ amount
    ... | 0 = nothing
    ... | Nat.suc n = just (Nat.suc n)

    -- Update a tracked balance after a refund.
    -- Haskell: refundEbRequest LF/Decision.hs:652-653; refundTxRequest LF/Decision.hs:674-675
    refundBytes : Peer → ℕ → Outstanding → Map Peer ℕ
    refundBytes peer amount o =
      PeerMap.alter (λ old → old >>= subtractBalance amount) peer (requestedBytes o)

  -- Refund an EB charge and unlink its body indices when the peer has a balance entry.
  -- Haskell: refundEbRequest LF/Decision.hs:632-659
  refundEbRequest : Peer → Point → ℕ → Outstanding → Outstanding
  refundEbRequest peer point amount o with PeerMap.member peer (requestedBytes o)
  ... | false = o
  ... | true = record o
    { requestedBytes = refundBytes peer amount o
    ; requestedEbPeers = dropEbPeer peer (requestedEbPeers o) point
    ; requestedEbsPerPeer = PeerMap.alter (λ old → old >>= deleteFromSet _≟ᴾ_ point)
                                        peer (requestedEbsPerPeer o)
    }

  -- Refund a transaction charge when the peer has a balance entry.
  -- Haskell: refundTxRequest LF/Decision.hs:661-677
  refundTxRequest : Peer → ℕ → Outstanding → Outstanding
  refundTxRequest peer amount o with PeerMap.member peer (requestedBytes o)
  ... | false = o
  ... | true = record o { requestedBytes = refundBytes peer amount o }

  -- Finish the named jobs in the pool and unlink them for the replying peer.
  -- Haskell: completeTxRequest LF/Decision.hs:679-706; completeJob LF/Jobs.hs:264-278
  completeTxRequest : Peer → Point → List JobId → Outstanding → Outstanding
  completeTxRequest peer point ids o = record o
    { ebState = PointMap.alter (Maybe.map completeInPool) point (ebState o)
    ; requestedJobsPerPeer = PeerMap.alter (Maybe.map (PointMap.alter dropJobs point))
                                         peer (requestedJobsPerPeer o)
    }
    where
    -- Completed job IDs are removed from the pending pool for all peers.
    -- Haskell: completeTxRequest/completeInJobPool LF/Decision.hs:696-703
    completeInPool : EbFetch → EbFetch
    completeInPool noBody = noBody
    completeInPool (bodyAcquired pool) =
      bodyAcquired (filterᵇ (λ entry → not (contains Nat._≟_ (proj₁ entry) ids)) pool)

    -- Delete an empty point entry. An empty inner function can remain at the peer key.
    -- Haskell: completeTxRequest/dropJobs LF/Decision.hs:704-706
    dropJobs : Maybe (List JobId) → Maybe (List JobId)
    dropJobs nothing = nothing
    dropJobs (just held) with filterᵇ (λ id → not (contains Nat._≟_ id ids)) held
    ... | [] = nothing
    ... | id ∷ rest = just (id ∷ rest)

  -- Cancel the peer's balance and its body and closure indices in bulk.
  -- Haskell: removePeerFromOutstanding LF/Decision.hs:595-630
  removePeerFromOutstanding : Peer → Outstanding → Outstanding
  removePeerFromOutstanding peer o = record o
    { requestedBytes = PeerMap.delete peer (requestedBytes o)
    ; requestedEbPeers = foldl (dropEbPeer peer) (requestedEbPeers o)
        (PeerMap.findWithDefault [] peer (requestedEbsPerPeer o))
    ; requestedEbsPerPeer = PeerMap.delete peer (requestedEbsPerPeer o)
    ; requestedJobsPerPeer = PeerMap.delete peer (requestedJobsPerPeer o)
    }

  -- Remove point state and focus below the supplied immutable-tip slot.
  -- Haskell: pruneOutstandingToImmTip LF/Decision.hs:573-585
  pruneOutstandingToImmTip : ℕ → Outstanding → Outstanding
  pruneOutstandingToImmTip tip o = record o
    { ebState = λ point → if slotOf point <ᵇ tip then nothing else PointMap.lookup point (ebState o)
    ; focused = λ point → if slotOf point <ᵇ tip then false else focused o point
    ; prunedSlot = prunedSlot o ⊔ tip
    }

  -- Install a pool only when the point still tracks a missing body.
  -- Haskell: acquireEbBody LF/Decision.hs:358-380; alterEbState LF/Decision.hs:564-571
  acquireEbBody : Point → JobPool → Outstanding → Outstanding
  acquireEbBody point pool o = record o { ebState = PointMap.alter acquire point (ebState o) }
    where
    -- A pruned point or already installed pool keeps its existing entry.
    -- Haskell: acquireEbBody LF/Decision.hs:371-380
    acquire : Maybe EbFetch → Maybe EbFetch
    acquire (just noBody) = just (bodyAcquired pool)
    acquire old = old

  private
    -- Distinguish an unusable body offer from one that saturates the peer.
    -- Haskell: AssignedBody LF/Decision.hs:1045-1054
    data BodyDecision : Set where
      bodyNotRequested bodyOverBudget : BodyDecision
      bodyRequested : ℕ → Outstanding → BodyDecision

    -- Check duplicate, bound availability, and budget before charging the body.
    -- Haskell: assignBody LF/Decision.hs:1007-1043
    decideBody : Peer → Point → Maybe ℕ → ℕ → Outstanding → BodyDecision
    decideBody peer point bound size o
      with contains _≟ᵖ_ peer (PointMap.findWithDefault [] point (requestedEbPeers o))
    ... | true = bodyNotRequested
    ... | false = checkBound bound
      where
      -- A usable bound permits requesting the offered size if it fits.
      -- Haskell: assignBody LF/Decision.hs:1011-1037
      checkBound : Maybe ℕ → BodyDecision
      checkBound nothing = bodyNotRequested
      checkBound (just usableBound) with exceedsCap (cap peer) (balance peer o) size
      ... | true = bodyOverBudget
      ... | false = bodyRequested usableBound (record o
        { requestedEbPeers = PointMap.insertWith (union _≟ᵖ_) point (peer ∷ []) (requestedEbPeers o)
        ; requestedEbsPerPeer = PeerMap.insertWith (union _≟ᴾ_) peer (point ∷ []) (requestedEbsPerPeer o)
        ; requestedBytes = PeerMap.insertWith _+_ peer size (requestedBytes o)
        })

  -- Account for a body request with a known bound, returning nothing on a skip.
  -- Haskell: assignBody LF/Decision.hs:993-1043
  assignBody : Peer → Point → (bound : ℕ) → (size : ℕ) → Outstanding → Maybe Outstanding
  assignBody peer point bound size o with decideBody peer point (just bound) size o
  ... | bodyNotRequested = nothing
  ... | bodyOverBudget = nothing
  ... | bodyRequested _ next = just next

  -- Charge the selected closure jobs and record their IDs for the peer and point.
  -- Haskell: assignClosure LF/Decision.hs:1063-1120
  assignClosure : Peer → Point → List (JobId × Job) → Outstanding → Outstanding
  assignClosure peer point [] o = o
  assignClosure peer point (j ∷ js) o = record o
    { requestedJobsPerPeer = PeerMap.alter (λ old → just (markJobs old)) peer (requestedJobsPerPeer o)
    ; requestedBytes = PeerMap.insertWith _+_ peer (sum (map (λ entry → bytes (proj₂ entry)) (j ∷ js)))
                                         (requestedBytes o)
    }
    where
    -- Merge the selected IDs into this peer's point entry.
    -- Haskell: assignClosure LF/Decision.hs:1102-1110
    markJobs : Maybe (Map Point (List JobId)) → Map Point (List JobId)
    markJobs old = PointMap.insertWith (union Nat._≟_) point (map proj₁ (j ∷ js))
                                      (maybe′ (λ m → m) PointMap.empty old)

  -- The peer offers the body, the closure, or both halves of the EB.
  -- Haskell: OfferedHalves LF/Decision.hs:155-162
  data Offered : Set where
    body : ℕ → Offered
    closure : Offered
    bodyAndClosure : ℕ → Offered

  -- An offer drop removes either the whole offer or its body half.
  -- Haskell: OfferPrune LF/Decision.hs:191-205
  data Drop : Set where
    pruneOffer pruneOfferedBody : Drop

  -- A body request stores its charge and bound. A closure request stores its jobs.
  -- Haskell: LeiosFetchRequest LF/Decision.hs:97-124
  data Req₀ : Set where
    body : Point → ℕ → ℕ → Req₀
    txs : Point → List (JobId × Job) → Req₀

  -- Use the production request limit selected by the pinned static environment.
  -- Haskell: maxLeiosTxsRequestBytesSize LF/Type.hs:218-219; defaultLeiosFetchStaticEnv LF/Decision.hs:757-765
  maxRequestBytes : ℕ
  maxRequestBytes = 500000

  -- Flush a batch before the next job would exceed the request limit.
  -- Haskell: batchTxsRequests/go LF/Decision.hs:1163-1178
  batchTxsFrom : ℕ → Point → (JobId × Job) → JobPool → ℕ → JobPool → List Req₀
  batchTxsFrom limit point seed accRev curBytes [] =
    txs point (seed ∷ reverse accRev) ∷ []
  batchTxsFrom limit point seed accRev curBytes (j ∷ rest)
    with limit <ᵇ (curBytes + bytes (proj₂ j))
  ... | true = txs point (seed ∷ reverse accRev) ∷
    batchTxsFrom limit point j [] (bytes (proj₂ j)) rest
  ... | false = batchTxsFrom limit point seed (j ∷ accRev) (curBytes + bytes (proj₂ j)) rest

  -- Batch a fitting pick in order, allowing an oversized seed in its own request.
  -- Haskell: batchTxsRequests LF/Decision.hs:1157-1178
  requestTxs : ℕ → Point → JobPool → List Req₀
  requestTxs limit point [] = []
  requestTxs limit point (j ∷ js) = batchTxsFrom limit point j [] (bytes (proj₂ j)) js

  private
    -- A closure walk exhausts the eligible jobs or stops at the first over-budget job.
    -- Haskell: WhyPickingStopped LF/Decision.hs:1056-1061
    data PickStop : Set where
      exhausted overBudget : PickStop

    -- Resolve each ID to its eligible pool entry and consume that ID once.
    -- Haskell: pickJobs LF/Decision.hs:1137-1149
    orderJobs : JobPool → JobPool → JobPool
    orderJobs [] eligible = []
    orderJobs ((id , _) ∷ choices) eligible
      with findᵇ (λ entry → does (id Nat.≟ proj₁ entry)) eligible
    ... | nothing = orderJobs choices eligible
    ... | just entry = entry ∷ orderJobs choices
        (filterᵇ (λ candidate → not (does (id Nat.≟ proj₁ candidate))) eligible)

    -- Take the fitting prefix of the complete eligible order.
    -- Haskell: pickJobs LF/Decision.hs:1137-1150
    pickFitting : (limit charged : ℕ) → JobPool → JobPool × PickStop
    pickFitting limit charged [] = [] , exhausted
    pickFitting limit charged ((id , selected) ∷ jobs) with exceedsCap limit charged (bytes selected)
    ... | true = [] , overBudget
    ... | false with pickFitting limit (charged + bytes selected) jobs
    ...   | picked , stop = (id , selected) ∷ picked , stop

    -- Decide one focused offer and retain the changes made before any budget stop.
    -- Haskell: assignPeer/classify LF/Decision.hs:926-977
    record OfferStep : Set where
      constructor offerStep
      field
        state : Outstanding
        request : List Req₀
        drop : Maybe Drop
        saturated : Bool

  -- Process focused offers in order, using pick to order eligible closure jobs.
  -- Haskell: assignPeer LF/Decision.hs:895-977
  assignPeer : Peer → List (Point × Maybe ℕ × Offered) →
               (forecast : Point → Maybe ℕ) →
               (pick : Point → JobPool → List (JobId × Job)) →
               Outstanding → Outstanding × List Req₀ × List (Point × Drop)
  assignPeer peer offers forecast pick initial = go offers initial
    where
    -- Choose the offer's bound first and only then try forecasting at its point.
    -- Haskell: assignBody/eEbBounds LF/Decision.hs:1038-1043
    boundAt : Point → Maybe ℕ → Maybe ℕ
    boundAt point nothing = forecast point
    boundAt point (just bound) = just bound

    -- Drop the body half only after a body request succeeds.
    -- Haskell: assignPeer/requestBodyAndPrune LF/Decision.hs:957-963
    offerBody : Point → Maybe ℕ → ℕ → Outstanding → OfferStep
    offerBody point bound size o with decideBody peer point (boundAt point bound) size o
    ... | bodyNotRequested = offerStep o [] nothing false
    ... | bodyOverBudget = offerStep o [] nothing true
    ... | bodyRequested used next = offerStep next (body point size used ∷ []) (just pruneOfferedBody) false

    -- Record the selected jobs and decide whether to drop the offer or stop the walk.
    -- Haskell: assignPeer/requestClosure LF/Decision.hs:974-977
    settlePick : Point → Outstanding → JobPool × PickStop → OfferStep
    settlePick point o (picked , exhausted) =
      offerStep (assignClosure peer point picked o) (requestTxs maxRequestBytes point picked) (just pruneOffer) false
    settlePick point o (picked , overBudget) =
      offerStep (assignClosure peer point picked o) (requestTxs maxRequestBytes point picked) nothing true

    -- Append omitted eligible jobs in pool order and prune the offer on exhaustion.
    -- Haskell: assignPeer/requestClosure LF/Decision.hs:965-977; assignClosure LF/Decision.hs:1078-1120
    offerClosure : Point → JobPool → Outstanding → OfferStep
    offerClosure point pool o =
      settlePick point o
        (pickFitting (cap peer) (balance peer o) (orderJobs (pick point eligible ++ eligible) eligible))
      where
      -- Read the peer's in-flight IDs at this point.
      -- Haskell: assignClosure LF/Decision.hs:1078-1081
      held : List JobId
      held = maybe′ (PointMap.findWithDefault [] point) [] (PeerMap.lookup peer (requestedJobsPerPeer o))

      -- A pending job is eligible only if the peer does not already hold its request.
      -- Haskell: pickJobs LF/Decision.hs:1134-1149; pickLeastRequestedJobExcept LF/Jobs.hs:180-191
      eligible : JobPool
      eligible = filterᵇ (λ entry → not (contains Nat._≟_ (proj₁ entry) held)) pool

    -- Apply the per-offer dispatch after checking focus.
    -- Haskell: assignPeer/classify LF/Decision.hs:908-918,926-949
    classify : Point → Maybe ℕ → Offered → Outstanding → OfferStep
    classify point bound offered o with focused o point
    ... | false = offerStep o [] nothing false
    ... | true with PointMap.lookup point (ebState o) | offered
    ...   | nothing | _ = offerStep o [] (just pruneOffer) false
    ...   | just noBody | body size = offerBody point bound size o
    ...   | just noBody | closure = offerStep o [] nothing false
    ...   | just noBody | bodyAndClosure size = offerBody point bound size o
    ...   | just (bodyAcquired _) | body _ = offerStep o [] (just pruneOfferedBody) false
    ...   | just (bodyAcquired pool) | closure = offerClosure point pool o
    ...   | just (bodyAcquired pool) | bodyAndClosure _ = offerClosure point pool o

    -- Add the step's drop ahead of the later drops when it exists.
    -- Haskell: assignPeer/go LF/Decision.hs:920-924; requestBodyAndPrune LF/Decision.hs:963; requestClosure LF/Decision.hs:976
    prepend : Maybe (Point × Drop) → List (Point × Drop) → List (Point × Drop)
    prepend x xs = maybe′ (λ a → a ∷ xs) xs x

    -- Walk the offer list once, retaining the fitting prefix on saturation.
    -- Haskell: assignPeer/go LF/Decision.hs:905-906,920-924
    go : List (Point × Maybe ℕ × Offered) → Outstanding → Outstanding × List Req₀ × List (Point × Drop)
    go [] o = o , [] , []
    go ((point , bound , offered) ∷ rest) o with classify point bound offered o
    ... | offerStep next req drop true = next , req , prepend (Maybe.map (point ,_) drop) []
    ... | offerStep next req drop false with go rest next
    ...   | final , reqs , drops = final , req ++ reqs , prepend (Maybe.map (point ,_) drop) drops

private
  -- MODEL-LEVEL: Computation checks use synthetic jobs, bounds and a five-byte cap.
  module ReflTests where
    open Accounting ℕ ℕ Nat._≟_ Nat._≟_ (λ n → n) (λ _ → 5)
    open PeerMap using (empty; lookup; insert)

    -- Start with no tracked points, focus, or charged requests.
    emptyO : Outstanding
    emptyO = outstanding empty (λ _ → false) 0 empty empty empty empty

    -- Track an announced point for which the body is still needed.
    withNoBody : ℕ → Outstanding → Outstanding
    withNoBody point o = record o { ebState = insert point noBody (ebState o) }

    -- Unpack the result of a successful three-byte body assignment.
    o₃ : Outstanding
    o₃ with assignBody 0 7 9 3 (withNoBody 7 emptyO)
    ... | nothing = emptyO
    ... | just o = o

    -- Charge a single two-byte closure job at the acquired point.
    o : Outstanding
    o = assignClosure 0 7 ((0 , job (0 ∷ []) 2) ∷ [])
          (acquireEbBody 7 ((0 , job (0 ∷ []) 2) ∷ []) (withNoBody 7 emptyO))

    -- The same batcher preserves order and gives an oversized job its own request.
    -- MODEL-LEVEL: Tiny jobs and a three-byte request limit exercise the split.
    batch-splits :
      let a = 0 , job (0 ∷ []) 2
          b = 1 , job (1 ∷ []) 1
          c = 2 , job (2 ∷ []) 4
          d = 3 , job (3 ∷ []) 1
      in requestTxs 3 7 (a ∷ b ∷ c ∷ d ∷ []) ≡
         txs 7 (a ∷ b ∷ []) ∷ txs 7 (c ∷ []) ∷ txs 7 (d ∷ []) ∷ []
    batch-splits = refl

    -- The default balance of an untracked peer stays zero after an EB refund.
    refundEb-absent-noop : balance 0 (refundEbRequest 0 7 3 emptyO) ≡ 0
    refundEb-absent-noop = refl

    -- An EB refund leaves an absent balance entry absent.
    refundEb-absent-lookup : lookup 0 (requestedBytes (refundEbRequest 0 7 3 emptyO)) ≡ nothing
    refundEb-absent-lookup = refl

    -- A refund of the whole balance deletes the balance entry.
    refundEb-zero-deletes : lookup 0 (requestedBytes (refundEbRequest 0 7 3 o₃)) ≡ nothing
    refundEb-zero-deletes = refl

    -- Assigning the three-byte body charges three bytes.
    assignBody-charges : balance 0 o₃ ≡ 3
    assignBody-charges = refl

    -- A second request from the same peer for the same point is skipped.
    assignBody-dup-skips : assignBody 0 7 9 1 o₃ ≡ nothing
    assignBody-dup-skips = refl

    -- A six-byte body cannot fit under the five-byte cap.
    assignBody-over-cap : assignBody 0 7 9 6 (withNoBody 7 emptyO) ≡ nothing
    assignBody-over-cap = refl

    -- Even a zero-byte body is skipped when the recorded balance exceeds the cap.
    assignBody-zero-over-cap :
      assignBody 0 7 9 0 (record (withNoBody 7 emptyO) { requestedBytes = insert 0 6 empty }) ≡ nothing
    assignBody-zero-over-cap = refl

    -- Bulk removal deletes the peer's balance entry.
    remove-deletes-balance : lookup 0 (requestedBytes (removePeerFromOutstanding 0 o₃)) ≡ nothing
    remove-deletes-balance = refl

    -- Refunding a closure charge preserves the whole job index.
    refundTx-keeps-jobs : requestedJobsPerPeer (refundTxRequest 0 2 o) ≡ requestedJobsPerPeer o
    refundTx-keeps-jobs = refl

    -- Track two points so the walk can be checked for skipping past a budget stop.
    twoOffers : Outstanding
    twoOffers = record (withNoBody 8 (withNoBody 7 emptyO)) { focused = λ _ → true }

    -- An oversized body stops the walk before a later body that would fit.
    assignPeer-body-stops :
      proj₂ (assignPeer 0 ((7 , just 9 , body 6) ∷ (8 , just 9 , body 1) ∷ [])
                         (λ _ → nothing) (λ _ pool → pool) twoOffers) ≡ ([] , [])
    assignPeer-body-stops = refl

    -- The first job fits. The second stops both job picking and the offer walk.
    firstJob : JobId × Job
    firstJob = 0 , job (0 ∷ []) 2

    -- The six-byte prefix exceeds the five-byte cap, even though the last job fits alone.
    threeJobs : JobPool
    threeJobs = firstJob ∷ (1 , job (1 ∷ []) 4) ∷ (2 , job (2 ∷ []) 1) ∷ []

    -- Keep the fitting closure prefix, preserve the offer, and leave later offers alone.
    assignPeer-closure-stops :
      proj₂ (assignPeer 0 ((7 , nothing , closure) ∷ (8 , just 9 , body 1) ∷ [])
                         (λ _ → nothing) (λ _ pool → pool)
                         (acquireEbBody 7 threeJobs twoOffers)) ≡ (txs 7 (firstJob ∷ []) ∷ [] , [])
    assignPeer-closure-stops = refl

    -- An omitted over-budget job still stops the walk before the later body.
    assignPeer-omitted-job-stops :
      proj₂ (assignPeer 0 ((7 , nothing , closure) ∷ (8 , just 9 , body 1) ∷ [])
                         (λ _ → nothing) (λ _ _ → firstJob ∷ [])
                         (acquireEbBody 7 threeJobs twoOffers)) ≡ (txs 7 (firstJob ∷ []) ∷ [] , [])
    assignPeer-omitted-job-stops = refl

open Accounting Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap public
