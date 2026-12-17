{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.RequestPoint where

open import Data.Bool using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; _++_; filterᵇ)
open import Data.List.Relation.Binary.Sublist.Propositional as Sub using (_⊆_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.List.Relation.Unary.All as All using (All)
import Data.List.Relation.Unary.All.Properties as AllProperties
open import Data.Maybe as Maybe using (just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat using (ℕ; zero; suc; _<ᵇ_; _≤ᵇ_; _⊔_; _≡ᵇ_)
open import Data.Product using (_,_; _×_; proj₁)
open import Relation.Binary using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; subst)
open import Relation.Nullary using (does)
import Cardano_network.LeiosFetchKernel.Decision.Liveness.BodyProcessing as Processing
import Cardano_network.LeiosFetchKernel.Decision.Liveness.MachineParts as MachineParts
import Cardano_network.LeiosFetchKernel.Decision.Liveness.WaitingParts as WaitingParts

-- Minting and moving requests preserve the point recorded by each ghost token.
module Coherence
  (Peer Point : Set)
  (_≟ᵖ_ : DecidableEquality Peer)
  (_≟ᴾ_ : DecidableEquality Point)
  (slotOf : Point → ℕ)
  (cap : Peer → ℕ)
  (depth : ℕ)
  (wellFormed : Point → Bool)
  (bodySize : Point → ℕ)
  where

  open MachineParts.Parts Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
  open WaitingParts.FIFO Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
  open Processing Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
    using (BodyHeadPoint)

  private
    -- Read the point from the unannotated request.
    request-point : Req₀ → Point
    request-point (Req₀.body p _ _) = p
    request-point (txs p _) = p

    -- The token and its unannotated request name the same point.
    SamePoint : Req → Set
    SamePoint r = pt r ≡ request-point (kind r)

    -- All current waiting tokens carry the point they were minted for.
    record Coherent (s : St) : Set where
      constructor coherent
      field
        at-peer : ∀ l → All SamePoint (waiting l s)
    open Coherent

    -- Identify the successful guarded successor.
    success : ∀ b {s t : St} → (if b then just s else nothing) ≡ just t → s ≡ t
    success true = just-injective
    success false ()

    -- A waiting-preserving action transports the invariant.
    unchanged : ∀ {s t} → (∀ k → waiting k t ≡ waiting k s) → Coherent s → Coherent t
    unchanged eq inv = coherent λ k → subst (All SamePoint) (sym (eq k)) (at-peer inv k)

    -- An action may discard waiting tokens while preserving the surviving ones.
    discard : ∀ {s t} → (∀ k → waiting k t ⊆ waiting k s) → Coherent s → Coherent t
    discard sub inv = coherent λ k → All.tabulate λ member →
      All.lookup (at-peer inv k) (Sub.lookup (sub k) member)

    -- A bracket exit does not alter the waiting stages.
    exit-waiting : ∀ l s k → waiting k (exitBracket l s) ≡ waiting k s
    exit-waiting l s k with holderCount l s
    ... | zero = refl
    ... | suc _ with registered l s
    ...   | false = refl
    ...   | true = refl

    -- Transport point coherence through the bracket exit.
    exit-preserves : ∀ {s} l → Coherent s → Coherent (exitBracket l s)
    exit-preserves {s} l = unchanged (exit-waiting l s)

    -- Mint chooses the ghost point from each actual request.
    minted : ∀ l n rs → All SamePoint (mint l n rs)
    minted l n [] = All.[]
    minted l n (Req₀.body _ _ _ ∷ rs) = refl All.∷ minted l (suc n) rs
    minted l n (txs _ _ ∷ rs) = refl All.∷ minted l (suc n) rs

    -- Filtering by owner preserves point agreement in the retained subsequence.
    filter-preserves : ∀ f {rs} → All SamePoint rs → All SamePoint (filterᵇ f rs)
    filter-preserves f All.[] = All.[]
    filter-preserves f (All._∷_ {x = r} same rest) with f r
    ... | true = same All.∷ filter-preserves f rest
    ... | false = filter-preserves f rest

    -- Reassemble the invariant after staging one peer's minted list.
    minted-waiting : ∀ s l rs → Coherent s → ∀ k →
      All SamePoint (waiting k (record s { toPublish = toPublish s ++ mint l (nextId s) rs }))
    minted-waiting s l rs inv k =
      subst (All SamePoint) (sym (waiting-append k s _))
        (AllProperties.++⁺ (at-peer inv k) (filter-preserves (owned k) (minted l (nextId s) rs)))

    -- A full decision preserves the point of each old and new waiting token.
    decision-preserves : ∀ fc pick order peers {s} →
      Coherent s → Coherent (assignAll fc pick order peers s)
    decision-preserves fc pick order [] inv = inv
    decision-preserves fc pick order (l ∷ ls) {s} inv
      with assignPeer l (orderOffers (order l) (lookup′ l (offers s))) fc pick (out s)
    ... | other , rs , drops =
      decision-preserves fc pick order ls (coherent (minted-waiting s l rs inv))

    -- Finishing a body does not change the waiting tokens.
    finish-waiting : ∀ l r s k → waiting k (finishBody l r s) ≡ waiting k s
    finish-waiting l r s k with bodySize (pt r) ≡ᵇ charge r
    ... | true = refl
    ... | false = refl

    -- Transport point coherence through the post-body size check.
    finish-preserves : ∀ {s} l r → Coherent s → Coherent (finishBody l r s)
    finish-preserves {s} l r = unchanged (finish-waiting l r s)

    -- A body disposition touches writing or lifetime health after retirement.
    disposition-waiting : ∀ l r ok s k →
      waiting k (bodyDisposition l r ok s) ≡ waiting k s
    disposition-waiting l r false s k = refl
    disposition-waiting l r true s k with PointMap.lookup (pt r) (ebState (out s))
    ... | just noBody = refl
    ... | just (bodyAcquired _) = finish-waiting l r s k
    ... | nothing = finish-waiting l r s k

    -- Transport point coherence through either body disposition.
    disposition-preserves : ∀ {s} l r ok → Coherent s → Coherent (bodyDisposition l r ok s)
    disposition-preserves {s} l r ok = unchanged (disposition-waiting l r ok s)

    -- Processing a body removes one arrived token.
    body-preserves : ∀ {s t l p ok} → Coherent s → MachineStep s (processBody l p ok) t → Coherent t
    body-preserves {s} {t} {l} {p} {ok} inv eq with lookup′ l (arrived s) in at-head
    ... | [] with eq
    ...   | ()
    body-preserves {s} {t} {l} {p} {ok} inv eq | r ∷ rs with kind r
    ... | txs _ _ with eq
    ...   | ()
    body-preserves {s} {t} {l} {p} {ok} inv eq | r ∷ rs | Req₀.body point size bound =
      subst Coherent (success
        (does (p ≟ᴾ point) ∧ wellFormed point ∧
          (if ok then bodySize point ≤ᵇ bound else not (bodySize point ≤ᵇ bound))) eq)
        (disposition-preserves l r ok (discard
          (retire-waiting-sub s l r rs (refundEbRequest l point size (out s)) at-head) inv))

    -- Processing transactions removes one arrived token before either verdict.
    txs-preserves : ∀ {s t l p ok} → Coherent s → MachineStep s (processTxs l p ok) t → Coherent t
    txs-preserves {s} {t} {l} {p} {ok} inv eq with lookup′ l (arrived s) in at-head
    ... | [] with eq
    ...   | ()
    txs-preserves {s} {t} {l} {p} {ok} inv eq | r ∷ rs with kind r
    ... | Req₀.body _ _ _ with eq
    ...   | ()
    txs-preserves {s} {t} {l} {p} {ok} inv eq | r ∷ rs | txs point jobs =
      subst Coherent (success
        (does (p ≟ᴾ point) ∧ (ok ∨ hasPendingJob point jobs refunded)) eq) (disposition ok)
      where
      -- The two transaction verdict branches agree on waiting.
      refunded = refundTxRequest l (charge r) (out s)

      -- Reuse the verified deletion of the arrived token at the processing boundary.
      retired : Coherent (retire l r rs refunded s)
      retired = discard (retire-waiting-sub s l r rs refunded at-head) inv

      -- The remaining callback writes or fails outside the waiting stages.
      disposition : ∀ verdict →
        Coherent (if verdict then
          record (retire l r rs refunded s) { writing = enqueue l r (writing s) }
          else record (retire l r rs refunded s) { failing = PeerMap.insert l true (failing s) })
      disposition true = unchanged (λ _ → refl) retired
      disposition false = unchanged (λ _ → refl) retired


    -- Exiting a bracket leaves the three FIFO maps that failure deletes from.
    exit-client-fifos : ∀ l s →
      (arrived (exitBracket l s) ≡ arrived s) ×
      (inflight (exitBracket l s) ≡ inflight s) ×
      (held (exitBracket l s) ≡ held s)
    exit-client-fifos l s with holderCount l s
    ... | zero = refl , refl , refl
    ... | suc _ with registered l s
    ...   | false = refl , refl , refl
    ...   | true = refl , refl , refl

    -- Failure keeps the exit update and drops three of its waiting stages.
    failure-preserves : ∀ l {s} → Coherent s → Coherent
      (record (exitBracket l s)
        { clientUp = PeerMap.insert l false (clientUp s)
        ; held = PeerMap.delete l (held s)
        ; inflight = PeerMap.delete l (inflight s)
        ; arrived = PeerMap.delete l (arrived s)
        ; writing = PeerMap.delete l (writing s)
        ; written = PeerMap.delete l (written s)
        ; failing = PeerMap.delete l (failing s)
        })
    failure-preserves l {s} inv with exit-client-fifos l s
    ... | arrival , flight , held′ rewrite sym arrival | sym flight | sym held′ =
      discard (fail-waiting (exitBracket l s) l) (exit-preserves l inv)

    -- Reify the absence of a successor as a contradiction.
    impossible : ∀ {A : Set} {x : St} → nothing ≡ just x → A
    impossible ()

    -- Invert the successful action and prove preservation at its lock boundary.
    coherence-step : ∀ {s a t} →
      Coherent s → MachineStep s a t → Coherent t
    coherence-step {s} {register l} inv eq with registered l s
    ... | true = subst Coherent (just-injective eq)
      (unchanged (λ _ → refl) inv)
    ... | false with clientUp s l in client-eq
    ...   | just _ = impossible eq
    ...   | nothing = subst Coherent (just-injective eq)
      (unchanged (λ _ → refl) inv)
    coherence-step {s} {release l} inv eq =
      subst Coherent (success (registered l s ∧ (0 <ᵇ holderCount l s)) eq) (exit-preserves l inv)
    coherence-step {s} {exitLater l} inv eq =
      subst Coherent (success (not (registered l s) ∧ (0 <ᵇ holderCount l s)) eq) (exit-preserves l inv)
    coherence-step {s} {stopClient l} inv eq =
      subst Coherent (success (running l s ∧ not (nonEmpty (lookup′ l (held s))) ∧ not (mustFail l s)) eq)
        (discard (stop-waiting s l) inv)
    coherence-step {s} {offer l p b o} inv eq =
      subst Coherent (success (PeerMap.member l (clientUp s)) eq)
        (unchanged (λ _ → refl) inv)
    coherence-step {s} {focus p} inv eq with slotOf p <ᵇ prunedSlot (out s)
    ... | false = subst Coherent (just-injective eq)
      (unchanged (λ _ → refl) inv)
    ... | true = subst Coherent (just-injective eq)
      (unchanged (λ _ → refl) inv)
    coherence-step {s} {unfocus p} inv eq =
      subst Coherent (just-injective eq) (unchanged (λ _ → refl) inv)
    coherence-step {s} {prune n} inv eq with pendingSweep s
    ... | nothing = subst Coherent (just-injective eq)
      (unchanged (λ _ → refl) inv)
    ... | just _ = impossible eq
    coherence-step {s} {sweepOffers} inv eq with pendingSweep s
    ... | nothing = impossible eq
    ... | just n = subst Coherent (just-injective eq)
      (unchanged (λ _ → refl) inv)
    coherence-step {s} {wake} inv eq =
      subst Coherent (success (ready s ∧ not (deciding s) ∧ not (nonEmpty (toPublish s)) ∧ not (nonEmpty (dropsToPublish s))) eq)
        (unchanged (λ _ → refl) inv)
    coherence-step {s} {decide fc pick order} inv eq =
      subst Coherent (success (deciding s) eq)
        (decision-preserves fc pick order (registry s) (unchanged (λ _ → refl) inv))
    coherence-step {s} {publish} inv eq =
      subst Coherent (success (nonEmpty (toPublish s) ∨ nonEmpty (dropsToPublish s)) eq)
        (unchanged (λ k → publish-waiting s k) inv)
    coherence-step {s} {pop l} inv eq with running l s ∧ not (mustFail l s)
      | lookup′ l (held s) in held-eq | lookup′ l (queue s) in queue-eq
    ... | false | _ | _ = impossible eq
    ... | true | _ ∷ _ | _ = impossible eq
    ... | true | [] | [] = impossible eq
    ... | true | [] | r ∷ rs = subst Coherent (just-injective eq)
      (unchanged (λ k → pop-waiting s l r rs held-eq queue-eq k) inv)
    coherence-step {s} {send l} inv eq
      with running l s ∧ not (mustFail l s) ∧ (pipeUsage l s <ᵇ (1 ⊔ depth)) | lookup′ l (held s) in held-eq
    ... | false | _ = impossible eq
    ... | true | [] = impossible eq
    ... | true | _ ∷ _ ∷ _ = impossible eq
    ... | true | r ∷ [] = subst Coherent (just-injective eq)
      (unchanged (λ k → send-waiting s l r held-eq k) inv)
    coherence-step {s} {reply l} inv eq
      with running l s ∧ not (mustFail l s) ∧ not (busy l s) | lookup′ l (inflight s) in flight-eq
    ... | false | _ = impossible eq
    ... | true | [] = impossible eq
    ... | true | r ∷ rs = subst Coherent (just-injective eq)
      (unchanged (λ k → reply-waiting s l r rs flight-eq k) inv)
    coherence-step {s} {processBody l p ok} inv eq = body-preserves {l = l} {p} {ok} inv eq
    coherence-step {s} {processTxs l p ok} inv eq = txs-preserves {l = l} {p} {ok} inv eq
    coherence-step {s} {fail l} inv eq =
      subst Coherent (success (running l s ∨ busy l s ∨ mustFail l s) eq)
        (failure-preserves l inv)
    coherence-step {s} {writeDone l p} inv eq with lookup′ l (writing s)
    ... | [] = impossible eq
    ... | r ∷ _ = subst Coherent (success (does (p ≟ᴾ pt r)) eq)
      (unchanged (λ _ → refl) inv)
    coherence-step {s} {writeDoneWithJobs l p jobs} inv eq with lookup′ l (writing s)
    ... | [] = impossible eq
    ... | r ∷ _ = subst Coherent (success (isBodyAt p r ∧ nonEmpty jobs ∧ validPool jobs) eq)
      (unchanged (λ _ → refl) inv)
    coherence-step {s} {settleBody l p} inv eq with PeerMap.lookup l (written s)
    ... | nothing = impossible eq
    ... | just (r , jobs) = subst Coherent (success (isBodyAt p r ∧ needsBody p s) eq)
      (finish-preserves l r (unchanged (λ _ → refl) inv))
    coherence-step {s} {settleExtra l p} inv eq with PeerMap.lookup l (written s)
    ... | nothing = impossible eq
    ... | just (r , jobs) = subst Coherent (success (isBodyAt p r ∧ not (needsBody p s)) eq)
      (finish-preserves l r (unchanged (λ _ → refl) inv))
    coherence-step {s} {settleTxs l p} inv eq with Maybe.map (λ entry → kind (proj₁ entry)) (PeerMap.lookup l (written s))
    ... | nothing = impossible eq
    ... | just (Req₀.body _ _ _) = impossible eq
    ... | just (txs q jobs) = subst Coherent (success (does (p ≟ᴾ q)) eq)
      (unchanged (λ _ → refl) inv)


    -- Thread point coherence through a finite operational run.
    coherence-run : ∀ {s w t} → Coherent s → Run s w t → Coherent t
    coherence-run inv stop = inv
    coherence-run inv (internal () _)
    coherence-run inv (visibleStep {a = a} move rest) =
      coherence-run (coherence-step {a = a} inv move) rest

  -- The first arrived body in a reachable state names the point encoded in its request.
  reachable-head : ∀ {s} → Reachable s → ∀ l → BodyHeadPoint s l
  reachable-head {s} (_ , run) l {r} {rest} at-head kind′ =
    subst (λ k → pt r ≡ request-point k) kind′ same
    where
    -- At the initial state no peer has a waiting request.
    initial : Coherent s₀
    initial = coherent (λ _ → All.[])

    -- The arrived head is the first token in the flattened stream.
    same : SamePoint r
    same = All.lookup
      (subst (λ head → All SamePoint (head ++
        (lookup′ l (inflight s) ++ (lookup′ l (held s) ++
          (lookup′ l (queue s) ++ filterᵇ (owned l) (toPublish s))))))
        at-head (at-peer (coherence-run initial run) l)) (here refl)
