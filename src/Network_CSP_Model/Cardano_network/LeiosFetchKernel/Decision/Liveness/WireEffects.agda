{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.WireEffects where

open import Data.Bool using (Bool; false; true; not; _∧_; _∨_; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; _++_; foldl; filterᵇ)
open import Data.Maybe as Maybe using (Maybe; just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat using (ℕ; zero; suc; _<ᵇ_; _≤ᵇ_; _⊔_; _≡ᵇ_)
open import Data.Product using (Σ-syntax; _,_; _×_; proj₁)
open import Relation.Binary using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; sym; trans; subst)
open import Relation.Nullary using (does; yes; no)
import Cardano_network.LeiosFetchKernel.Decision.Liveness.MachineParts as MachineParts
import Cardano_network.LeiosFetchKernel.Decision.Liveness.ReturnedWrite as ReturnedWrite
import Cardano_network.LeiosFetchKernel.Decision.Liveness.WaitingParts as WaitingParts

-- Observe the sender and wire slots for the target lifetime.
module Wire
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
  open ReturnedWrite.Callback Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize p q
    using (receiver; receiver-peer; outside-keeps)
  open WaitingParts.FIFO Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
    using (owned; published-fifo)

  -- The target sender's guards and three pre-receiver queues.
  View : Set
  View = Bool × Bool × List Req × List Req × List Req

  -- Read only Q's sender and pipeline fields.
  wire : St → View
  wire s = running q s , mustFail q s , lookup′ q (queue s) ,
    lookup′ q (held s) , lookup′ q (inflight s)

  -- Only direct lifetime and receiver actions can affect the target's local wire state.
  wire-peer : Act → Maybe Peer
  wire-peer (register l) = just l
  wire-peer (stopClient l) = just l
  wire-peer (pop l) = just l
  wire-peer (send l) = just l
  wire-peer a = receiver-peer a

  private
    -- Invert one successful dispatcher branch.
    success : ∀ b {s t : St} → (if b then just s else nothing) ≡ just t → s ≡ t
    success true = just-injective
    success false ()

    -- Batching requests changes neither sender nor wire fields.
    decide-keeps : ∀ fc pick order peers s →
      wire (assignAll fc pick order peers s) ≡ wire s
    decide-keeps fc pick order [] s = refl
    decide-keeps fc pick order (l ∷ ls) s
      with assignPeer l (orderOffers (order l) (lookup′ l (offers s))) fc pick (out s)
    ... | after , requests , drops = decide-keeps fc pick order ls _

    -- The bracket exit retains the local sender and receiver status.
    exit-keeps : ∀ l s → wire (exitBracket l s) ≡ wire s
    exit-keeps l s with holderCount l s
    ... | zero = refl
    ... | suc _ with registered l s
    ...   | false = refl
    ...   | true = refl

    -- A size-mismatch flag at a different client leaves the target healthy flag alone.
    finish-foreign : ∀ l r s → l ≢ q → wire (finishBody l r s) ≡ wire s
    finish-foreign l r s other with bodySize (pt r) ≡ᵇ charge r
    ... | true = refl
    ... | false with l ≟ᵖ q
    ...   | yes same = ⊥-elim (other same)
    ...   | no _ = refl

    -- A body disposition at another peer leaves these wire fields unchanged.
    disposition-foreign : ∀ l r ok s → l ≢ q → wire (bodyDisposition l r ok s) ≡ wire s
    disposition-foreign l r false s other with l ≟ᵖ q
    ... | yes same = ⊥-elim (other same)
    ... | no _ = refl
    disposition-foreign l r true s other with PointMap.lookup (pt r) (ebState (out s))
    ... | just noBody = refl
    ... | just (bodyAcquired _) = finish-foreign l r s other
    ... | nothing = finish-foreign l r s other

    -- A failure flag inserted at another key is invisible at Q.
    mark-foreign : ∀ l s → l ≢ q →
      wire (record s { failing = PeerMap.insert l true (failing s) }) ≡ wire s
    mark-foreign l s other rewrite PeerMap.lookup-insert-other l q true (failing s) other = refl

    -- A newly registered key leaves the wire untouched when it is distinct from Q.
    register-foreign : ∀ l s → l ≢ q →
      wire (record s { registry = registry s ++ (l ∷ [])
        ; holders = PeerMap.insert l 1 (holders s)
        ; clientUp = PeerMap.insert l true (clientUp s) }) ≡ wire s
    register-foreign l s other rewrite PeerMap.lookup-insert-other l q true (clientUp s) other = refl

    -- Stopping a different client changes its running flag and in-flight list.
    stop-foreign : ∀ l s → l ≢ q → wire (record s
      { clientUp = PeerMap.insert l false (clientUp s)
      ; inflight = PeerMap.delete l (inflight s)
      }) ≡ wire s
    stop-foreign l s other
      rewrite PeerMap.lookup-insert-other l q false (clientUp s) other
        | PeerMap.lookup-delete-other l q (inflight s) other = refl

    -- Move a different sender's queue head without changing Q's view.
    pop-foreign : ∀ l r rs s → l ≢ q → wire (record s
      { queue = PeerMap.insert l rs (queue s)
      ; held = PeerMap.insert l (r ∷ []) (held s) }) ≡ wire s
    pop-foreign l r rs s other
      rewrite PeerMap.lookup-insert-other l q rs (queue s) other
        | PeerMap.lookup-insert-other l q (r ∷ []) (held s) other = refl

    -- A send at another key modifies only its held and in-flight maps.
    send-foreign : ∀ l r s → l ≢ q → wire (record s
      { held = PeerMap.delete l (held s)
      ; inflight = enqueue l r (inflight s) }) ≡ wire s
    send-foreign l r s other
      rewrite PeerMap.lookup-delete-other l q (held s) other
        | PeerMap.lookup-insertWith-other (λ new old → old ++ new) l q (r ∷ []) (inflight s) other = refl

    -- A reply at another key removes only its own in-flight head.
    reply-foreign : ∀ l r rs s → l ≢ q → wire (record s
      { inflight = PeerMap.insert l rs (inflight s)
      ; arrived = enqueue l r (arrived s) }) ≡ wire s
    reply-foreign l r rs s other
      rewrite PeerMap.lookup-insert-other l q rs (inflight s) other = refl

    -- Failure removes local stage entries only at the failed key.
    fail-foreign : ∀ l s → l ≢ q → wire
      (record (exitBracket l s)
        { clientUp = PeerMap.insert l false (clientUp s)
        ; held = PeerMap.delete l (held s)
        ; inflight = PeerMap.delete l (inflight s)
        ; arrived = PeerMap.delete l (arrived s)
        ; writing = PeerMap.delete l (writing s)
        ; written = PeerMap.delete l (written s)
        ; failing = PeerMap.delete l (failing s)
        }) ≡ wire s
    fail-foreign l s other
      rewrite PeerMap.lookup-insert-other l q false (clientUp s) other
        | PeerMap.lookup-delete-other l q (held s) other
        | PeerMap.lookup-delete-other l q (inflight s) other
        | PeerMap.lookup-delete-other l q (failing s) other with holderCount l s
    ... | zero = refl
    ... | suc _ with registered l s
    ...   | true = refl
    ...   | false = refl

    -- The refund leaves the wire unaffected by its accepted or rejected body.
    process-foreign : ∀ {s t l point ok} → l ≢ q → MachineStep s (processBody l point ok) t →
      wire t ≡ wire s
    process-foreign {s} {t} {l} {point} {ok} other eq with lookup′ l (arrived s)
    ... | [] with eq
    ...   | ()
    process-foreign {s} {t} {l} {point} {ok} other eq | r ∷ rs with kind r
    ... | txs _ _ with eq
    ...   | ()
    process-foreign {s} {t} {l} {point} {ok} other eq | r ∷ rs | Req₀.body p′ size bound =
      trans (cong wire (sym (success (does (point ≟ᴾ p′) ∧ wellFormed p′ ∧
        (if ok then bodySize p′ ≤ᵇ bound else not (bodySize p′ ≤ᵇ bound))) eq)))
        (disposition-foreign l r ok (retire l r rs (refundEbRequest l p′ size (out s)) s) other)

    -- Transaction processing only writes or sets a fault at the responding peer.
    txs-foreign : ∀ {s t l point ok} → l ≢ q → MachineStep s (processTxs l point ok) t →
      wire t ≡ wire s
    txs-foreign {s} {t} {l} {point} {ok} other eq with lookup′ l (arrived s)
    ... | [] with eq
    ...   | ()
    txs-foreign {s} {t} {l} {point} {ok} other eq | r ∷ rs with kind r
    ... | Req₀.body _ _ _ with eq
    ...   | ()
    txs-foreign {s} {t} {l} {point} {ok} other eq | r ∷ rs | txs p′ jobs
      with does (point ≟ᴾ p′) ∧ (ok ∨ hasPendingJob p′ jobs (refundTxRequest l (charge r) (out s)))
    ... | false with eq
    ...   | ()
    txs-foreign {s} {t} {l} {point} {ok} other eq | r ∷ rs | txs p′ jobs | true with ok
    ... | true = cong wire (sym (just-injective eq))
    ... | false =
      trans (cong wire (sym (just-injective eq)))
        (mark-foreign l (retire l r rs (refundTxRequest l (charge r) (out s)) s) other)


  -- Other lifetimes' actions preserve Q's state, as do actions outside the wire.
  foreign-keeps : ∀ {s t a} → a ≢ publish → wire-peer a ≢ just q →
    MachineStep s a t → wire t ≡ wire s
  foreign-keeps {s} {a = register l} _ foreign eq with registered l s
  ... | true = cong wire (sym (just-injective eq))
  ... | false with clientUp s l
  ...   | just _ with eq
  ...     | ()
  foreign-keeps {s} {a = register l} _ foreign eq | false | nothing =
    trans (cong wire (sym (just-injective eq))) (register-foreign l s (λ same → foreign (cong just same)))
  foreign-keeps {s} {a = release l} _ _ eq =
    trans (cong wire (sym (success (registered l s ∧ (0 <ᵇ holderCount l s)) eq))) (exit-keeps l s)
  foreign-keeps {s} {a = exitLater l} _ _ eq =
    trans (cong wire (sym (success (not (registered l s) ∧ (0 <ᵇ holderCount l s)) eq))) (exit-keeps l s)
  foreign-keeps {s} {a = stopClient l} _ foreign eq =
    trans (cong wire (sym (success
      (running l s ∧ not (nonEmpty (lookup′ l (held s))) ∧ not (mustFail l s)) eq)))
      (stop-foreign l s (λ same → foreign (cong just same)))
  foreign-keeps {s} {a = offer l _ _ _} _ _ eq =
    cong wire (sym (success (PeerMap.member l (clientUp s)) eq))
  foreign-keeps {a = focus _} _ _ eq = cong wire (sym (just-injective eq))
  foreign-keeps {a = unfocus _} _ _ eq = cong wire (sym (just-injective eq))
  foreign-keeps {s} {a = prune _} _ _ eq with pendingSweep s
  ... | nothing = cong wire (sym (just-injective eq))
  ... | just _ with eq
  ...   | ()
  foreign-keeps {s} {a = sweepOffers} _ _ eq with pendingSweep s
  ... | just _ = cong wire (sym (just-injective eq))
  ... | nothing with eq
  ...   | ()
  foreign-keeps {s} {a = wake} _ _ eq =
    cong wire (sym (success
      (ready s ∧ not (deciding s) ∧ not (nonEmpty (toPublish s)) ∧ not (nonEmpty (dropsToPublish s))) eq))
  foreign-keeps {s} {a = decide fc pick order} _ _ eq =
    trans (cong wire (sym (success (deciding s) eq)))
      (decide-keeps fc pick order (registry s) (record s { deciding = false }))
  foreign-keeps {a = publish} quiet _ _ = ⊥-elim (quiet refl)
  foreign-keeps {s} {a = pop l} _ foreign eq with l ≟ᵖ q
  ... | yes same = ⊥-elim (foreign (cong just same))
  ... | no other with running l s ∧ not (mustFail l s) | lookup′ l (held s) | lookup′ l (queue s)
  ...   | true | [] | r ∷ rs = trans (cong wire (sym (just-injective eq)))
      (pop-foreign l r rs s other)
  ...   | false | _ | _ with eq
  ...     | ()
  foreign-keeps {s} {a = pop l} _ foreign eq | no _ | true | _ ∷ _ | _ with eq
  ... | ()
  foreign-keeps {s} {a = pop l} _ foreign eq | no _ | true | [] | [] with eq
  ... | ()
  foreign-keeps {s} {a = send l} _ foreign eq with l ≟ᵖ q
  ... | yes same = ⊥-elim (foreign (cong just same))
  ... | no other with running l s ∧ not (mustFail l s) ∧ (pipeUsage l s <ᵇ (1 ⊔ depth)) | lookup′ l (held s)
  ...   | true | r ∷ [] = trans (cong wire (sym (just-injective eq)))
      (send-foreign l r s other)
  ...   | false | _ with eq
  ...     | ()
  foreign-keeps {s} {a = send l} _ foreign eq | no _ | true | [] with eq
  ... | ()
  foreign-keeps {s} {a = send l} _ foreign eq | no _ | true | _ ∷ _ ∷ _ with eq
  ... | ()
  foreign-keeps {s} {a = reply l} _ foreign eq with l ≟ᵖ q
  ... | yes same = ⊥-elim (foreign (cong just same))
  ... | no other with running l s ∧ not (mustFail l s) ∧ not (busy l s) | lookup′ l (inflight s)
  ...   | true | r ∷ rs = trans (cong wire (sym (just-injective eq)))
      (reply-foreign l r rs s other)
  ...   | false | _ with eq
  ...     | ()
  foreign-keeps {s} {a = reply l} _ foreign eq | no _ | true | [] with eq
  ... | ()
  foreign-keeps {s} {t} {processBody l point ok} _ foreign eq =
    process-foreign {s} {t} {l} {point} {ok} (λ same → foreign (cong just same)) eq
  foreign-keeps {s} {t} {processTxs l point ok} _ foreign eq =
    txs-foreign {s} {t} {l} {point} {ok} (λ same → foreign (cong just same)) eq
  foreign-keeps {s} {a = fail l} _ foreign eq =
    trans (cong wire (sym (success (running l s ∨ busy l s ∨ mustFail l s) eq)))
      (fail-foreign l s (λ same → foreign (cong just same)))
  foreign-keeps {s} {a = writeDone l point} _ _ eq with lookup′ l (writing s)
  ... | [] with eq
  ...   | ()
  foreign-keeps {s} {a = writeDone l point} _ _ eq | r ∷ _ =
    cong wire (sym (success (does (point ≟ᴾ pt r)) eq))
  foreign-keeps {s} {a = writeDoneWithJobs l point jobs} _ _ eq with lookup′ l (writing s)
  ... | [] with eq
  ...   | ()
  foreign-keeps {s} {a = writeDoneWithJobs l point jobs} _ _ eq | r ∷ _ =
    cong wire (sym (success (isBodyAt point r ∧ nonEmpty jobs ∧ validPool jobs) eq))
  foreign-keeps {s} {a = settleBody l point} _ foreign eq with PeerMap.lookup l (written s)
  ... | nothing with eq
  ...   | ()
  foreign-keeps {s} {a = settleBody l point} _ foreign eq | just (r , jobs) =
    trans (cong wire (sym (success (isBodyAt point r ∧ needsBody point s) eq)))
      (finish-foreign l r (record s { written = PeerMap.delete l (written s)
        ; ready = true; out = acquireEbBody point jobs (out s) }) (λ same → foreign (cong just same)))
  foreign-keeps {s} {a = settleExtra l point} _ foreign eq with PeerMap.lookup l (written s)
  ... | nothing with eq
  ...   | ()
  foreign-keeps {s} {a = settleExtra l point} _ foreign eq | just (r , _) =
    trans (cong wire (sym (success (isBodyAt point r ∧ not (needsBody point s)) eq)))
      (finish-foreign l r (record s { written = PeerMap.delete l (written s); ready = true })
        (λ same → foreign (cong just same)))
  foreign-keeps {s} {a = settleTxs l point} _ _ eq
    with Maybe.map (λ entry → kind (proj₁ entry)) (PeerMap.lookup l (written s))
  ... | nothing with eq
  ...   | ()
  foreign-keeps {s} {a = settleTxs l point} _ _ eq | just (Req₀.body _ _ _) with eq
  ... | ()
  foreign-keeps {s} {a = settleTxs l point} _ _ eq | just (txs p′ jobs) =
    cong wire (sym (success (does (point ≟ᴾ p′)) eq))

  -- Publication appends its Q-filtered suffix and preserves the other fields.
  publish-wire : ∀ {s t} → MachineStep s publish t →
    wire t ≡ (running q s , mustFail q s ,
      lookup′ q (queue s) ++ filterᵇ (owned q) (toPublish s) ,
      lookup′ q (held s) , lookup′ q (inflight s))
  publish-wire {s} {t} eq with nonEmpty (toPublish s) ∨ nonEmpty (dropsToPublish s)
  ... | false with eq
  ...   | ()
  publish-wire {s} {t} eq | true =
    trans (cong wire (sym (just-injective eq)))
      (cong (λ queue′ → running q s , mustFail q s , queue′ ,
        lookup′ q (held s) , lookup′ q (inflight s)) (published-fifo q (queue s) (toPublish s)))

  -- The append-only effect gives a suffix with no conditions on its shape.
  publish-extends : ∀ {s t} → MachineStep s publish t →
    Σ[ suffix ∈ List Req ] wire t ≡ (running q s , mustFail q s ,
      lookup′ q (queue s) ++ suffix , lookup′ q (held s) , lookup′ q (inflight s))
  publish-extends {s} {t} eq = filterᵇ (owned q) (toPublish s) , publish-wire {s} {t} eq
