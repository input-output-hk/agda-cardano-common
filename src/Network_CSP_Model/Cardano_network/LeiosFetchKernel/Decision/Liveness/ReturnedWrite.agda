{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.ReturnedWrite where

open import Data.Bool using (Bool; false; true; not; _∧_; _∨_; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; map)
open import Data.Maybe as Maybe using (Maybe; just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat using (ℕ; zero; suc; _<ᵇ_; _≤ᵇ_; _⊔_; _≡ᵇ_)
open import Data.Product using (_,_; _×_; proj₁; proj₂)
open import Function using (_∘_)
open import Relation.Binary using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂; sym; trans; subst)
open import Relation.Nullary using (Dec; does; yes; no; ¬_)
import Cardano_network.LeiosFetchKernel.Decision.Liveness.MachineParts as MachineParts

-- Study the receiver stages protected by one returned body write.
module Callback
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

  -- The three receiver slots protected by the returned write.
  Receiver : Set
  Receiver = List Req × List Req × Maybe (Req × JobPool)

  -- Observe the receiver slots of the target client.
  receiver : St → Receiver
  receiver s = lookup′ q (arrived s) , lookup′ q (writing s) , PeerMap.lookup q (written s)

  -- A returned body write can occupy the receiver while arrival and writing are empty.
  Returned : Req → JobPool → St → Set
  Returned r jobs s = receiver s ≡ ([] , [] , just (r , jobs))

  private
    -- Recover the result of a dispatcher guard.
    success : ∀ b {s t : St} → (if b then just s else nothing) ≡ just t → s ≡ t
    success true = just-injective
    success false ()

    -- Apply the exact dispatcher successor equality to the receiver projection.
    observe : ∀ {s t} → s ≡ t → receiver s ≡ receiver t
    observe = cong receiver

    -- Exiting a bracket preserves all receiver maps even at the exiting peer.
    exit-keeps : ∀ l s → receiver (exitBracket l s) ≡ receiver s
    exit-keeps l s with holderCount l s
    ... | zero = refl
    ... | suc _ with registered l s
    ...   | false = refl
    ...   | true = refl

    -- A size check affects lifetime health only.
    finish-keeps : ∀ l r s → receiver (finishBody l r s) ≡ receiver s
    finish-keeps l r s with bodySize (pt r) ≡ᵇ charge r
    ... | true = refl
    ... | false = refl

    -- Dropping the write token of a different peer cannot affect this receiver.
    finish-other : ∀ l s → l ≢ q →
      receiver (record s { written = PeerMap.delete l (written s); ready = true }) ≡ receiver s
    finish-other l s other with l ≟ᵖ q
    ... | yes eq = ⊥-elim (other eq)
    ... | no _ = refl

    -- Retiring an arrived request at another peer leaves these receiver maps unchanged.
    retire-other : ∀ l r rs o s → l ≢ q → receiver (retire l r rs o s) ≡ receiver s
    retire-other l r rs o s other with l ≟ᵖ q
    ... | yes eq = ⊥-elim (other eq)
    ... | no _ = refl

    -- Enqueuing into the writing stage of another peer does not alter these receiver maps.
    enqueue-writing-other : ∀ l r s → l ≢ q →
      receiver (record s { writing = enqueue l r (writing s) }) ≡ receiver s
    enqueue-writing-other l r s other with l ≟ᵖ q
    ... | yes eq = ⊥-elim (other eq)
    ... | no _ = refl

    -- Either body disposition preserves this receiver when invoked at a distinct lifetime.
    body-other : ∀ l r ok s → l ≢ q → receiver (bodyDisposition l r ok s) ≡ receiver s
    body-other l r false s _ = refl
    body-other l r true s other with PointMap.lookup (pt r) (ebState (out s))
    ... | just noBody = enqueue-writing-other l r s other
    ... | just (bodyAcquired _) = finish-keeps l r s
    ... | nothing = finish-keeps l r s

    -- A failing distinct lifetime clears its own receiver slots only.
    failure-other : ∀ l s → l ≢ q → receiver
      (record (exitBracket l s)
        { clientUp = PeerMap.insert l false (clientUp s)
        ; held = PeerMap.delete l (held s)
        ; inflight = PeerMap.delete l (inflight s)
        ; arrived = PeerMap.delete l (arrived s)
        ; writing = PeerMap.delete l (writing s)
        ; written = PeerMap.delete l (written s)
        ; failing = PeerMap.delete l (failing s)
        }) ≡ receiver s
    failure-other l s other with l ≟ᵖ q
    ... | yes eq = ⊥-elim (other eq)
    ... | no _ = refl

    -- A present returned token blocks all new reply callbacks at this peer.
    busy-returned : ∀ {s r jobs} → Returned r jobs s → busy q s ≡ true
    busy-returned {s} parked rewrite cong proj₁ parked | cong (proj₁ ∘ proj₂) parked
      | cong (proj₂ ∘ proj₂) parked = refl

    -- A written body matches the label of a settlement only at its own point.
    body-label : ∀ {r size bound p′} → kind r ≡ Req₀.body p size bound →
      isBodyAt p′ r ≡ does (p′ ≟ᴾ p)
    body-label shape rewrite shape = refl

    -- A missing point requires first settlement, ruling out an extra-body settlement.
    missing-needs-body : ∀ {s} → PointMap.lookup p (ebState (out s)) ≡ just noBody →
      needsBody p s ≡ true
    missing-needs-body missing rewrite missing = refl

    -- A body processing action at a distinct peer leaves the receiver untouched.
    body-process-other : ∀ {s t l p′ ok} → l ≢ q → MachineStep s (processBody l p′ ok) t →
      receiver t ≡ receiver s
    body-process-other {s} {t} {l} {p′} {ok} other eq with lookup′ l (arrived s)
    ... | [] with eq
    ...   | ()
    body-process-other {s} {t} {l} {p′} {ok} other eq | r ∷ rs with kind r
    ... | txs _ _ with eq
    ...   | ()
    body-process-other {s} {t} {l} {p′} {ok} other eq | r ∷ rs | Req₀.body point size bound =
      trans (observe (sym (success
        (does (p′ ≟ᴾ point) ∧ wellFormed point ∧
          (if ok then bodySize point ≤ᵇ bound else not (bodySize point ≤ᵇ bound))) eq)))
        (trans (body-other l r ok retired other) (retire-other l r rs refunded s other))
      where
      -- The reply retires its actual charge before starting a write.
      refunded = refundEbRequest l point size (out s)

      -- All changes after retirement concern the processing peer.
      retired = retire l r rs refunded s

    -- Transaction processing at a distinct peer cannot create a callback at Q.
    tx-process-other : ∀ {s t l p′ ok} → l ≢ q → MachineStep s (processTxs l p′ ok) t →
      receiver t ≡ receiver s
    tx-process-other {s} {t} {l} {p′} {ok} other eq with lookup′ l (arrived s)
    ... | [] with eq
    ...   | ()
    tx-process-other {s} {t} {l} {p′} {ok} other eq | r ∷ rs with kind r
    ... | Req₀.body _ _ _ with eq
    ...   | ()
    tx-process-other {s} {t} {l} {p′} {ok} other eq | r ∷ rs | txs point jobs
      with does (p′ ≟ᴾ point) ∧ (ok ∨ hasPendingJob point jobs (refundTxRequest l (charge r) (out s)))
    ... | false with eq
    ...   | ()
    tx-process-other {s} {t} {l} {p′} {ok} other eq | r ∷ rs | txs point jobs | true with ok
    ... | true = trans (observe (sym (just-injective eq)))
        (trans (enqueue-writing-other l r (retire l r rs (refundTxRequest l (charge r) (out s)) s) other)
          (retire-other l r rs (refundTxRequest l (charge r) (out s)) s other))
    ... | false = trans (observe (sym (just-injective eq)))
        (retire-other l r rs (refundTxRequest l (charge r) (out s)) s other)

    -- The decision fold changes the accounting snapshot and the unpublished batch.
    decision-keeps : ∀ fc pick order peers s →
      receiver (assignAll fc pick order peers s) ≡ receiver s
    decision-keeps fc pick order [] s = refl
    decision-keeps fc pick order (l ∷ ls) s
      with assignPeer l (orderOffers (order l) (lookup′ l (offers s))) fc pick (out s)
    ... | after , requests , drops = decision-keeps fc pick order ls _

    -- A reply received at another peer modifies only that peer's arrived queue.
    reply-other : ∀ l r rest s → l ≢ q → receiver
      (record s { inflight = PeerMap.insert l rest (inflight s)
                ; arrived = enqueue l r (arrived s) }) ≡ receiver s
    reply-other l r rest s other with l ≟ᵖ q
    ... | yes eq = ⊥-elim (other eq)
    ... | no _ = refl

    -- A returned write from another peer cannot overwrite the target token.
    write-other : ∀ l r rest jobs s → l ≢ q → receiver
      (record s { writing = PeerMap.insert l rest (writing s)
                ; written = PeerMap.insert l (r , jobs) (written s) }) ≡ receiver s
    write-other l r rest jobs s other with l ≟ᵖ q
    ... | yes eq = ⊥-elim (other eq)
    ... | no _ = refl

    -- The return slot identifies the point named by a first settlement at Q.
    first-point : ∀ {s t r jobs p′ size bound} → Returned r jobs s →
      kind r ≡ Req₀.body p size bound → MachineStep s (settleBody q p′) t → p′ ≡ p
    first-point {r = r} {p′ = p′} {size} {bound} parked shape eq
      rewrite cong (proj₂ ∘ proj₂) parked | body-label {r} {size} {bound} {p′} shape with p′ ≟ᴾ p
    ... | yes same = same
    ... | no _ with eq
    ...   | ()

    -- An unacquired point cannot take the extra-settlement branch at Q.
    no-extra : ∀ {s t r jobs p′ size bound} → Returned r jobs s →
      kind r ≡ Req₀.body p size bound → PointMap.lookup p (ebState (out s)) ≡ just noBody →
      MachineStep s (settleExtra q p′) t → Data.Empty.⊥
    no-extra {s} {r = r} {p′ = p′} {size} {bound} parked shape missing eq
      rewrite cong (proj₂ ∘ proj₂) parked | body-label {r} {size} {bound} {p′} shape with p′ ≟ᴾ p
    ... | no _ with eq
    ...   | ()
    no-extra {s} {r = r} {p′ = p′} {size} {bound} parked shape missing eq | yes refl rewrite missing-needs-body {s} missing
      with eq
    ... | ()

    -- A body return cannot take the transaction-settlement branch at Q.
    no-txs : ∀ {s t r jobs p′ size bound} → Returned r jobs s →
      kind r ≡ Req₀.body p size bound → MachineStep s (settleTxs q p′) t → Data.Empty.⊥
    no-txs parked shape eq rewrite cong (proj₂ ∘ proj₂) parked | shape with eq
    ... | ()

    -- A busy receiver cannot receive another reply.
    no-reply : ∀ {s t r jobs} → Returned r jobs s →
      MachineStep s (reply q) t → Data.Empty.⊥
    no-reply {s} parked eq rewrite busy-returned {s} parked
      with running q s | mustFail q s | lookup′ q (inflight s)
    ... | false | _ | _ with eq
    ...   | ()
    no-reply {s} parked eq | true | false | rest with eq
    ... | ()
    no-reply {s} parked eq | true | true | rest with eq
    ... | ()

    -- With no arrivals there is no body processing step.
    no-body-process : ∀ {s t r jobs p′ ok} → Returned r jobs s →
      MachineStep s (processBody q p′ ok) t → Data.Empty.⊥
    no-body-process parked eq rewrite cong proj₁ parked with eq
    ... | ()

    -- With no arrivals there is no transaction processing step.
    no-tx-process : ∀ {s t r jobs p′ ok} → Returned r jobs s →
      MachineStep s (processTxs q p′ ok) t → Data.Empty.⊥
    no-tx-process parked eq rewrite cong proj₁ parked with eq
    ... | ()

    -- The writing FIFO was consumed by the return, so it cannot return again.
    no-write : ∀ {s t r jobs p′} → Returned r jobs s →
      MachineStep s (writeDone q p′) t → Data.Empty.⊥
    no-write parked eq rewrite cong (proj₁ ∘ proj₂) parked with eq
    ... | ()

    -- Supplying a nonempty local job pool still requires a writing FIFO head.
    no-write-with-jobs : ∀ {s t r jobs p′ pool} → Returned r jobs s →
      MachineStep s (writeDoneWithJobs q p′ pool) t → Data.Empty.⊥
    no-write-with-jobs parked eq rewrite cong (proj₁ ∘ proj₂) parked with eq
    ... | ()

  -- Only these operations can change a lifetime's receive, writing or returned slot.
  receiver-peer : Act → Maybe Peer
  receiver-peer (reply l) = just l
  receiver-peer (processBody l _ _) = just l
  receiver-peer (processTxs l _ _) = just l
  receiver-peer (fail l) = just l
  receiver-peer (writeDone l _) = just l
  receiver-peer (writeDoneWithJobs l _ _) = just l
  receiver-peer (settleBody l _) = just l
  receiver-peer (settleExtra l _) = just l
  receiver-peer (settleTxs l _) = just l
  receiver-peer _ = nothing

  -- Identify operations on the target receiver by the actual peer key.
  local? : ∀ a → Dec (receiver-peer a ≡ just q)
  local? a with receiver-peer a
  ... | nothing = no λ ()
  ... | just l with l ≟ᵖ q
  ...   | yes eq = yes (cong just eq)
  ...   | no other = no (λ eq → other (just-injective eq))

  -- Every action outside the target receiver's operations preserves its three slots.
  outside-keeps : ∀ {s t a} → receiver-peer a ≢ just q → MachineStep s a t →
    receiver t ≡ receiver s
  outside-keeps {s} {a = register l} outside eq with registered l s
  ... | true = observe (sym (just-injective eq))
  ... | false with clientUp s l
  ...   | nothing = observe (sym (just-injective eq))
  ...   | just _ with eq
  ...     | ()
  outside-keeps {s} {a = release l} outside eq =
    trans (observe (sym (success (registered l s ∧ (0 <ᵇ holderCount l s)) eq)))
      (exit-keeps l s)
  outside-keeps {s} {a = exitLater l} outside eq =
    trans (observe (sym (success (not (registered l s) ∧ (0 <ᵇ holderCount l s)) eq)))
      (exit-keeps l s)
  outside-keeps {s} {a = stopClient l} outside eq =
    observe (sym (success
      (running l s ∧ not (nonEmpty (lookup′ l (held s))) ∧ not (mustFail l s)) eq))

  outside-keeps {s} {a = offer l _ _ _} outside eq =
    observe (sym (success (PeerMap.member l (clientUp s)) eq))

  outside-keeps {a = focus _} outside eq =
    observe (sym (just-injective eq))

  outside-keeps {a = unfocus _} outside eq =
    observe (sym (just-injective eq))

  outside-keeps {s} {a = prune _} outside eq with pendingSweep s
  ... | nothing = observe (sym (just-injective eq))
  ... | just _ with eq
  ...   | ()
  outside-keeps {s} {a = sweepOffers} outside eq with pendingSweep s
  ... | just _ = observe (sym (just-injective eq))
  ... | nothing with eq
  ...   | ()
  outside-keeps {s} {a = wake} outside eq =
    observe (sym (success
      (ready s ∧ not (deciding s) ∧ not (nonEmpty (toPublish s)) ∧ not (nonEmpty (dropsToPublish s))) eq))

  outside-keeps {s} {a = decide fc pick order} outside eq =
    trans (observe (sym (success (deciding s) eq)))
      (decision-keeps fc pick order (registry s) (record s { deciding = false }))
  outside-keeps {s} {a = publish} outside eq =
    observe (sym (success (nonEmpty (toPublish s) ∨ nonEmpty (dropsToPublish s)) eq))

  outside-keeps {s} {a = pop l} outside eq
    with running l s ∧ not (mustFail l s) | lookup′ l (held s) | lookup′ l (queue s)
  ... | true | [] | _ ∷ _ = observe (sym (just-injective eq))
  ... | false | _ | _ with eq
  ...   | ()
  outside-keeps {s} {a = pop l} outside eq | true | _ ∷ _ | _ with eq
  ... | ()
  outside-keeps {s} {a = pop l} outside eq | true | [] | [] with eq
  ... | ()
  outside-keeps {s} {a = send l} outside eq
    with running l s ∧ not (mustFail l s) ∧ (pipeUsage l s <ᵇ (1 ⊔ depth)) | lookup′ l (held s)
  ... | true | _ ∷ [] = observe (sym (just-injective eq))
  ... | false | _ with eq
  ...   | ()
  outside-keeps {s} {a = send l} outside eq | true | [] with eq
  ... | ()
  outside-keeps {s} {a = send l} outside eq | true | _ ∷ _ ∷ _ with eq
  ... | ()
  outside-keeps {s} {t} {reply l} outside eq with l ≟ᵖ q
  ... | yes eq′ = ⊥-elim (outside (cong just eq′))
  ... | no other with running l s ∧ not (mustFail l s) ∧ not (busy l s) | lookup′ l (inflight s)
  ...   | true | rq ∷ rs = trans (observe (sym (just-injective eq)))
      (reply-other l rq rs s other)
  ...   | false | _ with eq
  ...     | ()
  outside-keeps {s} {t} {reply l} outside eq | no other | true | [] with eq
  ... | ()
  outside-keeps {s} {t} {processBody l p′ ok} outside eq with l ≟ᵖ q
  ... | yes eq′ = ⊥-elim (outside (cong just eq′))
  ... | no other = body-process-other {s} {t} {l} {p′} {ok} other eq
  outside-keeps {s} {t} {processTxs l p′ ok} outside eq with l ≟ᵖ q
  ... | yes eq′ = ⊥-elim (outside (cong just eq′))
  ... | no other = tx-process-other {s} {t} {l} {p′} {ok} other eq
  outside-keeps {s} {a = fail l} outside eq =
    trans (observe (sym (success (running l s ∨ busy l s ∨ mustFail l s) eq)))
      (failure-other l s (λ same → outside (cong just same)))
  outside-keeps {s} {t} {writeDone l p′} outside eq with l ≟ᵖ q
  ... | yes eq′ = ⊥-elim (outside (cong just eq′))
  ... | no other with lookup′ l (writing s)
  ...   | rq ∷ rs = trans (observe (sym (success (does (p′ ≟ᴾ pt rq)) eq)))
      (write-other l rq rs [] s other)
  ...   | [] with eq
  ...     | ()
  outside-keeps {s} {t} {writeDoneWithJobs l p′ pool} outside eq with l ≟ᵖ q
  ... | yes eq′ = ⊥-elim (outside (cong just eq′))
  ... | no other with lookup′ l (writing s)
  ...   | rq ∷ rs = trans (observe (sym (success (isBodyAt p′ rq ∧ nonEmpty pool ∧ validPool pool) eq)))
      (write-other l rq rs pool s other)
  ...   | [] with eq
  ...     | ()
  outside-keeps {s} {t} {settleBody l p′} outside eq
    with l ≟ᵖ q
  ... | yes eq′ = ⊥-elim (outside (cong just eq′))
  outside-keeps {s} {t} {settleBody l p′} outside eq | no other
    with PeerMap.lookup l (written s)
  ... | nothing with eq
  ...   | ()
  outside-keeps {s} {t} {settleBody l p′} outside eq | no other | just (rq , pool) =
    trans (observe (sym (success (isBodyAt p′ rq ∧ needsBody p′ s) eq)))
      (trans (finish-keeps l rq (record updated { written = PeerMap.delete l (written s); ready = true }))
        (finish-other l updated other))
    where
    -- The other point's pool update leaves the receiver projection unchanged.
    updated = record s { out = acquireEbBody p′ pool (out s) }
  outside-keeps {s} {t} {settleExtra l p′} outside eq
    with l ≟ᵖ q
  ... | yes eq′ = ⊥-elim (outside (cong just eq′))
  ... | no other with PeerMap.lookup l (written s)
  ...   | just (rq , _) = trans (observe (sym (success (isBodyAt p′ rq ∧ not (needsBody p′ s)) eq)))
      (trans (finish-keeps l rq (record s { written = PeerMap.delete l (written s); ready = true }))
        (finish-other l s other))
  ...   | nothing with eq
  ...     | ()
  outside-keeps {s} {t} {settleTxs l p′} outside eq
    with l ≟ᵖ q
  ... | yes eq′ = ⊥-elim (outside (cong just eq′))
  ... | no other with Maybe.map (λ entry → kind (proj₁ entry)) (PeerMap.lookup l (written s))
  ...   | just (txs point pool) = trans (observe (sym (success (does (p′ ≟ᴾ point)) eq)))
      (finish-other l
        (record s { out = completeTxRequest l point (Data.List.map proj₁ pool) (out s) }) other)
  ...   | just (Req₀.body _ _ _) with eq
  ...     | ()
  outside-keeps {s} {t} {settleTxs l p′} outside eq | no other | nothing with eq
  ... | ()

  private
    -- A native operation on the parked receiver is impossible before first settlement.
    no-local : ∀ {s t a r jobs size bound} → Returned r jobs s →
      kind r ≡ Req₀.body p size bound → PointMap.lookup p (ebState (out s)) ≡ just noBody →
      Allowed p q s a → ¬ AcqEb p a → receiver-peer a ≡ just q →
      MachineStep s a t → ⊥
    no-local {a = register _} _ _ _ _ _ ()
    no-local {a = release _} _ _ _ _ _ ()
    no-local {a = exitLater _} _ _ _ _ _ ()
    no-local {a = stopClient _} _ _ _ _ _ ()
    no-local {a = offer _ _ _ _} _ _ _ _ _ ()
    no-local {a = focus _} _ _ _ _ _ ()
    no-local {a = unfocus _} _ _ _ _ _ ()
    no-local {a = prune _} _ _ _ _ _ ()
    no-local {a = sweepOffers} _ _ _ _ _ ()
    no-local {a = wake} _ _ _ _ _ ()
    no-local {a = decide _ _ _} _ _ _ _ _ ()
    no-local {a = publish} _ _ _ _ _ ()
    no-local {a = pop _} _ _ _ _ _ ()
    no-local {a = send _} _ _ _ _ _ ()
    no-local {s} {t} {reply .q} {r} {jobs} token _ _ _ _ refl =
      no-reply {s} {t} {r} {jobs} token
    no-local {s} {t} {processBody .q p′ ok} {r} {jobs} token _ _ _ _ refl =
      no-body-process {s} {t} {r} {jobs} {p′} {ok} token
    no-local {s} {t} {processTxs .q p′ ok} {r} {jobs} token _ _ _ _ refl =
      no-tx-process {s} {t} {r} {jobs} {p′} {ok} token
    no-local {a = fail .q} _ _ _ forbidden _ refl _ = forbidden refl
    no-local {s} {t} {writeDone .q p′} {r} {jobs} token _ _ _ _ refl =
      no-write {s} {t} {r} {jobs} {p′} token
    no-local {s} {t} {writeDoneWithJobs .q p′ pool} {r} {jobs} token _ _ _ _ refl =
      no-write-with-jobs {s} {t} {r} {jobs} {p′} {pool} token
    no-local {s} {t} {settleBody .q p′} {r} {jobs} {size} {bound} token body-kind _ _ quiet refl eq
      with first-point {s} {t} {r} {jobs} {p′} {size} {bound} token body-kind eq
    ... | refl = quiet (q , refl)
    no-local {s} {t} {settleExtra .q p′} {r} {jobs} {size} {bound} token body-kind missing _ _ refl =
      no-extra {s} {t} {r} {jobs} {p′} {size} {bound} token body-kind missing
    no-local {s} {t} {settleTxs .q p′} {r} {jobs} {size} {bound} token body-kind _ _ _ refl =
      no-txs {s} {t} {r} {jobs} {p′} {size} {bound} token body-kind

  -- A2, A9 and the missing point protect a returned body from competing operations.
  returned-stays : ∀ {s t a r jobs size bound} → Returned r jobs s →
    kind r ≡ Req₀.body p size bound → PointMap.lookup p (ebState (out s)) ≡ just noBody →
    Allowed p q s a → ¬ AcqEb p a → MachineStep s a t → Returned r jobs t
  returned-stays {s} {t} {a} {r} {jobs} {size} {bound} token shape missing allowed quiet eq with local? a
  ... | no outside = trans (outside-keeps {s} {t} {a} outside eq) token
  ... | yes here = ⊥-elim (no-local {s} {t} {a} {r} {jobs} {size} {bound} token shape missing allowed quiet here eq)
