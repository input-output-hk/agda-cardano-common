{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.NoBodyStep where

open import Data.Bool using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; map)
open import Data.Maybe as Maybe using (Maybe; just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat using (ℕ; zero; suc; _<ᵇ_; _⊔_; _≡ᵇ_)
open import Data.Product using (_,_; proj₁)
open import Relation.Binary using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; sym; trans)
open import Relation.Nullary using (does; yes; no; ¬_)
import Cardano_network.LeiosFetchKernel.Decision.Liveness.BodyProcessing as Processing
import Cardano_network.LeiosFetchKernel.Decision.Liveness.DecisionEB as DecisionEB
import Cardano_network.LeiosFetchKernel.Decision.Liveness.MachineParts as MachineParts

-- A checked non-acquisition step retains a missing body.
module Preserve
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
  open DecisionEB.Assignment Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
    using (assign-all-keeps)
  open Processing Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
    using (BodyHeadPoint; process-keeps-target; settlement-keeps-other)

  private
    -- Identify the actual successor of a dispatcher guard.
    from-guard : ∀ {A : Set} b {x y : A} → (if b then just x else nothing) ≡ just y → x ≡ y
    from-guard true = just-injective
    from-guard false ()

    -- Map the guarded successor equality through the missing-body observation.
    observe : ∀ {p s t} → s ≡ t →
      PointMap.lookup p (ebState (out s)) ≡ PointMap.lookup p (ebState (out t))
    observe {p} = cong (λ s → PointMap.lookup p (ebState (out s)))

    -- Exiting a bracket only changes accounting, registration, and the wake signal.
    exit-keeps : ∀ l s → ebState (out (exitBracket l s)) ≡ ebState (out s)
    exit-keeps l s with holderCount l s
    ... | zero = refl
    ... | suc _ with registered l s
    ...   | false = refl
    ...   | true = refl

    -- The advertised size comparison has no effect on tracked point state.
    finish-keeps : ∀ l r s → ebState (out (finishBody l r s)) ≡ ebState (out s)
    finish-keeps l r s with bodySize (pt r) ≡ᵇ charge r
    ... | true = refl
    ... | false = refl

    -- Focusing a point inserts a missing entry only when no entry was present.
    focus-keeps : ∀ point p o → PointMap.lookup p (ebState o) ≡ just noBody →
      PointMap.lookup p (PointMap.insertWith (λ _ old → old) point noBody (ebState o)) ≡ just noBody
    focus-keeps point p o missing with point ≟ᴾ p
    ... | no _ = missing
    ... | yes refl rewrite missing = refl

    -- A1 excludes the deleting branch at the fixed point.
    prune-keeps : ∀ p n o → (slotOf p <ᵇ n) ≡ false →
      PointMap.lookup p (ebState o) ≡ just noBody →
      PointMap.lookup p (ebState (pruneOutstandingToImmTip n o)) ≡ just noBody
    prune-keeps p n o stays missing rewrite stays = missing

    -- Finishing a transaction cannot turn a tracked missing body into a pool.
    tx-settlement-keeps : ∀ l point p ids o → PointMap.lookup p (ebState o) ≡ just noBody →
      PointMap.lookup p (ebState (completeTxRequest l point ids o)) ≡ just noBody
    tx-settlement-keeps l point p ids o missing with point ≟ᴾ p
    ... | no _ = missing
    ... | yes refl rewrite missing = refl

    -- A transaction reply may start a write or set its failure flag after the refund.
    tx-process-keeps : ∀ {s t l p ok} → MachineStep s (processTxs l p ok) t →
      ebState (out t) ≡ ebState (out s)
    tx-process-keeps {s} {l = l} {p} {ok} eq with lookup′ l (arrived s)
    ... | [] with eq
    ...   | ()
    tx-process-keeps {s} {l = l} {p} {ok} eq | r ∷ rest with kind r
    ... | Req₀.body _ _ _ with eq
    ...   | ()
    tx-process-keeps {s} {l = l} {p} {ok} eq | r ∷ rest | txs point jobs
      with does (p ≟ᴾ point) ∧ (ok ∨ hasPendingJob point jobs (refundTxRequest l (charge r) (out s)))
    ... | false with eq
    ...   | ()
    tx-process-keeps {s} {l = l} {p} {ok} eq | r ∷ rest | txs point jobs | true
      with ok | PeerMap.lookup l (requestedBytes (out s))
    ... | false | nothing = cong (λ u → ebState (out u)) (sym (just-injective eq))
    ... | true | nothing = cong (λ u → ebState (out u)) (sym (just-injective eq))
    ... | false | just _ = cong (λ u → ebState (out u)) (sym (just-injective eq))
    ... | true | just _ = cong (λ u → ebState (out u)) (sym (just-injective eq))

  -- A1 preserves P across pruning and A9 excludes rejected processing of P.
  noBody-step : ∀ {p q s a t} → (∀ l → BodyHeadPoint s l) →
    Allowed p q s a → ¬ AcqEb p a → MachineStep s a t →
    PointMap.lookup p (ebState (out s)) ≡ just noBody →
    PointMap.lookup p (ebState (out t)) ≡ just noBody
  noBody-step {p} {s = s} {a = register l} _ _ _ eq missing with registered l s
  ... | true = trans (observe (sym (just-injective eq))) missing
  ... | false with clientUp s l
  ...   | just _ with eq
  ...     | ()
  noBody-step {p} {s = s} {a = register l} _ _ _ eq missing | false | nothing =
    trans (observe (sym (just-injective eq))) missing
  noBody-step {p} {s = s} {a = release l} _ _ _ eq missing =
    trans (observe (sym (from-guard (registered l s ∧ (0 <ᵇ holderCount l s)) eq)))
      (trans (cong (PointMap.lookup p) (exit-keeps l s)) missing)
  noBody-step {p} {s = s} {a = exitLater l} _ _ _ eq missing =
    trans (observe (sym (from-guard (not (registered l s) ∧ (0 <ᵇ holderCount l s)) eq)))
      (trans (cong (PointMap.lookup p) (exit-keeps l s)) missing)
  noBody-step {p} {s = s} {a = stopClient l} _ _ _ eq missing =
    trans (observe (sym (from-guard
      (running l s ∧ not (nonEmpty (lookup′ l (held s))) ∧ not (mustFail l s)) eq))) missing
  noBody-step {p} {s = s} {a = offer l p′ b o} _ _ _ eq missing =
    trans (observe (sym (from-guard (PeerMap.member l (clientUp s)) eq))) missing
  noBody-step {p} {s = s} {a = focus point} _ _ _ eq missing with slotOf point <ᵇ prunedSlot (out s)
  ... | true = trans (observe (sym (just-injective eq))) missing
  ... | false = trans (observe (sym (just-injective eq))) (focus-keeps point p (out s) missing)
  noBody-step {p} {a = unfocus _} _ _ _ eq missing =
    trans (observe (sym (just-injective eq))) missing
  noBody-step {p} {s = s} {a = prune n} _ allowed _ eq missing with pendingSweep s
  ... | just _ with eq
  ...   | ()
  noBody-step {p} {s = s} {a = prune n} _ allowed _ eq missing | nothing
    = trans (observe (sym (just-injective eq))) (prune-keeps p n (out s) allowed missing)
  noBody-step {p} {s = s} {a = sweepOffers} _ _ _ eq missing with pendingSweep s
  ... | nothing with eq
  ...   | ()
  noBody-step {p} {s = s} {a = sweepOffers} _ _ _ eq missing | just _ =
    trans (observe (sym (just-injective eq))) missing
  noBody-step {p} {s = s} {a = wake} _ _ _ eq missing =
    trans (observe (sym (from-guard
      (ready s ∧ not (deciding s) ∧ not (nonEmpty (toPublish s)) ∧ not (nonEmpty (dropsToPublish s))) eq)))
      missing
  noBody-step {p} {s = s} {a = decide fc pick order} _ _ _ eq missing =
    trans (observe (sym (from-guard (deciding s) eq)))
      (trans (cong (PointMap.lookup p)
        (assign-all-keeps fc pick order (registry s) (record s { deciding = false }))) missing)
  noBody-step {p} {s = s} {a = publish} _ _ _ eq missing =
    trans (observe (sym (from-guard (nonEmpty (toPublish s) ∨ nonEmpty (dropsToPublish s)) eq))) missing
  noBody-step {p} {s = s} {a = pop l} _ _ _ eq missing
    with running l s ∧ not (mustFail l s) | lookup′ l (held s) | lookup′ l (queue s)
  ... | true | [] | _ ∷ _ = trans (observe (sym (just-injective eq))) missing
  ... | false | _ | _ with eq
  ...   | ()
  noBody-step {p} {s = s} {a = pop l} _ _ _ eq missing | true | _ ∷ _ | _ with eq
  ... | ()
  noBody-step {p} {s = s} {a = pop l} _ _ _ eq missing | true | [] | [] with eq
  ... | ()
  noBody-step {p} {s = s} {a = send l} _ _ _ eq missing
    with running l s ∧ not (mustFail l s) ∧ (pipeUsage l s <ᵇ (1 ⊔ depth)) | lookup′ l (held s)
  ... | true | _ ∷ [] = trans (observe (sym (just-injective eq))) missing
  ... | false | _ with eq
  ...   | ()
  noBody-step {p} {s = s} {a = send l} _ _ _ eq missing | true | [] with eq
  ... | ()
  noBody-step {p} {s = s} {a = send l} _ _ _ eq missing | true | _ ∷ _ ∷ _ with eq
  ... | ()
  noBody-step {p} {s = s} {a = reply l} _ _ _ eq missing
    with running l s ∧ not (mustFail l s) ∧ not (busy l s) | lookup′ l (inflight s)
  ... | true | _ ∷ _ = trans (observe (sym (just-injective eq))) missing
  ... | false | _ with eq
  ...   | ()
  noBody-step {p} {s = s} {a = reply l} _ _ _ eq missing | true | [] with eq
  ... | ()
  noBody-step {p} {q} {s} {processBody l point ok} {t} coherent allowed _ eq missing =
    trans (process-keeps-target {s} {t} {l} {p} {q} {point} {ok} (coherent l) allowed eq) missing
  noBody-step {p} {s = s} {a = processTxs l point ok} {t} _ _ _ eq missing =
    trans (cong (PointMap.lookup p) (tx-process-keeps {s} {t} {l} {point} {ok} eq)) missing
  noBody-step {p} {s = s} {a = fail l} _ _ _ eq missing =
    trans (observe (sym (from-guard (running l s ∨ busy l s ∨ mustFail l s) eq)))
      (trans (cong (PointMap.lookup p) (exit-keeps l s)) missing)
  noBody-step {p} {s = s} {a = writeDone l point} _ _ _ eq missing with lookup′ l (writing s)
  ... | [] with eq
  ...   | ()
  noBody-step {p} {s = s} {a = writeDone l point} _ _ _ eq missing | r ∷ _ =
    trans (observe (sym (from-guard (does (point ≟ᴾ pt r)) eq))) missing
  noBody-step {p} {s = s} {a = writeDoneWithJobs l point jobs} _ _ _ eq missing
    with lookup′ l (writing s)
  ... | [] with eq
  ...   | ()
  noBody-step {p} {s = s} {a = writeDoneWithJobs l point jobs} _ _ _ eq missing | r ∷ _ =
    trans (observe (sym (from-guard (isBodyAt point r ∧ nonEmpty jobs ∧ validPool jobs) eq))) missing
  noBody-step {p} {s = s} {a = settleBody l point} {t} _ _ absent eq missing =
    trans (settlement-keeps-other {s} {t} {l} {point} {p} (λ { refl → absent (l , refl) }) eq) missing
  noBody-step {p} {s = s} {a = settleExtra l point} _ _ _ eq missing with PeerMap.lookup l (written s)
  ... | nothing with eq
  ...   | ()
  noBody-step {p} {s = s} {a = settleExtra l point} _ _ _ eq missing | just (r , _) =
    trans (observe (sym (from-guard (isBodyAt point r ∧ not (needsBody point s)) eq)))
      (trans (cong (PointMap.lookup p) (finish-keeps l r
        (record s { written = PeerMap.delete l (written s) ; ready = true }))) missing)
  noBody-step {p} {s = s} {a = settleTxs l point} _ _ _ eq missing
    with Maybe.map (λ entry → kind (proj₁ entry)) (PeerMap.lookup l (written s))
  ... | nothing with eq
  ...   | ()
  noBody-step {p} {s = s} {a = settleTxs l point} _ _ _ eq missing | just (Req₀.body _ _ _) with eq
  ... | ()
  noBody-step {p} {s = s} {a = settleTxs l point} _ _ _ eq missing | just (txs point′ jobs) =
    trans (observe (sym (from-guard (does (point ≟ᴾ point′)) eq)))
      (tx-settlement-keeps l point′ p (Data.List.map proj₁ jobs) (out s) missing)
