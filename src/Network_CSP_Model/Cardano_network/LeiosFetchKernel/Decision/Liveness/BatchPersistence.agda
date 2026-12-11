{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.BatchPersistence where

open import Data.Bool using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Membership.Propositional.Properties as Membership
open import Data.Maybe as Maybe using (just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat using (ℕ; zero; suc; _<ᵇ_; _≤ᵇ_; _⊔_; _≡ᵇ_)
open import Data.Product using (_,_; proj₁)
open import Relation.Binary using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; sym; trans; subst)
open import Relation.Nullary using (does)
import Cardano_network.LeiosFetchKernel.Decision.Liveness.MachineParts as MachineParts

-- The shared decision thread can append to a charged batch and only publication consumes it.
module Batch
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

  private
    -- A failed dispatcher guard cannot identify a successor.
    success : ∀ b {s t : St} → (if b then just s else nothing) ≡ just t → s ≡ t
    success true = just-injective
    success false ()

    -- A bracket exit does not touch the unpublished batch.
    exit-batch : ∀ l s → toPublish (exitBracket l s) ≡ toPublish s
    exit-batch l s with holderCount l s
    ... | zero = refl
    ... | suc _ with registered l s
    ...   | false = refl
    ...   | true = refl

    -- Checking the returned body size does not touch the unpublished batch.
    finish-batch : ∀ l r s → toPublish (finishBody l r s) ≡ toPublish s
    finish-batch l r s with bodySize (pt r) ≡ᵇ charge r
    ... | true = refl
    ... | false = refl

    -- Refunding and processing either rendering of a body reply preserve the batch.
    body-disposition-batch : ∀ l r ok s → toPublish (bodyDisposition l r ok s) ≡ toPublish s
    body-disposition-batch l r false s = refl
    body-disposition-batch l r true s with PointMap.lookup (pt r) (ebState (out s))
    ... | just noBody = refl
    ... | just (bodyAcquired _) = finish-batch l r s
    ... | nothing = finish-batch l r s

    -- Read batch preservation from the actual processing guard and disposition.
    body-process-batch : ∀ {s t l p ok} → MachineStep s (processBody l p ok) t →
      toPublish t ≡ toPublish s
    body-process-batch {s} {t} {l} {p} {ok} eq with lookup′ l (arrived s)
    ... | [] with eq
    ...   | ()
    body-process-batch {s} {t} {l} {p} {ok} eq | r ∷ rs with kind r
    ... | txs _ _ with eq
    ...   | ()
    body-process-batch {s} {t} {l} {p} {ok} eq | r ∷ rs | Req₀.body point size bound =
      trans (cong toPublish (sym (success
        (does (p ≟ᴾ point) ∧ wellFormed point ∧
          (if ok then bodySize point ≤ᵇ bound else not (bodySize point ≤ᵇ bound))) eq)))
        (body-disposition-batch l r ok (retire l r rs (refundEbRequest l point size (out s)) s))

    -- Processing transactions only updates the arrived queue and its disposition.
    tx-process-batch : ∀ {s t l p ok} → MachineStep s (processTxs l p ok) t →
      toPublish t ≡ toPublish s
    tx-process-batch {s} {t} {l} {p} {ok} eq with lookup′ l (arrived s)
    ... | [] with eq
    ...   | ()
    tx-process-batch {s} {t} {l} {p} {ok} eq | r ∷ rs with kind r
    ... | Req₀.body _ _ _ with eq
    ...   | ()
    tx-process-batch {s} {t} {l} {p} {ok} eq | r ∷ rs | txs point jobs
      with does (p ≟ᴾ point) ∧ (ok ∨ hasPendingJob point jobs (refundTxRequest l (charge r) (out s)))
    ... | false with eq
    ...   | ()
    tx-process-batch {s} {t} {l} {p} {ok} eq | r ∷ rs | txs point jobs | true with ok
    ... | true = cong toPublish (sym (just-injective eq))
    ... | false = cong toPublish (sym (just-injective eq))

  -- Preserve any predicate of the unpublished batch that is stable under appending.
  module Durable (P : List Req → Set)
    (append-preserves : ∀ {xs} ys → P xs → P (xs ++ ys)) where

    private
      -- Transport the predicate through a preserved batch.
      keep : ∀ {xs ys} → xs ≡ ys → P xs → P ys
      keep = subst P

      -- Decisions fold append-only updates over the registry.
      decision-keeps : ∀ fc pick order peers s →
        P (toPublish s) → P (toPublish (assignAll fc pick order peers s))
      decision-keeps fc pick order [] s active = active
      decision-keeps fc pick order (l ∷ ls) s active
        with assignPeer l (orderOffers (order l) (lookup′ l (offers s))) fc pick (out s)
      ... | after , reqs , drops = decision-keeps fc pick order ls _ (append-preserves (mint l (nextId s) reqs) active)


    -- Any step before publication preserves the append-stable batch predicate.
    preserve : ∀ {s a t} → a ≢ publish → MachineStep s a t →
      P (toPublish s) → P (toPublish t)
    preserve {s} {register l} _ eq active with registered l s
    ... | true = keep (cong toPublish (just-injective eq)) active
    ... | false with clientUp s l
    ...   | nothing = keep (cong toPublish (just-injective eq)) active
    ...   | just _ with eq
    ...     | ()
    preserve {s} {release l} _ eq active =
      keep (trans (sym (exit-batch l s))
        (cong toPublish (success (registered l s ∧ (0 <ᵇ holderCount l s)) eq))) active
    preserve {s} {exitLater l} _ eq active =
      keep (trans (sym (exit-batch l s))
        (cong toPublish (success (not (registered l s) ∧ (0 <ᵇ holderCount l s)) eq))) active
    preserve {s} {stopClient l} _ eq active =
      keep (cong toPublish (success
        (running l s ∧ not (nonEmpty (lookup′ l (held s))) ∧ not (mustFail l s)) eq)) active
    preserve {s} {offer l p b o} _ eq active =
      keep (cong toPublish (success (PeerMap.member l (clientUp s)) eq)) active
    preserve {s} {focus p} _ eq active =
      keep (cong toPublish (just-injective eq)) active
    preserve {s} {unfocus p} _ eq active =
      keep (cong toPublish (just-injective eq)) active
    preserve {s} {prune n} _ eq active with pendingSweep s
    ... | nothing = keep (cong toPublish (just-injective eq)) active
    ... | just _ with eq
    ...   | ()
    preserve {s} {sweepOffers} _ eq active with pendingSweep s
    ... | just _ = keep (cong toPublish (just-injective eq)) active
    ... | nothing with eq
    ...   | ()
    preserve {s} {wake} _ eq active =
      keep (cong toPublish (success
        (ready s ∧ not (deciding s) ∧ not (nonEmpty (toPublish s)) ∧ not (nonEmpty (dropsToPublish s))) eq)) active
    preserve {s} {decide fc pick order} _ eq active =
      keep (cong toPublish (success (deciding s) eq))
        (decision-keeps fc pick order (registry s) (record s { deciding = false }) active)
    preserve {a = publish} quiet _ _ with quiet refl
    ... | ()
    preserve {s} {pop l} _ eq active
      with running l s ∧ not (mustFail l s) | lookup′ l (held s) | lookup′ l (queue s)
    ... | true | [] | _ ∷ _ = keep (cong toPublish (just-injective eq)) active
    ... | false | _ | _ with eq
    ...   | ()
    preserve {s} {pop l} _ eq active | true | _ ∷ _ | _ with eq
    ... | ()
    preserve {s} {pop l} _ eq active | true | [] | [] with eq
    ... | ()
    preserve {s} {send l} _ eq active
      with running l s ∧ not (mustFail l s) ∧ (pipeUsage l s <ᵇ (1 ⊔ depth)) | lookup′ l (held s)
    ... | true | _ ∷ [] = keep (cong toPublish (just-injective eq)) active
    ... | false | _ with eq
    ...   | ()
    preserve {s} {send l} _ eq active | true | [] with eq
    ... | ()
    preserve {s} {send l} _ eq active | true | _ ∷ _ ∷ _ with eq
    ... | ()
    preserve {s} {reply l} _ eq active
      with running l s ∧ not (mustFail l s) ∧ not (busy l s) | lookup′ l (inflight s)
    ... | true | _ ∷ _ = keep (cong toPublish (just-injective eq)) active
    ... | false | _ with eq
    ...   | ()
    preserve {s} {reply l} _ eq active | true | [] with eq
    ... | ()
    preserve {s} {processBody l p ok} {t} _ eq active =
      keep (sym (body-process-batch {s} {t} {l} {p} {ok} eq)) active
    preserve {s} {processTxs l p ok} {t} _ eq active =
      keep (sym (tx-process-batch {s} {t} {l} {p} {ok} eq)) active
    preserve {s} {fail l} _ eq active =
      keep (trans (sym (exit-batch l s))
        (cong toPublish (success (running l s ∨ busy l s ∨ mustFail l s) eq))) active
    preserve {s} {writeDone l p} _ eq active with lookup′ l (writing s)
    ... | [] with eq
    ...   | ()
    preserve {s} {writeDone l p} _ eq active | r ∷ _ =
      keep (cong toPublish (success (does (p ≟ᴾ pt r)) eq)) active
    preserve {s} {writeDoneWithJobs l p jobs} _ eq active with lookup′ l (writing s)
    ... | [] with eq
    ...   | ()
    preserve {s} {writeDoneWithJobs l p jobs} _ eq active | r ∷ _ =
      keep (cong toPublish (success (isBodyAt p r ∧ nonEmpty jobs ∧ validPool jobs) eq)) active
    preserve {s} {settleBody l p} _ eq active with PeerMap.lookup l (written s)
    ... | nothing with eq
    ...   | ()
    preserve {s} {settleBody l p} _ eq active | just (r , jobs) =
      keep (trans (sym (finish-batch l r (record s
        { written = PeerMap.delete l (written s); ready = true; out = acquireEbBody p jobs (out s) })))
        (cong toPublish (success (isBodyAt p r ∧ needsBody p s) eq))) active
    preserve {s} {settleExtra l p} _ eq active with PeerMap.lookup l (written s)
    ... | nothing with eq
    ...   | ()
    preserve {s} {settleExtra l p} _ eq active | just (r , _) =
      keep (trans (sym (finish-batch l r (record s
        { written = PeerMap.delete l (written s); ready = true })))
        (cong toPublish (success (isBodyAt p r ∧ not (needsBody p s)) eq))) active
    preserve {s} {settleTxs l p} _ eq active
      with Maybe.map (λ entry → kind (proj₁ entry)) (PeerMap.lookup l (written s))
    ... | nothing with eq
    ...   | ()
    preserve {s} {settleTxs l p} _ eq active | just (Req₀.body _ _ _) with eq
    ... | ()
    preserve {s} {settleTxs l p} _ eq active | just (txs p′ _) =
      keep (cong toPublish (success (does (p ≟ᴾ p′)) eq)) active


  -- Membership remains durable before publication.
  stays-unpublished : ∀ {s a t r} → a ≢ publish → MachineStep s a t →
    r ∈ toPublish s → r ∈ toPublish t
  stays-unpublished {s} {a} {t} {r} =
    Durable.preserve (r ∈_) (λ _ → Membership.∈-++⁺ˡ) {s} {a} {t}
