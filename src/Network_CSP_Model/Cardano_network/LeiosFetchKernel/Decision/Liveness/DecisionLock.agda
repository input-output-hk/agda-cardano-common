{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.DecisionLock where

open import Data.Bool using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_)
open import Data.Maybe as Maybe using (just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat using (ℕ; zero; suc; _<ᵇ_; _≤ᵇ_; _⊔_; _≡ᵇ_)
open import Data.Product using (_,_; proj₁)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; sym; trans; subst)
open import Relation.Nullary using (does; Dec; yes; no; ¬_)
import Cardano_network.LeiosFetchKernel.Decision.Liveness.MachineParts as MachineParts

import Cardano_network.LeiosFetchKernel.Decision.Liveness.CheckedProgress as CheckedProgress
import Cardano_network.LeiosFetchKernel.Decision.Liveness.EnabledStages as EnabledStages

-- Once the decision thread holds its lock, witness fairness supplies its next decision.
module Lock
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

  module Scan = CheckedProgress Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
  open EnabledStages Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize using (decide-enabled)
  open import Semantics.LTL.Traces_Based {E = Inst.Events} {I = Inst.Branches} using (LTLᵗ)

  private
    -- A failed dispatcher guard cannot identify a successor.
    success : ∀ b {s t : St} → (if b then just s else nothing) ≡ just t → s ≡ t
    success true = just-injective
    success false ()

    -- A bracket exit does not touch the decision lock.
    exit-lock : ∀ l s → deciding (exitBracket l s) ≡ deciding s
    exit-lock l s with holderCount l s
    ... | zero = refl
    ... | suc _ with registered l s
    ...   | false = refl
    ...   | true = refl

    -- Checking the returned body size does not touch the decision lock.
    finish-lock : ∀ l r s → deciding (finishBody l r s) ≡ deciding s
    finish-lock l r s with bodySize (pt r) ≡ᵇ charge r
    ... | true = refl
    ... | false = refl

    -- Refunding and processing either verdict of a body reply preserve the decision lock.
    body-disposition-lock : ∀ l r ok s → deciding (bodyDisposition l r ok s) ≡ deciding s
    body-disposition-lock l r false s = refl
    body-disposition-lock l r true s with PointMap.lookup (pt r) (ebState (out s))
    ... | just noBody = refl
    ... | just (bodyAcquired _) = finish-lock l r s
    ... | nothing = finish-lock l r s

    -- Read batch preservation from the actual processing guard and disposition.
    body-process-lock : ∀ {s t l p ok} → MachineStep s (processBody l p ok) t →
      deciding t ≡ deciding s
    body-process-lock {s} {t} {l} {p} {ok} eq with lookup′ l (arrived s)
    ... | [] with eq
    ...   | ()
    body-process-lock {s} {t} {l} {p} {ok} eq | r ∷ rs with kind r
    ... | txs _ _ with eq
    ...   | ()
    body-process-lock {s} {t} {l} {p} {ok} eq | r ∷ rs | Req₀.body point size bound =
      trans (cong deciding (sym (success
        (does (p ≟ᴾ point) ∧ wellFormed point ∧
          (if ok then bodySize point ≤ᵇ bound else not (bodySize point ≤ᵇ bound))) eq)))
        (body-disposition-lock l r ok (retire l r rs (refundEbRequest l point size (out s)) s))

    -- Processing transactions only updates the arrived queue and its disposition.
    tx-process-lock : ∀ {s t l p ok} → MachineStep s (processTxs l p ok) t →
      deciding t ≡ deciding s
    tx-process-lock {s} {t} {l} {p} {ok} eq with lookup′ l (arrived s)
    ... | [] with eq
    ...   | ()
    tx-process-lock {s} {t} {l} {p} {ok} eq | r ∷ rs with kind r
    ... | Req₀.body _ _ _ with eq
    ...   | ()
    tx-process-lock {s} {t} {l} {p} {ok} eq | r ∷ rs | txs point jobs
      with does (p ≟ᴾ point) ∧ (ok ∨ hasPendingJob point jobs (refundTxRequest l (charge r) (out s)))
    ... | false with eq
    ...   | ()
    tx-process-lock {s} {t} {l} {p} {ok} eq | r ∷ rs | txs point jobs | true with ok
    ... | true = cong deciding (sym (just-injective eq))
    ... | false = cong deciding (sym (just-injective eq))

    -- Transport the held lock through equality of the lock flag.
    keep : ∀ {x y : Bool} → x ≡ y → x ≡ true → y ≡ true
    keep eq x = trans (sym eq) x

    -- A held lock makes the wake guard false.
    wake-blocked : ∀ {s t} → deciding s ≡ true → MachineStep s wake t → ⊥
    wake-blocked {s} locked eq rewrite locked with ready s
    ... | false with eq
    ...   | ()
    wake-blocked {s} locked eq | true with eq
    ... | ()

  -- Only the decision itself can consume a held decision lock.
  lock-stays : ∀ {s a t} → ¬ Decision (event a) → MachineStep s a t →
    deciding s ≡ true → deciding t ≡ true
  lock-stays {s} {register l} _ eq active with registered l s
  ... | true = keep (cong deciding (just-injective eq)) active
  ... | false with clientUp s l
  ...   | nothing = keep (cong deciding (just-injective eq)) active
  ...   | just _ with eq
  ...     | ()
  lock-stays {s} {release l} _ eq active =
    keep (trans (sym (exit-lock l s))
      (cong deciding (success (registered l s ∧ (0 <ᵇ holderCount l s)) eq))) active
  lock-stays {s} {exitLater l} _ eq active =
    keep (trans (sym (exit-lock l s))
      (cong deciding (success (not (registered l s) ∧ (0 <ᵇ holderCount l s)) eq))) active
  lock-stays {s} {stopClient l} _ eq active =
    keep (cong deciding (success
      (running l s ∧ not (nonEmpty (lookup′ l (held s))) ∧ not (mustFail l s)) eq)) active
  lock-stays {s} {offer l p b o} _ eq active =
    keep (cong deciding (success (PeerMap.member l (clientUp s)) eq)) active
  lock-stays {s} {focus p} _ eq active =
    keep (cong deciding (just-injective eq)) active
  lock-stays {s} {unfocus p} _ eq active =
    keep (cong deciding (just-injective eq)) active
  lock-stays {s} {prune n} _ eq active with pendingSweep s
  ... | nothing = keep (cong deciding (just-injective eq)) active
  ... | just _ with eq
  ...   | ()
  lock-stays {s} {sweepOffers} _ eq active with pendingSweep s
  ... | just _ = keep (cong deciding (just-injective eq)) active
  ... | nothing with eq
  ...   | ()
  lock-stays {s} {wake} {t} _ eq holding = ⊥-elim (wake-blocked {s} {t} holding eq)
  lock-stays {a = decide fc pick order} quiet _ _ = ⊥-elim (quiet (fc , pick , order , refl))
  lock-stays {s} {publish} _ eq holding =
    keep (cong deciding (success (nonEmpty (toPublish s) ∨ nonEmpty (dropsToPublish s)) eq)) holding
  lock-stays {s} {pop l} _ eq active
    with running l s ∧ not (mustFail l s) | lookup′ l (held s) | lookup′ l (queue s)
  ... | true | [] | _ ∷ _ = keep (cong deciding (just-injective eq)) active
  ... | false | _ | _ with eq
  ...   | ()
  lock-stays {s} {pop l} _ eq active | true | _ ∷ _ | _ with eq
  ... | ()
  lock-stays {s} {pop l} _ eq active | true | [] | [] with eq
  ... | ()
  lock-stays {s} {send l} _ eq active
    with running l s ∧ not (mustFail l s) ∧ (pipeUsage l s <ᵇ (1 ⊔ depth)) | lookup′ l (held s)
  ... | true | _ ∷ [] = keep (cong deciding (just-injective eq)) active
  ... | false | _ with eq
  ...   | ()
  lock-stays {s} {send l} _ eq active | true | [] with eq
  ... | ()
  lock-stays {s} {send l} _ eq active | true | _ ∷ _ ∷ _ with eq
  ... | ()
  lock-stays {s} {reply l} _ eq active
    with running l s ∧ not (mustFail l s) ∧ not (busy l s) | lookup′ l (inflight s)
  ... | true | _ ∷ _ = keep (cong deciding (just-injective eq)) active
  ... | false | _ with eq
  ...   | ()
  lock-stays {s} {reply l} _ eq active | true | [] with eq
  ... | ()
  lock-stays {s} {processBody l p ok} {t} _ eq active =
    keep (sym (body-process-lock {s} {t} {l} {p} {ok} eq)) active
  lock-stays {s} {processTxs l p ok} {t} _ eq active =
    keep (sym (tx-process-lock {s} {t} {l} {p} {ok} eq)) active
  lock-stays {s} {fail l} _ eq active =
    keep (trans (sym (exit-lock l s))
      (cong deciding (success (running l s ∨ busy l s ∨ mustFail l s) eq))) active
  lock-stays {s} {writeDone l p} _ eq active with lookup′ l (writing s)
  ... | [] with eq
  ...   | ()
  lock-stays {s} {writeDone l p} _ eq active | r ∷ _ =
    keep (cong deciding (success (does (p ≟ᴾ pt r)) eq)) active
  lock-stays {s} {writeDoneWithJobs l p jobs} _ eq active with lookup′ l (writing s)
  ... | [] with eq
  ...   | ()
  lock-stays {s} {writeDoneWithJobs l p jobs} _ eq active | r ∷ _ =
    keep (cong deciding (success (isBodyAt p r ∧ nonEmpty jobs ∧ validPool jobs) eq)) active
  lock-stays {s} {settleBody l p} _ eq active with PeerMap.lookup l (written s)
  ... | nothing with eq
  ...   | ()
  lock-stays {s} {settleBody l p} _ eq active | just (r , jobs) =
    keep (trans (sym (finish-lock l r (record s
      { written = PeerMap.delete l (written s); ready = true; out = acquireEbBody p jobs (out s) })))
      (cong deciding (success (isBodyAt p r ∧ needsBody p s) eq))) active
  lock-stays {s} {settleExtra l p} _ eq active with PeerMap.lookup l (written s)
  ... | nothing with eq
  ...   | ()
  lock-stays {s} {settleExtra l p} _ eq active | just (r , _) =
    keep (trans (sym (finish-lock l r (record s
      { written = PeerMap.delete l (written s); ready = true })))
      (cong deciding (success (isBodyAt p r ∧ not (needsBody p s)) eq))) active
  lock-stays {s} {settleTxs l p} _ eq active
    with Maybe.map (λ entry → kind (proj₁ entry)) (PeerMap.lookup l (written s))
  ... | nothing with eq
  ...   | ()
  lock-stays {s} {settleTxs l p} _ eq active | just (Req₀.body _ _ _) with eq
  ... | ()
  lock-stays {s} {settleTxs l p} _ eq active | just (txs p′ _) =
    keep (cong deciding (success (does (p ≟ᴾ p′)) eq)) active


  -- A successful wake takes the decision lock.
  wake-locks : ∀ {s t} → MachineStep s wake t → deciding t ≡ true
  wake-locks {s} eq =
    cong deciding (sym (success
      (ready s ∧ not (deciding s) ∧ not (nonEmpty (toPublish s)) ∧ not (nonEmpty (dropsToPublish s))) eq))

  -- A decision event has the native constructor for the locked decision.
  decision? : ∀ a → Dec (Decision (event a))
  decision? (decide fc pick order) = yes (fc , pick , order , refl)
  decision? (register _) = no λ { (_ , _ , _ , ()) }
  decision? (release _) = no λ { (_ , _ , _ , ()) }
  decision? (exitLater _) = no λ { (_ , _ , _ , ()) }
  decision? (stopClient _) = no λ { (_ , _ , _ , ()) }
  decision? (offer _ _ _ _) = no λ { (_ , _ , _ , ()) }
  decision? (focus _) = no λ { (_ , _ , _ , ()) }
  decision? (unfocus _) = no λ { (_ , _ , _ , ()) }
  decision? (prune _) = no λ { (_ , _ , _ , ()) }
  decision? sweepOffers = no λ { (_ , _ , _ , ()) }
  decision? wake = no λ { (_ , _ , _ , ()) }
  decision? publish = no λ { (_ , _ , _ , ()) }
  decision? (pop _) = no λ { (_ , _ , _ , ()) }
  decision? (send _) = no λ { (_ , _ , _ , ()) }
  decision? (reply _) = no λ { (_ , _ , _ , ()) }
  decision? (processBody _ _ _) = no λ { (_ , _ , _ , ()) }
  decision? (processTxs _ _ _) = no λ { (_ , _ , _ , ()) }
  decision? (fail _) = no λ { (_ , _ , _ , ()) }
  decision? (writeDone _ _) = no λ { (_ , _ , _ , ()) }
  decision? (writeDoneWithJobs _ _ _) = no λ { (_ , _ , _ , ()) }
  decision? (settleBody _ _) = no λ { (_ , _ , _ , ()) }
  decision? (settleExtra _ _) = no λ { (_ , _ , _ , ()) }
  decision? (settleTxs _ _) = no λ { (_ , _ , _ , ()) }
