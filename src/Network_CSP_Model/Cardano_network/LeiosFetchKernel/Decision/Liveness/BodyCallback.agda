{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.BodyCallback where

open import Data.Bool using (Bool; true; false; not; _∧_; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; _++_)
open import Data.Maybe using (just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat using (ℕ; _≤ᵇ_)
open import Data.Product using (Σ-syntax; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Function using (_∘_)
open import Relation.Binary using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; sym; trans)
open import Relation.Nullary using (does; yes; no; ¬_)
import Cardano_network.LeiosFetchKernel.Decision.Liveness.MachineParts as MachineParts
import Cardano_network.LeiosFetchKernel.Decision.Liveness.ReturnedWrite as ReturnedWrite

-- Follow a single receiver from reply through processing and write return.
module Receiver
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
    using (receiver; receiver-peer; local?; outside-keeps; Returned)

  -- The arrived body is the only occupied receiver slot.
  Arrived : Req → St → Set
  Arrived r s = receiver s ≡ (r ∷ [] , [] , nothing)

  -- The processing step leaves just this body in the writing slot.
  Writing : Req → St → Set
  Writing r s = receiver s ≡ ([] , r ∷ [] , nothing)

  private
    -- Identify the actual result of an enabled dispatcher guard.
    success : ∀ b {s t : St} → (if b then just s else nothing) ≡ just t → s ≡ t
    success true = just-injective
    success false ()

    -- An inactive receiver branch cannot have a transition to a state.
    blocked : ∀ {t : St} → nothing ≡ just t → ⊥
    blocked ()

    -- A callback action belonging to Q identifies the operation and all of its inputs.
    data Own : Act → Set where
      own-reply : Own (reply q)
      own-body : ∀ p′ ok → Own (processBody q p′ ok)
      own-txs : ∀ p′ ok → Own (processTxs q p′ ok)
      own-fail : Own (fail q)
      own-write : ∀ p′ → Own (writeDone q p′)
      own-jobs : ∀ p′ jobs → Own (writeDoneWithJobs q p′ jobs)
      own-first : ∀ p′ → Own (settleBody q p′)
      own-extra : ∀ p′ → Own (settleExtra q p′)
      own-settle-txs : ∀ p′ → Own (settleTxs q p′)

    -- Recover Q's precise callback action from the receiver-key test.
    own : ∀ a → receiver-peer a ≡ just q → Own a
    own (register _) ()
    own (release _) ()
    own (exitLater _) ()
    own (stopClient _) ()
    own (offer _ _ _ _) ()
    own (focus _) ()
    own (unfocus _) ()
    own (prune _) ()
    own sweepOffers ()
    own wake ()
    own (decide _ _ _) ()
    own publish ()
    own (pop _) ()
    own (send _) ()
    own (reply .q) refl = own-reply
    own (processBody .q p′ ok) refl = own-body p′ ok
    own (processTxs .q p′ ok) refl = own-txs p′ ok
    own (fail .q) refl = own-fail
    own (writeDone .q p′) refl = own-write p′
    own (writeDoneWithJobs .q p′ jobs) refl = own-jobs p′ jobs
    own (settleBody .q p′) refl = own-first p′
    own (settleExtra .q p′) refl = own-extra p′
    own (settleTxs .q p′) refl = own-settle-txs p′

    -- Busy guards reject another reply independently of pipeline contents.
    busy-blocks-reply : ∀ {s t} → busy q s ≡ true → MachineStep s (reply q) t → ⊥
    busy-blocks-reply {s} busy′ eq rewrite busy′
      with running q s | mustFail q s | lookup′ q (inflight s)
    ... | true | true | _ = blocked eq
    ... | true | false | _ = blocked eq
    ... | false | _ | _ = blocked eq

    -- An arrived callback makes the receiver busy even before validation.
    arrived-busy : ∀ {s r} → Arrived r s → busy q s ≡ true
    arrived-busy arrived′ rewrite cong proj₁ arrived′ = refl

    -- The unfinished body write keeps the receiver busy.
    writing-busy : ∀ {s r} → Writing r s → busy q s ≡ true
    writing-busy writing′ rewrite cong proj₁ writing′ | cong (proj₁ ∘ proj₂) writing′ = refl

    -- Matching an arrived body to a processing label identifies its point.
    processing-point : ∀ {s t r size bound p′ ok} → Arrived r s →
      kind r ≡ Req₀.body p size bound → MachineStep s (processBody q p′ ok) t → p′ ≡ p
    processing-point {p′ = p′} arrived′ shape eq rewrite cong proj₁ arrived′ | shape with p′ ≟ᴾ p
    ... | yes same = same
    ... | no _ = ⊥-elim (blocked eq)

    -- No callback on the arrived body can consume it before the watched body processing.
    arrival-local : ∀ {s t a r size bound} → Own a → Arrived r s →
      kind r ≡ Req₀.body p size bound → Allowed p q s a →
      ¬ ProcessBody q p (event a) → MachineStep s a t → ⊥
    arrival-local {s} {t} {r = r} own-reply arrived′ _ _ _ =
      busy-blocks-reply {s} {t} (arrived-busy {s} {r} arrived′)
    arrival-local {s} {t} {r = r} {size} {bound} (own-body p′ ok) arrived′ shape _ quiet eq
      with processing-point {s} {t} {r} {size} {bound} {p′} {ok} arrived′ shape eq
    ... | refl = quiet (ok , refl)
    arrival-local (own-txs _ _) arrived′ shape _ _ eq rewrite cong proj₁ arrived′ | shape = blocked eq
    arrival-local own-fail _ _ forbidden _ _ = forbidden refl
    arrival-local (own-write _) arrived′ _ _ _ eq rewrite cong (proj₁ ∘ proj₂) arrived′ = blocked eq
    arrival-local (own-jobs _ _) arrived′ _ _ _ eq rewrite cong (proj₁ ∘ proj₂) arrived′ = blocked eq
    arrival-local (own-first _) arrived′ _ _ _ eq rewrite cong (proj₂ ∘ proj₂) arrived′ = blocked eq
    arrival-local (own-extra _) arrived′ _ _ _ eq rewrite cong (proj₂ ∘ proj₂) arrived′ = blocked eq
    arrival-local (own-settle-txs _) arrived′ _ _ _ eq rewrite cong (proj₂ ∘ proj₂) arrived′ = blocked eq

    -- A body refund does not alter the tracked EB entry.
    refund-keeps : ∀ l point size o → ebState (refundEbRequest l point size o) ≡ ebState o
    refund-keeps l point size o with PeerMap.lookup l (requestedBytes o)
    ... | nothing = refl
    ... | just _ = refl

    -- Refunding and then writing a missing body replaces only its arrived callback.
    enter-writing : ∀ s r size → Arrived r s →
      Writing r (record (retire q r [] (refundEbRequest q p size (out s)) s)
        { writing = enqueue q r (writing s) })
    enter-writing s r size arrived′ with q ≟ᵖ q
    ... | no other = ⊥-elim (other refl)
    ... | yes _ with PeerMap.lookup q (writing s) | cong (proj₁ ∘ proj₂) arrived′
    ...   | nothing | _ = cong (λ token → [] , r ∷ [] , token) (cong (proj₂ ∘ proj₂) arrived′)
    ...   | just [] | _ = cong (λ token → [] , r ∷ [] , token) (cong (proj₂ ∘ proj₂) arrived′)

    -- First writes keep an empty arrival stage and install the returned token.
    finish-write : ∀ s r jobs → lookup′ q (arrived s) ≡ [] →
      Returned r jobs (record s
        { writing = PeerMap.insert q [] (writing s)
        ; written = PeerMap.insert q (r , jobs) (written s)
        })
    finish-write s r jobs arrival with q ≟ᵖ q
    ... | no other = ⊥-elim (other refl)
    ... | yes _ = cong (λ xs → xs , [] , just (r , jobs)) arrival

    -- A plain write action names the point on the actual writing token.
    write-point : ∀ {s t r p′} → Writing r s → MachineStep s (writeDone q p′) t → p′ ≡ pt r
    write-point {r = r} {p′} writing′ eq rewrite cong (proj₁ ∘ proj₂) writing′ with p′ ≟ᴾ pt r
    ... | yes same = same
    ... | no _ = ⊥-elim (blocked eq)

  -- The arrived token persists until the corresponding processing operation fires.
  arrived-stays : ∀ {s t a r size bound} → Arrived r s →
    kind r ≡ Req₀.body p size bound → Allowed p q s a →
    ¬ ProcessBody q p (event a) → MachineStep s a t → Arrived r t
  arrived-stays {s} {t} {a} {r} {size} {bound} arrived′ shape allowed quiet eq with local? a
  ... | yes local = ⊥-elim (arrival-local {s} {t} {a} {r} {size} {bound}
      (own a local) arrived′ shape allowed quiet eq)
  ... | no outside = trans (outside-keeps {s} {t} {a} outside eq) arrived′

  -- Accepting a body at the missing point installs the tracked write callback.
  processed-writes : ∀ {s t r size bound} → Arrived r s →
    kind r ≡ Req₀.body p size bound → pt r ≡ p →
    PointMap.lookup p (ebState (out s)) ≡ just noBody →
    MachineStep s (processBody q p true) t → Writing r t
  processed-writes {s} {t} {r} {size} {bound} arrived′ shape same-point missing eq
    rewrite cong proj₁ arrived′ | shape =
    trans (cong receiver (sym (success
      (does (p ≟ᴾ p) ∧ wellFormed p ∧ (bodySize p ≤ᵇ bound)) eq)))
      (disposition token-missing)
    where
    -- Refunding does not acquire, remove, or evict the EB entry.
    token-missing : PointMap.lookup (pt r) (ebState (refundEbRequest q p size (out s))) ≡ just noBody
    token-missing rewrite same-point | refund-keeps q p size (out s) = missing

    -- A successful verdict enters the write when the token's point is missing.
    disposition : PointMap.lookup (pt r) (ebState (refundEbRequest q p size (out s))) ≡ just noBody →
      Writing r (bodyDisposition q r true (retire q r [] (refundEbRequest q p size (out s)) s))
    disposition still-missing rewrite still-missing = enter-writing s r size arrived′

  -- A plain write return installs the empty local job pool.
  plain-returns : ∀ {s t r p′} → Writing r s → MachineStep s (writeDone q p′) t → Returned r [] t
  plain-returns {s} {t} {r} {p′} writing′ eq rewrite cong (proj₁ ∘ proj₂) writing′ =
    trans (cong receiver (sym (success (does (p′ ≟ᴾ pt r)) eq)))
      (finish-write s r [] (cong proj₁ writing′))

  -- A write return with jobs installs the pool supplied by the actual operation.
  jobs-return : ∀ {s t r p′ jobs} → Writing r s → MachineStep s (writeDoneWithJobs q p′ jobs) t →
    Returned r jobs t
  jobs-return {s} {t} {r} {p′} {jobs} writing′ eq rewrite cong (proj₁ ∘ proj₂) writing′ =
    trans (cong receiver (sym (success (isBodyAt p′ r ∧ nonEmpty jobs ∧ validPool jobs) eq)))
      (finish-write s r jobs (cong proj₁ writing′))

  private
    -- Other operations on the writing receiver either cannot run or return with jobs.
    writing-local : ∀ {s t a r} → Own a → Writing r s → pt r ≡ p → Allowed p q s a →
      a ≢ writeDone q p → MachineStep s a t → Σ[ jobs ∈ JobPool ] Returned r jobs t
    writing-local {s} {t} {r = r} own-reply writing′ _ _ _ eq =
      ⊥-elim (busy-blocks-reply {s} {t} (writing-busy {s} {r} writing′) eq)
    writing-local (own-body _ _) writing′ _ _ _ eq rewrite cong proj₁ writing′ = ⊥-elim (blocked eq)
    writing-local (own-txs _ _) writing′ _ _ _ eq rewrite cong proj₁ writing′ = ⊥-elim (blocked eq)
    writing-local own-fail _ _ forbidden _ _ = ⊥-elim (forbidden refl)
    writing-local {s} {t} {r = r} (own-write p′) writing′ right-point _ quiet eq =
      ⊥-elim (quiet (cong (writeDone q) (trans (write-point {s} {t} {r} {p′} writing′ eq) right-point)))
    writing-local {s} {t} {r = r} (own-jobs p′ jobs) writing′ _ _ _ eq =
      jobs , jobs-return {s} {t} {r} {p′} {jobs} writing′ eq
    writing-local (own-first _) writing′ _ _ _ eq rewrite cong (proj₂ ∘ proj₂) writing′ = ⊥-elim (blocked eq)
    writing-local (own-extra _) writing′ _ _ _ eq rewrite cong (proj₂ ∘ proj₂) writing′ = ⊥-elim (blocked eq)
    writing-local (own-settle-txs _) writing′ _ _ _ eq rewrite cong (proj₂ ∘ proj₂) writing′ = ⊥-elim (blocked eq)

  -- Before the plain return, another step either preserves writing or returns with jobs.
  writing-progress : ∀ {s t a r} → Writing r s → pt r ≡ p → Allowed p q s a →
    a ≢ writeDone q p → MachineStep s a t →
    Writing r t ⊎ (Σ[ jobs ∈ JobPool ] Returned r jobs t)
  writing-progress {s} {t} {a} {r} writing′ named allowed quiet eq with local? a
  ... | yes local = inj₂ (writing-local {s} {t} {a} {r} (own a local) writing′ named allowed quiet eq)
  ... | no outside = inj₁ (trans (outside-keeps {s} {t} {a} outside eq) writing′)

  -- An idle receiver has no local callback action other than a possible peer reply.
  idle-blocks-callback : ∀ {s t a} → receiver s ≡ ([] , [] , nothing) →
    Allowed p q s a → a ≢ reply q → receiver-peer a ≡ just q →
    MachineStep s a t → ⊥
  idle-blocks-callback {s} {t} {a} idle allowed quiet local eq with own a local
  ... | own-reply = quiet refl
  ... | own-fail = allowed refl
  ... | own-body _ _ rewrite cong proj₁ idle = blocked eq
  ... | own-txs _ _ rewrite cong proj₁ idle = blocked eq
  ... | own-write _ rewrite cong (proj₁ ∘ proj₂) idle = blocked eq
  ... | own-jobs _ _ rewrite cong (proj₁ ∘ proj₂) idle = blocked eq
  ... | own-first _ rewrite cong (proj₂ ∘ proj₂) idle = blocked eq
  ... | own-extra _ rewrite cong (proj₂ ∘ proj₂) idle = blocked eq
  ... | own-settle-txs _ rewrite cong (proj₂ ∘ proj₂) idle = blocked eq
