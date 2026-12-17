{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.PipelinePlacement where

open import Data.Bool using (Bool; false; true; not; _∧_; _∨_; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; filterᵇ)
open import Data.List.Properties using (∷-injectiveˡ)
open import Data.Maybe using (just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat using (ℕ; _<ᵇ_; _⊔_)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function using (_∘_)
open import Relation.Binary using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; sym; trans)
open import Relation.Nullary using (Dec; yes; no)
import Cardano_network.LeiosFetchKernel.Decision.Liveness.BodyCallback as BodyCallback
import Cardano_network.LeiosFetchKernel.Decision.Liveness.EnabledStages as EnabledStages
import Cardano_network.LeiosFetchKernel.Decision.Liveness.MachineParts as MachineParts
import Cardano_network.LeiosFetchKernel.Decision.Liveness.Publication as Publication
import Cardano_network.LeiosFetchKernel.Decision.Liveness.ReturnedWrite as ReturnedWrite
import Cardano_network.LeiosFetchKernel.Decision.Liveness.WireEffects as WireEffects

-- Track the request at the head of the sender's progression to reply.
module Pipeline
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
  open EnabledStages Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
    using (pop-enabled; send-enabled; reply-enabled)
  open Publication.Stage Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
    using (is-publication?)
  open WireEffects.Wire Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize p q
  open import Cardano_network.LeiosFetchKernel.Decision.Liveness.WaitingParts as WaitingParts
  open WaitingParts.FIFO Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize using (owned)
  open ReturnedWrite.Callback Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize p q
    using (receiver; receiver-peer; outside-keeps)
  open BodyCallback.Receiver Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize p q
    using (Arrived; idle-blocks-callback)
  open import Semantics.LTL.Fairness {E = Inst.Events} {I = Inst.Branches} using (WEnabled)

  -- The three sender service obligations for the tracked body.
  data Placement : Set where
    queued held′ sent : Placement

  -- The position constrains the target token while allowing irrelevant suffixes.
  data Position (r : Req) : Placement → View → Set where
    in-queue : ∀ {rs} → Position r queued (true , false , r ∷ rs , [] , [])
    in-hand : ∀ {qs} → Position r held′ (true , false , qs , r ∷ [] , [])
    in-flight : ∀ {qs hs rs} → Position r sent (true , false , qs , hs , r ∷ rs)

  -- Each pending service requires a healthy sender and an idle receiver.
  Ready : Req → Placement → St → Set
  Ready r phase s = (Σ[ view ∈ View ] Position r phase view × (wire s ≡ view)) ×
    (receiver s ≡ ([] , [] , nothing))

  -- The exact operation needed to leave this stage.
  service : Placement → Act
  service queued = pop q
  service held′ = send q
  service sent = reply q

  private
    -- Project the in-flight FIFO from the wire observation.
    flight-of : View → List Req
    flight-of = proj₂ ∘ proj₂ ∘ proj₂ ∘ proj₂

    -- Project the held slot from the wire observation.
    held-of : View → List Req
    held-of = proj₁ ∘ proj₂ ∘ proj₂ ∘ proj₂

    -- Project the current queue from the wire observation.
    queue-of : View → List Req
    queue-of = proj₁ ∘ proj₂ ∘ proj₂

    -- Read the running flag of any one of the three healthy positions.
    position-up : ∀ {r phase view} → Position r phase view → proj₁ view ≡ true
    position-up in-queue = refl
    position-up in-hand = refl
    position-up in-flight = refl

    -- Identify the successful dispatcher result.
    success : ∀ b {s t : St} → (if b then just s else nothing) ≡ just t → s ≡ t
    success true = just-injective
    success false ()

    -- An inactive branch cannot give a dispatcher successor.
    impossible : ∀ {t : St} → nothing ≡ just t → ⊥
    impossible ()

    -- Transport both observations through an action preserving their projections.
    same : ∀ {r phase s t} → wire t ≡ wire s → receiver t ≡ receiver s →
      Ready r phase s → Ready r phase t
    same wire-eq recv-eq ((v , position , from) , idle) =
      (v , position , trans wire-eq from) , trans recv-eq idle

    -- Registration with a running flag cannot begin a fresh lifetime of the same key.
    register-keeps : ∀ {s t} → running q s ≡ true → MachineStep s (register q) t → wire t ≡ wire s
    register-keeps {s} up eq with registered q s
    ... | true = cong wire (sym (just-injective eq))
    ... | false with clientUp s q | up
    ...   | nothing | ()
    ...   | just _ | _ = ⊥-elim (impossible eq)

    -- Changing the sender queue by appending a suffix preserves every tracked position.
    publication-position : ∀ {r phase s t} → MachineStep s publish t → Ready r phase s → Ready r phase t
    publication-position {r} {phase} {s} {t} eq ((v , pos , view) , idle)
      with publish-extends {s} {t} eq
    ... | added , wire-eq =
      queue-extended pos (trans wire-eq (cong (append-queue added) view)) ,
      trans (outside-keeps {s} {t} {publish} (λ ()) eq) idle
      where
      -- Extend only the queue projection of a wire view.
      append-queue : List Req → View → View
      append-queue suffix (up , healthy , qs , hs , fs) = up , healthy , qs ++ suffix , hs , fs

      -- Appending to a queue cannot pass its existing head.
      queue-extended : ∀ {v′} → Position r phase v′ → wire t ≡ append-queue added v′ →
        Σ[ dst ∈ View ] Position r phase dst × (wire t ≡ dst)
      queue-extended in-queue proof = _ , in-queue , proof
      queue-extended in-hand proof = _ , in-hand , proof
      queue-extended in-flight proof = _ , in-flight , proof

    -- Invert a local pop at its current queue and held slots.
    pop-view : ∀ {s t} → MachineStep s (pop q) t →
      Σ[ u ∈ Req ] Σ[ rs ∈ List Req ]
      (lookup′ q (held s) ≡ []) × (lookup′ q (queue s) ≡ u ∷ rs) ×
      (wire t ≡ (running q s , mustFail q s , rs , u ∷ [] , lookup′ q (inflight s)))
    pop-view {s} {t} eq with running q s ∧ not (mustFail q s)
      | lookup′ q (held s) in h | lookup′ q (queue s) in z
    ... | true | [] | u ∷ rs = u , rs , refl , refl , trans (cong wire (sym (just-injective eq))) (updated u rs)
      where
      -- Moving the head does not change the flags or in-flight requests.
      updated : ∀ r remaining → wire (record s
        { queue = PeerMap.insert q remaining (queue s)
        ; held = PeerMap.insert q (r ∷ []) (held s) }) ≡
        (running q s , mustFail q s , remaining , r ∷ [] , lookup′ q (inflight s))
      updated r remaining rewrite PeerMap.lookup-insert-same q remaining (queue s)
        | PeerMap.lookup-insert-same q (r ∷ []) (held s) = refl
    ... | false | _ | _ = ⊥-elim (impossible eq)
    ... | true | _ ∷ _ | _ = ⊥-elim (impossible eq)
    ... | true | [] | [] = ⊥-elim (impossible eq)

    -- Enqueueing a request on Q's pipeline appends it after existing in-flight requests.
    flight-enqueue : ∀ s r → lookup′ q (enqueue q r (inflight s)) ≡ lookup′ q (inflight s) ++ (r ∷ [])
    flight-enqueue s r with q ≟ᵖ q
    ... | no other = ⊥-elim (other refl)
    ... | yes _ with inflight s q
    ...   | nothing = refl
    ...   | just _ = refl

    -- Invert a local send at its actual held slot.
    send-view : ∀ {s t} → MachineStep s (send q) t →
      Σ[ u ∈ Req ] (lookup′ q (held s) ≡ u ∷ []) ×
      (wire t ≡ (running q s , mustFail q s , lookup′ q (queue s) , [] ,
        lookup′ q (inflight s) ++ (u ∷ [])))
    send-view {s} {t} eq
      with running q s ∧ not (mustFail q s) ∧ (pipeUsage q s <ᵇ (1 ⊔ depth))
         | lookup′ q (held s) in h
    ... | true | u ∷ [] = u , refl , trans (cong wire (sym (just-injective eq))) (updated u)
      where
      -- Sending empties the held slot and appends to the wire.
      updated : ∀ r → wire (record s
        { held = PeerMap.delete q (held s); inflight = enqueue q r (inflight s) }) ≡
        (running q s , mustFail q s , lookup′ q (queue s) , [] ,
          lookup′ q (inflight s) ++ (r ∷ []))
      updated r rewrite PeerMap.lookup-delete-same q (held s) | flight-enqueue s r = refl
    ... | false | _ = ⊥-elim (impossible eq)
    ... | true | [] = ⊥-elim (impossible eq)
    ... | true | _ ∷ _ ∷ _ = ⊥-elim (impossible eq)

    -- A reply cannot remove a head from an empty in-flight FIFO.
    no-flight-no-reply : ∀ {s t} → lookup′ q (inflight s) ≡ [] → MachineStep s (reply q) t → ⊥
    no-flight-no-reply {s} flight eq rewrite flight with running q s ∧ not (mustFail q s) ∧ not (busy q s)
    ... | true = impossible eq
    ... | false = impossible eq

    -- The local wire operation is one of the sender actions or a receiver callback.
    data OwnWire : Act → Set where
      registering : OwnWire (register q)
      stopping : OwnWire (stopClient q)
      popping : OwnWire (pop q)
      sending : OwnWire (send q)
      replying : OwnWire (reply q)
      callback : ∀ {a} → a ≢ reply q → receiver-peer a ≡ just q → OwnWire a

    -- The local wire key determines the actual operation.
    own-wire : ∀ a → wire-peer a ≡ just q → OwnWire a
    own-wire (register .q) refl = registering
    own-wire (stopClient .q) refl = stopping
    own-wire (pop .q) refl = popping
    own-wire (send .q) refl = sending
    own-wire (reply .q) refl = replying
    own-wire (release _) ()
    own-wire (exitLater _) ()
    own-wire (offer _ _ _ _) ()
    own-wire (focus _) ()
    own-wire (unfocus _) ()
    own-wire (prune _) ()
    own-wire sweepOffers ()
    own-wire wake ()
    own-wire (decide _ _ _) ()
    own-wire publish ()
    own-wire (processBody _ _ _) eq = callback (λ ()) eq
    own-wire (processTxs _ _ _) eq = callback (λ ()) eq
    own-wire (fail _) eq = callback (λ ()) eq
    own-wire (writeDone _ _) eq = callback (λ ()) eq
    own-wire (writeDoneWithJobs _ _ _) eq = callback (λ ()) eq
    own-wire (settleBody _ _) eq = callback (λ ()) eq
    own-wire (settleExtra _ _) eq = callback (λ ()) eq
    own-wire (settleTxs _ _) eq = callback (λ ()) eq

    -- A foreign wire action is also outside Q's receiver.
    foreign-receiver : ∀ a → wire-peer a ≢ just q → receiver-peer a ≢ just q
    foreign-receiver (register _) _ ()
    foreign-receiver (stopClient _) _ ()
    foreign-receiver (pop _) _ ()
    foreign-receiver (send _) _ ()
    foreign-receiver (release _) _ ()
    foreign-receiver (exitLater _) _ ()
    foreign-receiver (offer _ _ _ _) _ ()
    foreign-receiver (focus _) _ ()
    foreign-receiver (unfocus _) _ ()
    foreign-receiver (prune _) _ ()
    foreign-receiver sweepOffers _ ()
    foreign-receiver wake _ ()
    foreign-receiver (decide _ _ _) _ ()
    foreign-receiver publish _ ()
    foreign-receiver (reply _) ne = ne
    foreign-receiver (processBody _ _ _) ne = ne
    foreign-receiver (processTxs _ _ _) ne = ne
    foreign-receiver (fail _) ne = ne
    foreign-receiver (writeDone _ _) ne = ne
    foreign-receiver (writeDoneWithJobs _ _ _) ne = ne
    foreign-receiver (settleBody _ _) ne = ne
    foreign-receiver (settleExtra _ _) ne = ne
    foreign-receiver (settleTxs _ _) ne = ne

    -- Decide whether the action belongs to the target sender or receiver key.
    local-wire? : ∀ a → Dec (wire-peer a ≡ just q)
    local-wire? a with wire-peer a
    ... | nothing = no λ ()
    ... | just l with l ≟ᵖ q
    ...   | yes eq = yes (cong just eq)
    ...   | no different = no (λ eq → different (just-injective eq))

    -- Maintain the tracked placement through an action of Q that does not serve it.
    local-keeps : ∀ {r phase s t a} → OwnWire a → Ready r phase s →
      Allowed p q s a → a ≢ service phase → MachineStep s a t → Ready r phase t
    local-keeps {r} {phase} {s} {t} registering ready′@((_ , pos , view) , _) _ _ eq =
      same {r} {phase} {s} {t} (register-keeps {s} {t} (trans (cong proj₁ view) (position-up pos)) eq)
        (outside-keeps {s} {t} {register q} (λ ()) eq) ready′
    local-keeps stopping _ forbidden _ _ = ⊥-elim (forbidden refl)
    local-keeps {s = s} {t} {a} (callback no-reply local) (_ , idle) allowed _ eq =
      ⊥-elim (idle-blocks-callback {s} {t} {a} idle allowed no-reply local eq)
    local-keeps popping ((_ , in-queue , _) , _) _ quiet _ = ⊥-elim (quiet refl)
    local-keeps {s = s} {t} popping ((_ , in-hand , view) , _) _ _ eq with pop-view {s} {t} eq
    ... | _ , _ , held-empty′ , _ , _ with trans (sym held-empty′) (cong held-of view)
    ...   | ()
    local-keeps {s = s} {t} popping ((_ , in-flight , view) , idle) _ _ eq with pop-view {s} {t} eq
    ... | u , rs , _ , _ , after =
      (_ , in-flight , trans after (cong (pop-position u rs) view)) ,
      trans (outside-keeps {s} {t} {pop q} (λ ()) eq) idle
      where
      -- Popping in the sent stage leaves the in-flight head alone.
      pop-position : Req → List Req → View → View
      pop-position item rest (up , healthy , _ , _ , flight) =
        up , healthy , rest , item ∷ [] , flight
    local-keeps {s = s} {t} sending ((_ , in-queue , view) , _) _ _ eq with send-view {s} {t} eq
    ... | u , head , _ with trans (sym head) (cong held-of view)
    ...   | ()
    local-keeps sending ((_ , in-hand , _) , _) _ quiet _ = ⊥-elim (quiet refl)
    local-keeps {s = s} {t} sending ((_ , in-flight , view) , idle) _ _ eq with send-view {s} {t} eq
    ... | u , _ , after =
      (_ , in-flight , trans after (cong (send-position u) view)) ,
      trans (outside-keeps {s} {t} {send q} (λ ()) eq) idle
      where
      -- A later send appends after the in-flight head.
      send-position : Req → View → View
      send-position item (up , healthy , qs , _ , flight) =
        up , healthy , qs , [] , flight ++ (item ∷ [])
    local-keeps {s = s} {t} replying ((_ , in-queue , view) , _) _ _ eq =
      ⊥-elim (no-flight-no-reply {s} {t} (cong flight-of view) eq)
    local-keeps {s = s} {t} replying ((_ , in-hand , view) , _) _ _ eq =
      ⊥-elim (no-flight-no-reply {s} {t} (cong flight-of view) eq)
    local-keeps replying ((_ , in-flight , _) , _) _ quiet _ = ⊥-elim (quiet refl)

  -- A different action leaves the tracked sender or wire stage ready.
  ready-stays : ∀ {r phase s t a} → Ready r phase s → Allowed p q s a →
    a ≢ service phase → MachineStep s a t → Ready r phase t
  ready-stays {r} {phase} {s} {t} {a} ready′ allowed quiet eq with is-publication? a
  ... | yes refl = publication-position {r} {phase} {s} {t} eq ready′
  ... | no non-publish with local-wire? a
  ...   | yes local = local-keeps {r} {phase} {s} {t} {a} (own-wire a local) ready′ allowed quiet eq
  ...   | no foreign = same {r} {phase} {s} {t}
    (foreign-keeps {s} {t} {a} non-publish foreign eq)
    (outside-keeps {s} {t} {a} (foreign-receiver a foreign) eq) ready′

  -- The next service action is enabled by the sender shape and healthy flags.
  ready-enabled : ∀ {r phase s} → Ready r phase s → WEnabled (Exact (service phase)) (Sys s)
  ready-enabled {r} {s = s} ((_ , in-queue {rs} , view) , _) =
    pop-enabled {s} {q} {r} {rs} (cong proj₁ view) (cong (proj₁ ∘ proj₂) view)
      (cong held-of view) (cong queue-of view)
  ready-enabled {r} {s = s} ((_ , in-hand , view) , idle) =
    send-enabled {s} {q} {r} (cong proj₁ view) (cong (proj₁ ∘ proj₂) view)
      (cong held-of view) (cong flight-of view)
      (cong proj₁ idle) (cong (proj₁ ∘ proj₂) idle) (cong (proj₂ ∘ proj₂) idle)
  ready-enabled {r} {s = s} ((_ , in-flight {rs = rs} , view) , idle) =
    reply-enabled {s} {q} {r} {rs} (cong proj₁ view) (cong (proj₁ ∘ proj₂) view)
      (cong flight-of view) (cong proj₁ idle) (cong (proj₁ ∘ proj₂) idle) (cong (proj₂ ∘ proj₂) idle)

  -- S3's pop installs the actual head in the previously empty held slot.
  pop-advances : ∀ {r s t} → Ready r queued s → MachineStep s (pop q) t → Ready r held′ t
  pop-advances {r} {s} {t} ((_ , in-queue , view) , idle) eq with pop-view {s} {t} eq
  ... | u , rs , _ , observed-head , after with ∷-injectiveˡ (trans (sym observed-head) (cong queue-of view))
  ...   | refl =
    (_ , in-hand , trans after (cong (updated rs) view)) ,
    trans (outside-keeps {s} {t} {pop q} (λ ()) eq) idle
    where
    -- The popped head becomes the held singleton.
    updated : List Req → View → View
    updated rest (up , healthy , _ , _ , flight) = up , healthy , rest , r ∷ [] , flight

  -- S3's send moves the held request into the first in-flight slot.
  send-advances : ∀ {r s t} → Ready r held′ s → MachineStep s (send q) t → Ready r sent t
  send-advances {r} {s} {t} ((_ , in-hand , view) , idle) eq with send-view {s} {t} eq
  ... | u , observed-head , after with ∷-injectiveˡ (trans (sym observed-head) (cong held-of view))
  ...   | refl =
    (_ , in-flight , trans after (cong updated view)) ,
    trans (outside-keeps {s} {t} {send q} (λ ()) eq) idle
    where
    -- The send appends to the previously empty flight.
    updated : View → View
    updated (up , healthy , qs , _ , flight) = up , healthy , qs , [] , flight ++ (r ∷ [])

  -- S4's reply makes the oldest in-flight request the only arrived callback.
  reply-advances : ∀ {r s t} → Ready r sent s → MachineStep s (reply q) t → Arrived r t
  reply-advances {r} {s} {t} ((_ , in-flight {rs = rs} , view) , idle) eq
    rewrite cong flight-of view with running q s ∧ not (mustFail q s) ∧ not (busy q s)
  ... | false = ⊥-elim (impossible eq)
  ... | true = trans (cong receiver (sym (just-injective eq)))
      (updated (cong proj₁ idle))
    where
    -- Inserting the only arrived callback leaves writing and the return token held-empty′.
    updated : lookup′ q (arrived s) ≡ [] → receiver (record s
      { inflight = PeerMap.insert q rs (inflight s)
      ; arrived = enqueue q r (arrived s) }) ≡ (r ∷ [] , [] , nothing)
    updated absent with q ≟ᵖ q
    ... | no other = ⊥-elim (other refl)
    ... | yes _ with arrived s q | absent
    ...   | nothing | _ = cong (λ w → r ∷ [] , w) (cong proj₂ idle)
    ...   | just [] | _ = cong (λ w → r ∷ [] , w) (cong proj₂ idle)

  -- Before the first publication, the healthy sender and receiver have no pending work.
  Idle : St → Set
  Idle s = (wire s ≡ (true , false , [] , [] , [])) ×
    (receiver s ≡ ([] , [] , nothing))

  -- A checked action other than publication cannot start work for this idle client.
  idle-stays : ∀ {s t a} → Idle s → Allowed p q s a → a ≢ publish →
    MachineStep s a t → Idle t
  idle-stays {s} {t} {a} idle′@(wire-view , recv-view) allowed no-publish eq with local-wire? a
  ... | no foreign =
    trans (foreign-keeps {s} {t} {a} no-publish foreign eq) wire-view ,
    trans (outside-keeps {s} {t} {a} (foreign-receiver a foreign) eq) recv-view
  ... | yes local = local-idle (own-wire a local) eq allowed
    where
    -- The only successful local step at an idle client is another holder registration.
    local-idle : ∀ {action} → OwnWire action → MachineStep s action t →
      Allowed p q s action → Idle t
    local-idle registering move _ =
      trans (register-keeps {s} {t} (cong proj₁ wire-view) move) wire-view ,
      trans (outside-keeps {s} {t} {register q} (λ ()) move) recv-view
    local-idle stopping _ forbidden = ⊥-elim (forbidden refl)
    local-idle popping move _ with pop-view {s} {t} move
    ... | _ , _ , _ , at-head , _ with trans (sym at-head) (cong queue-of wire-view)
    ...   | ()
    local-idle sending move _ with send-view {s} {t} move
    ... | _ , at-head , _ with trans (sym at-head) (cong held-of wire-view)
    ...   | ()
    local-idle replying move _ = ⊥-elim (no-flight-no-reply {s} {t} (cong flight-of wire-view) move)
    local-idle {action} (callback no-reply local) move restriction =
      ⊥-elim (idle-blocks-callback {s} {t} {action} recv-view restriction no-reply local move)

  -- A first published body becomes the queue head of the idle client.
  publish-head : ∀ {s t r rest} → Idle s →
    filterᵇ (owned q) (toPublish s) ≡ r ∷ rest →
    MachineStep s publish t → Ready r queued t
  publish-head {s} {t} {r} {rest} (wire-view , recv-view) first′ eq =
    (_ , in-queue , trans (publish-wire {s} {t} eq)
      (trans (cong (add-queue (filterᵇ (owned q) (toPublish s))) wire-view)
        (cong (λ items → true , false , items , [] , []) first′))) ,
    trans (outside-keeps {s} {t} {publish} (λ ()) eq) recv-view
    where
    -- Publication appends filtered requests after the old sender queue.
    add-queue : List Req → View → View
    add-queue extra (up , healthy , qs , hs , fs) = up , healthy , qs ++ extra , hs , fs
