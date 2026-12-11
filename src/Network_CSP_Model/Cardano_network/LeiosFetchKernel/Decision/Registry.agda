{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Registry where

open import Data.Bool using (Bool; true; false; not; _∧_; _∨_; if_then_else_; T; T?)
open import Data.Bool.ListAction using (any)
open import Data.Char as Char using (Char)
open import Data.String as String using (String; fromList; toList)
import Agda.Builtin.Reflection as R
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; filter; filterᵇ; foldl; map)
import Data.List.Properties as Listₚ
import Data.List.Membership.Propositional.Properties as Mem
import Data.List.Membership.DecPropositional as DecMem
import Data.List.Relation.Unary.All as All
open All using (All)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.Unique.Propositional as Unique
import Data.List.Relation.Unary.Unique.Propositional.Properties as Uniqueₚ
import Data.List.Relation.Binary.Sublist.Propositional as Sub
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; nothing; just; maybe′)
import Data.Maybe as Maybe
import Data.Maybe.Properties as Maybeₚ
open import Data.Nat as Nat using (ℕ; suc; _+_; _≤_; _<ᵇ_; _≤ᵇ_; _⊔_; _≡ᵇ_)
import Data.Nat.Properties as Natₚ
open import Data.Nat.ListAction using (sum)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ-syntax)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Function using (_$_; _∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Binary using (DecidableEquality)
open import Relation.Nullary using (Dec; yes; no; does)

import Cardano_network.LeiosFetchKernel.Decision.Machine as Machine
import Cardano_network.LeiosFetchKernel.Decision.Conservation as Conservation

-- Exhibit the race between a shared bracket's release and publication.
module Witness where
  open Machine ℕ ℕ Nat._≟_ Nat._≟_ (λ n → n) (λ _ → 5000000) 150 (λ _ → true) (λ _ → 4096) public

  private
    -- Use a ChainSync certificate offer with its ledger bound already attached.
    -- Haskell: recordLeiosCertOffer LF/Kernel.hs:337-353
    certOffer : Act
    certOffer = offer 0 7 (just 524288) (bodyAndClosure 4096)

    -- The only offered point is ranked first and no closure jobs are picked.
    chooseBody : Act
    chooseBody = decide (λ _ → just 524288) (λ _ jobs → jobs)
                        (λ _ → (7 , just 524288 , bodyAndClosure 4096) ∷ [])

    -- Compute targets, with success checked by the run below.
    advance : St → Act → St
    advance s a = maybe′ (λ t → t) s (step s a)

    -- LeiosFetch enters the shared bracket.
    clientRegistered : St
    clientRegistered = advance s₀ (register 0)

    -- ChainSync joins the same lifetime and shares the request queue.
    shared : St
    shared = advance clientRegistered (register 0)

    -- The validated announcement takes focus and creates the missing body entry.
    focused7 : St
    focused7 = advance shared (focus 7)

    -- The certificate offer is recorded before the decision consumes readiness.
    offered7 : St
    offered7 = advance focused7 certOffer

    -- The decision loop takes the signal before entering the lock.
    woken : St
    woken = advance offered7 wake

    -- The locked snapshot assigns the body and charges the registered lifetime.
    decided : St
    decided = advance woken chooseBody

    -- ChainSync exits its bracket before the detached decision batch is published.
    revoked : St
    revoked = advance decided (release 0)

    -- LeiosFetch reads the appended request through the queue it already holds.
    popped : St
    popped = advance (advance revoked publish) (pop 0)

  -- The race prefix ends with publication into the removed lifetime's queue.
  wp : List Act
  wp = register 0 ∷ register 0 ∷ focus 7 ∷ certOffer ∷ wake ∷ chooseBody ∷ release 0 ∷ publish ∷ []

  -- The successful publication keeps the removed lifetime's request in its queue.
  tp : St
  tp = advance revoked publish

  -- Immediately before release the body's declared bytes are on the books.
  decision-balance : PeerMap.lookup 0 (requestedBytes (out decided)) ≡ just 4096
  decision-balance = refl

  -- The concrete body's ghost carries its declared bytes.
  request : Req
  request = req 0 0 7 (Req₀.body 7 4096 524288) 4096

  -- Attach either publication or its send extension to the same decision prefix.
  prefix-run : ∀ {w t} → Run revoked w t →
    Run s₀ (register 0 ∷ register 0 ∷ focus 7 ∷ certOffer ∷ wake ∷ chooseBody ∷ release 0 ∷ w) t
  prefix-run tail =
    visibleStep {t = clientRegistered} refl $
    visibleStep {t = shared} refl $
    visibleStep {t = focused7} refl $
    visibleStep {t = offered7} refl $
    visibleStep {t = woken} refl $
    visibleStep {t = decided} refl $
    visibleStep {t = revoked} refl tail

  -- Publication succeeds even after the snapshot lifetime was removed.
  publish-after-release-run : Run s₀ wp tp
  publish-after-release-run = prefix-run (visibleStep {t = tp} refl stop)

  -- The published queue contains exactly the old request.
  published-request : lookup′ 0 (queue tp) ≡ request ∷ []
  published-request = refl

  -- The published witness has no live charge for any of its queued requests.
  queued-uncharged : ∀ r → r ∈ lookup′ 0 (queue tp) → r ∉ live tp
  queued-uncharged r _ ()

  -- The released lifetime is absent at the publication boundary.
  published-unregistered : 0 ∉ registry tp
  published-unregistered ()

  -- The published witness has no balance entry for the removed lifetime.
  queued-no-balance : PeerMap.lookup 0 (requestedBytes (out tp)) ≡ nothing
  queued-no-balance = refl

  -- Continue through the client's dequeue and send.
  ws : List Act
  ws = wp ++ (pop 0 ∷ send 0 ∷ [])

  -- The same uncharged request is now in flight.
  ts : St
  ts = advance popped (send 0)

  -- A surviving bracket can put the cancelled request on the wire.
  uncharged-send-run : Run s₀ ws ts
  uncharged-send-run = prefix-run $
    visibleStep {t = tp} refl $
    visibleStep {t = popped} refl $
    visibleStep {t = ts} refl stop

  -- The send witness puts the published request in the in-flight FIFO.
  sent-request : lookup′ 0 (inflight ts) ≡ request ∷ []
  sent-request = refl

  -- Sending leaves the lifetime absent from the registry.
  sent-unregistered : 0 ∉ registry ts
  sent-unregistered ()

  -- The in-flight request has no live charge.
  sent-uncharged : ∀ r → r ∈ lookup′ 0 (inflight ts) → r ∉ live ts
  sent-uncharged r _ ()

private
  open R using (TC; Term; Name; Arg; arg; Clause)
    renaming (bindTC to _>>=_; returnTC to pure)

  -- Match a reference by the final component of its qualified name.
  basename : Name → String
  basename n = fromList (go [] (toList (R.primShowQName n)))
    where
    -- Discard each completed module component.
    go : List Char → List Char → List Char
    go acc [] = Data.List.reverse acc
    go acc ('.' ∷ cs) = go [] cs
    go acc (c ∷ cs) = go (c ∷ acc) cs

  -- Restrict the search to the checked decision-kernel modules.
  in-module : String → Name → Bool
  in-module modul n = prefix (toList modul) (toList (R.primShowQName n))
    where
    -- Compare the qualified-name prefix character by character.
    prefix : List Char → List Char → Bool
    prefix [] _ = true
    prefix (_ ∷ _) [] = false
    prefix (c ∷ cs) (d ∷ ds) = does (c Char.≟ d) ∧ prefix cs ds

  -- Collect definition references from reflected terms.
  names : Term → List Name
  -- Collect references from a reflected argument spine.
  arg-names : List (Arg Term) → List Name
  -- Extract the definitions used in a reflected clause.
  clauses-names : List Clause → List Name
  names (R.def q as) = q ∷ arg-names as
  names (R.con q as) = q ∷ arg-names as
  names (R.var _ as) = arg-names as
  names (R.lam _ (R.abs _ t)) = names t
  names (R.pi (arg _ t) (R.abs _ u)) = names t ++ names u
  names (R.pat-lam cs as) = clauses-names cs ++ arg-names as
  names _ = []
  arg-names [] = []
  arg-names (arg _ t ∷ as) = names t ++ arg-names as
  clauses-names [] = []
  clauses-names (R.clause _ _ t ∷ cs) = names t ++ clauses-names cs
  clauses-names (R.absurd-clause _ _ ∷ cs) = clauses-names cs

  -- Follow checked definitions, including the compiler's with-clause helpers.
  references : Name → TC (List Name)
  references q = R.getType q >>= λ ty → R.getDefinition q >>= λ defn →
    pure (filterᵇ (in-module "Cardano_network.LeiosFetchKernel.Decision.") (names ty ++ body-names defn))
    where
    -- Search ordinary bodies and record projections as well as signatures.
    body-names : R.Definition → List Name
    body-names (R.function clauses) = clauses-names clauses
    body-names (R.record-type _ fields) = map (λ { (arg _ name) → name }) fields
    body-names _ = []

  -- Find a private declaration reachable from a public implementation or proof.
  find-definition : ℕ → String → List Name → List Name → TC Name
  find-definition 0 wanted _ _ =
    R.typeError (R.strErr "Missing checked decision definition " ∷ R.strErr wanted ∷ [])
  find-definition (suc fuel) wanted [] _ = find-definition 0 wanted [] []
  find-definition (suc fuel) wanted (q ∷ qs) seen with wanted String.≟ basename q
  ... | yes _ = pure q
  ... | no _ with any (R.primQNameEquality q) seen
  ...   | true = find-definition fuel wanted qs seen
  ...   | false = references q >>= λ next → find-definition fuel wanted (qs ++ next) (q ∷ seen)

  -- Follow known proof dependencies before searching for the desired lemma.
  follow : List String → Name → TC Name
  follow [] q = pure q
  follow (label ∷ labels) q =
    find-definition 3000 label (q ∷ []) [] >>= follow labels

  -- Machine.Kernel declarations carry both parameter lists; Conservation.Guarantees carries one.
  use-definition : Term → Term → Name → TC ⊤
  use-definition (R.def _ params) goal q =
    R.unify goal (R.def q
      (if in-module "Cardano_network.LeiosFetchKernel.Decision.Conservation." q
       then Data.List.take 9 params else params))
  use-definition _ _ _ =
    R.typeError (R.strErr "Expected an instantiated decision state type" ∷ [])

  macro
    -- Reuse the checked helper at the module parameters of the supplied state type.
    reuse : String → Name → Term → Term → TC ⊤
    reuse wanted root carrier goal = R.reduce carrier >>= λ actual →
      follow (wanted ∷ []) root >>= use-definition actual goal

    -- Reuse a lemma reached through a known chain of Conservation proofs.
    reuse-through : List String → Name → Term → Term → TC ⊤
    reuse-through path root carrier goal = R.reduce carrier >>= λ actual →
      follow path root >>= use-definition actual goal

    -- Let Agda infer the parameters of a projection from its record argument.
    reuse-field : String → Name → Term → TC ⊤
    reuse-field wanted root goal =
      find-definition 6000 wanted (root ∷ []) [] >>= λ q → R.unify goal (R.def q [])

-- Prove registered charging and the release bound for every machine instantiation.
module Guarantees
  (Peer Point : Set)
  (_≟ᵖ_ : DecidableEquality Peer)
  (_≟ᴾ_ : DecidableEquality Point)
  (slotOf : Point → ℕ)
  (cap : Peer → ℕ)
  (depth : ℕ)
  (wellFormed : Point → Bool)
  (bodySize : Point → ℕ)
  where

  -- Use the machine and accounting guarantees at the same parameters.
  module G = Conservation.Guarantees Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
  open G using (conserved; bounded; chargesOf)
  open Machine Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize

  -- The exact sequence of arrived, in-flight, held, queued and unpublished requests.
  waiting : Peer → St → List Req
  waiting = reuse "waiting" G.bounded St

  private
    -- Reuse Conservation's strengthened invariant over scheduler tokens.
    ConservationInvariant : St → Set
    ConservationInvariant = reuse "Invariant" G.bounded St

    -- Obtain the strengthened Conservation invariant from a run.
    conservation-invariant : ∀ {w s} → Run s₀ w s → ConservationInvariant s
    conservation-invariant = reuse "reachable" G.bounded St

    -- Identify the bytes declared by the body offer or by the requested closure jobs.
    declaredBytes : Req₀ → ℕ
    declaredBytes = reuse "amount" G.bounded St

    -- Each pending request carries its owner, declared bytes, and a ledger entry.
    WaitingToken : St → Peer → Req → Set
    WaitingToken s l r =
      (l ≡ owner r) × (charge r ≡ declaredBytes (kind r)) ×
      (r ∈ live s ⊎ ((l ∉ registry s) × (r ∈ released s)))

    -- Read the existing token-to-ledger correspondence.
    waiting-tokens : ∀ {s} → ConservationInvariant s → ∀ l → All (WaitingToken s l) (waiting l s)
    waiting-tokens = reuse-field "tokens" G.bounded

    -- Reuse the existing uniqueness of pending request identities.
    waiting-ids : ∀ {s} → ConservationInvariant s → ∀ l → Unique (map rid (waiting l s))
    waiting-ids = reuse-field "waiting-ids" G.bounded

    -- Name the membership test already used by register and release.
    registered : Peer → St → Bool
    registered = reuse "registered" step St

    -- Name the exact holder count checked by the dispatcher.
    holderCount : Peer → St → ℕ
    holderCount = reuse "holderCount" step St

    -- Name the running-client guard of the dispatcher.
    running : Peer → St → Bool
    running = reuse "running" step St

    -- Name the failed-callback guard of the dispatcher.
    mustFail : Peer → St → Bool
    mustFail = reuse "mustFail" step St

    -- Name the busy-receiver guard of the dispatcher.
    busy : Peer → St → Bool
    busy = reuse "busy" step St

    -- Name the pipeline-occupancy expression of the dispatcher.
    pipeUsage : Peer → St → ℕ
    pipeUsage = reuse "pipeUsage" step St

    -- Name the dispatcher's nonempty-list guard.
    nonEmpty : ∀ {A : Set} → List A → Bool
    nonEmpty = reuse "nonEmpty" step St

    -- Name the actual insertion at a FIFO's tail.
    enqueue : ∀ {A : Set} → Peer → A → PeerMap.Map Peer (List A) → PeerMap.Map Peer (List A)
    enqueue = reuse "enqueue" step St

    -- Name the exact release update.
    unregister : Peer → St → St
    unregister = reuse "unregister" step St

    -- Name the update used by bracket exits, including failures.
    exitBracket : Peer → St → St
    exitBracket = reuse "exitBracket" step St

    -- Name the dispatcher's retirement update.
    retire : Peer → Req → List Req → Outstanding → St → St
    retire = reuse "retire" step St

    -- Name the body disposition after retirement.
    bodyDisposition : Peer → Req → Bool → St → St
    bodyDisposition = reuse "bodyDisposition" step St

    -- Name the body-size guard after reply processing or settlement.
    finishBody : Peer → Req → St → St
    finishBody = reuse "finishBody" step St

    -- Name the test for a pending job after the transaction refund.
    hasPendingJob : Point → JobPool → Outstanding → Bool
    hasPendingJob = reuse "hasPendingJob" step St

    -- Name the test for a completed body request of a point.
    isBodyAt : Point → Req → Bool
    isBodyAt = reuse "isBodyAt" step St

    -- Name the guard on first body settlement.
    needsBody : Point → St → Bool
    needsBody = reuse "needsBody" step St

    -- Name the test for the abstract pending-job pool.
    validPool : JobPool → Bool
    validPool = reuse "validPool" step St

    -- Name the existing fold over the registry.
    assignAll : (Point → Maybe ℕ) → (Point → JobPool → JobPool) →
      (Peer → List Offer) → List Peer → St → St
    assignAll = reuse "assignAll" step St

    -- Name the mint used by the fold, including its owner annotation.
    mint : Peer → ℕ → List Req₀ → List Req
    mint = reuse "mint" step St

    -- Name the offer ordering used by the fold.
    orderOffers : List Offer → List Offer → List Offer
    orderOffers = reuse "orderOffers" step St

    -- Use the same owner test as the unpublished stage.
    owned : Peer → Req → Bool
    owned l r = does (l ≟ᵖ owner r)

    -- Check whether the request's unique identity is absent from the live ledger.
    no-live-id : ∀ s r → Dec (rid r ∉ map rid (live s))
    no-live-id s r = DecMem._∉?_ Nat._≟_ (rid r) (map rid (live s))

  -- The lifetime's pending requests whose minted identities are absent from the live ledger.
  uncharged : Peer → St → List Req
  uncharged l s = filter (no-live-id s) (waiting l s)

  -- Count declared bytes across all five pending stages.
  uncharged-bytes : Peer → St → ℕ
  uncharged-bytes l s = sum (map (declaredBytes ∘ kind) (uncharged l s))

  private
    -- Reuse the exact append law for a newly minted publication suffix.
    waiting-append : ∀ l s rs →
      waiting l (record s { toPublish = toPublish s ++ rs }) ≡ waiting l s ++ filterᵇ (owned l) rs
    waiting-append = reuse-through ("reachable" ∷ "run-invariant" ∷ "step-preserves-invariant" ∷ "assignAll-preserves" ∷ "mint-preserves" ∷ "waiting-append" ∷ []) G.bounded St

    -- Reuse Conservation's accounting of publication as a FIFO move.
    publish-waiting : ∀ s k →
      waiting k (record s { queue = foldl (λ table r → enqueue (owner r) r table) (queue s) (toPublish s)
                          ; toPublish = [] }) ≡ waiting k s
    publish-waiting = reuse-through ("reachable" ∷ "run-invariant" ∷ "step-preserves-invariant" ∷ "publish-waiting" ∷ []) G.bounded St

    -- Reuse the queue-to-held FIFO move.
    pop-waiting : ∀ s l r rest →
      lookup′ l (held s) ≡ [] → lookup′ l (queue s) ≡ r ∷ rest →
      ∀ k → waiting k (record s { queue = PeerMap.insert l rest (queue s)
                                ; held = PeerMap.insert l (r ∷ []) (held s) }) ≡ waiting k s
    pop-waiting = reuse-through ("reachable" ∷ "run-invariant" ∷ "step-preserves-invariant" ∷ "pop-waiting" ∷ []) G.bounded St

    -- Reuse the held-to-in-flight FIFO move.
    send-waiting : ∀ s l r → lookup′ l (held s) ≡ r ∷ [] →
      ∀ k → waiting k (record s { held = PeerMap.delete l (held s)
                               ; inflight = enqueue l r (inflight s) }) ≡ waiting k s
    send-waiting = reuse-through ("reachable" ∷ "run-invariant" ∷ "step-preserves-invariant" ∷ "send-waiting" ∷ []) G.bounded St

    -- Reuse the in-flight-to-arrived FIFO move.
    reply-waiting : ∀ s l r rest → lookup′ l (inflight s) ≡ r ∷ rest →
      ∀ k → waiting k (record s { inflight = PeerMap.insert l rest (inflight s)
                               ; arrived = enqueue l r (arrived s) }) ≡ waiting k s
    reply-waiting = reuse-through ("reachable" ∷ "run-invariant" ∷ "step-preserves-invariant" ∷ "reply-waiting" ∷ []) G.bounded St

    -- Reuse the subsequence after entering drain.
    stop-waiting : ∀ s l k → waiting k
      (record s { inflight = PeerMap.delete l (inflight s) }) Sub.⊆ waiting k s
    stop-waiting = reuse-through ("reachable" ∷ "run-invariant" ∷ "step-preserves-invariant" ∷ "stop-waiting" ∷ []) G.bounded St

    -- Reuse Conservation's deletion of the three failed-client FIFO stages.
    fail-waiting : ∀ s l k → waiting k
      (record s { arrived = PeerMap.delete l (arrived s) ; inflight = PeerMap.delete l (inflight s)
                ; held = PeerMap.delete l (held s) }) Sub.⊆ waiting k s
    fail-waiting = reuse-through ("reachable" ∷ "run-invariant" ∷ "step-preserves-invariant" ∷ "fail-preserves" ∷ "fail-waiting" ∷ []) G.bounded St

    -- Reuse the arrived-head deletion after a reply refund.
    retire-waiting-sub : ∀ s l r rs o → lookup′ l (arrived s) ≡ r ∷ rs →
      ∀ k → waiting k (retire l r rs o s) Sub.⊆ waiting k s
    retire-waiting-sub = reuse-through ("reachable" ∷ "run-invariant" ∷ "step-preserves-invariant" ∷ "body-preserves" ∷ "retire-preserves" ∷ "retire-waiting-sub" ∷ []) G.bounded St

    -- Reuse the mint's owner and declared byte equations.
    mint-shape : ∀ l n rs →
      All (λ r → (l ≡ owner r) × (charge r ≡ declaredBytes (kind r))) (mint l n rs)
    mint-shape = reuse-through ("reachable" ∷ "run-invariant" ∷ "step-preserves-invariant" ∷ "assignAll-preserves" ∷ "mint-preserves" ∷ "mint-shape" ∷ []) G.bounded St

    -- Read the evidence that a member of a Boolean filter satisfied its predicate.
    filter-member : ∀ {A : Set} (p : A → Bool) {r rs} →
      r ∈ filterᵇ p rs → (r ∈ rs) × T (p r)
    filter-member p = Mem.∈-filter⁻ (T? ∘ p)

    -- An absent result cannot be a successful step.
    impossible : ∀ {t : St} → nothing ≢ just t
    impossible ()

    -- A successful guarded action identifies the target chosen by the dispatcher.
    enabled : ∀ b {s t : St} → (if b then just s else nothing) ≡ just t → s ≡ t
    enabled false eq = ⊥-elim (impossible eq)
    enabled true = Maybeₚ.just-injective

    -- A true registry test gives membership in the registry list.
    registered-member : ∀ l rs → T (any (λ k → does (l ≟ᵖ k)) rs) → l ∈ rs
    registered-member l [] ()
    registered-member l (k ∷ rs) proof with l ≟ᵖ k
    ... | yes eq = here eq
    ... | no _ = there (registered-member l rs proof)

    -- Distinct lifetime keys pass the registry deletion filter.
    survives : ∀ {l k} → l ≢ k → T (not (does (l ≟ᵖ k)))
    survives {l} {k} ne with l ≟ᵖ k
    ... | yes eq = ⊥-elim (ne eq)
    ... | no _ = tt

    -- Capture the live ledger and the exact balance at the boundary before cancellation.
    data Capture (l : Peer) : List Req → ℕ → Set where
      no-capture : Capture l [] 0
      captured : ∀ {w s} → Run s₀ w s → l ∈ registry s →
        Capture l (live s) (balance l (out s))

    -- Every ghost snapshot has its captured balance and fits the lifetime cap.
    capture-balance : ∀ {l rs n} → Capture l rs n → chargesOf l rs ≡ n × n ≤ cap l
    capture-balance no-capture = refl , Nat.z≤n
    capture-balance (captured run _) =
      sym (proj₁ (conserved run) _) , bounded run _

    -- The snapshot covers all remaining waiting requests of the absent lifetime.
    Covered : Peer → List Req → Set
    Covered l waiting₀ =
      Σ[ rs ∈ List Req ] Σ[ n ∈ ℕ ]
        (Capture l rs n × (∀ {r} → r ∈ waiting₀ → r ∈ rs))

    -- Keep the two registry facts at the projections used by the proof.
    record Facts (reg : List Peer) (active : List Req) (pending : Peer → List Req) : Set where
      constructor facts
      field
        live-owners : ∀ {r} → r ∈ active → owner r ∈ reg
        absent-cover : ∀ l → l ∉ reg → Covered l (pending l)
    open Facts

    -- Interpret the invariant at a machine state.
    RegistryFacts : St → Set
    RegistryFacts s = Facts (registry s) (live s) (λ l → waiting l s)

    -- Move or discard waiting requests or discard live requests while keeping the registry.
    restrict : ∀ {reg active active′ pending pending′} →
      Facts reg active pending → (∀ {r} → r ∈ active′ → r ∈ active) →
      (∀ l → pending′ l Sub.⊆ pending l) → Facts reg active′ pending′
    restrict {pending = pending} {pending′ = pending′} inv keep-live keep-waiting = facts
      (live-owners inv ∘ keep-live)
      (λ l absent → restrict-cover l (absent-cover inv l absent))
      where
      -- Existing snapshot membership transfers along the waiting subsequence.
      restrict-cover : ∀ l → Covered l (pending l) → Covered l (pending′ l)
      restrict-cover l (rs , n , origin , covers) =
        rs , n , origin , covers ∘ Sub.lookup (keep-waiting l)

    -- Waiting moves preserve the snapshot when the flattened sequence is the same.
    move : ∀ {reg active pending pending′} →
      Facts reg active pending → (∀ l → pending′ l ≡ pending l) → Facts reg active pending′
    move inv same = restrict inv (λ m → m) (λ l → Sub.⊆-reflexive (same l))

    -- A successful fresh registration extends membership and leaves waiting requests in place.
    extend : ∀ {reg active pending} l → Facts reg active pending →
      Facts (reg ++ (l ∷ [])) active pending
    extend l inv = facts
      (Mem.∈-++⁺ˡ ∘ live-owners inv)
      (λ k absent → absent-cover inv k (absent ∘ Mem.∈-++⁺ˡ))

    -- At cancellation every waiting request of the registered key is still in its live ledger.
    capture-live : ∀ {w s l} → Run s₀ w s → l ∈ registry s →
      ∀ {r} → r ∈ waiting l s → r ∈ live s
    capture-live {l = l} run reg member with All.lookup (waiting-tokens (conservation-invariant run) l) member
    ... | _ , _ , inj₁ present = present
    ... | _ , _ , inj₂ (absent , _) = ⊥-elim (absent reg)

    -- Cancel only the removed owner's charges and capture its pending-request credit.
    cancel : ∀ {w s} l → Run s₀ w s → l ∈ registry s →
      RegistryFacts s → RegistryFacts (unregister l s)
    cancel {s = s} l run reg inv = facts kept-live cover
      where
      -- Each surviving charge has a different owner and keeps its registration.
      kept-live : ∀ {r} → r ∈ live (unregister l s) → owner r ∈ registry (unregister l s)
      kept-live {r} member with filter-member (not ∘ owned l) {rs = live s} member
      ... | old , pass = Mem.∈-filter⁺ (T? ∘ λ k → not (does (l ≟ᵖ k))) (live-owners inv old) pass

      -- Capture the removed key and carry forward the existing ghosts of the other absent keys.
      cover : ∀ k → k ∉ registry (unregister l s) → Covered k (waiting k (unregister l s))
      cover k absent with l ≟ᵖ k
      ... | yes refl = live s , balance l (out s) , captured run reg , capture-live run reg
      ... | no ne = absent-cover inv k
        (λ old → absent (Mem.∈-filter⁺ (T? ∘ λ q → not (does (l ≟ᵖ q))) old (survives ne)))

    -- A bracket exit captures only when its lifetime was actually registered.
    exit-facts : ∀ {w s} l → Run s₀ w s → RegistryFacts s → RegistryFacts (exitBracket l s)
    exit-facts {s = s} l run inv with holderCount l s
    ... | 0 = inv
    ... | suc n with registered l s in test
    ...   | false = inv
    ...   | true = cancel l run (registered-member l (registry s) (subst T (sym test) tt)) inv

    -- Summarize changes made by one locked roster fold.
    record DecisionEffect (s t : St) : Set where
      constructor decision-effect
      field
        same-registry : registry s ≡ registry t
        new-owner : ∀ {r} → r ∈ live t → (r ∈ live s) ⊎ (owner r ∈ registry s)
        absent-waiting : ∀ l → l ∉ registry s → waiting l t ≡ waiting l s
    open DecisionEffect

    -- Compose two consecutive decision effects within the same locked snapshot.
    compose : ∀ {s t u} → DecisionEffect s t → DecisionEffect t u → DecisionEffect s u
    compose {s} {t} {u} a b = decision-effect
      (trans (same-registry a) (same-registry b)) owners
      (λ l absent → trans (absent-waiting b l (absent ∘ subst (l ∈_) (sym (same-registry a))))
                           (absent-waiting a l absent))
      where
      -- New entries from the second fold also belong to the original registry.
      owners : ∀ {r} → r ∈ live u → (r ∈ live s) ⊎ (owner r ∈ registry s)
      owners member with new-owner b member
      ... | inj₁ prior = new-owner a prior
      ... | inj₂ reg = inj₂ (subst (_ ∈_) (sym (same-registry a)) reg)

    -- Use the exact state update of one peer's mint in the locked fold.
    minted : St → Peer → Outstanding → List Req₀ → List (Point × Drop) → St
    minted s l next rs drops = record s
      { out = next
      ; toPublish = toPublish s ++ mint l (nextId s) rs
      ; dropsToPublish = dropsToPublish s ++ map (l ,_) drops
      ; live = mint l (nextId s) rs ++ live s
      ; nextId = nextId s Nat.+ Data.List.length rs
      }

    -- No request in a batch is selected for a lifetime other than its minting peer.
    foreign-mint : ∀ l k n rs → l ≢ k → filterᵇ (owned k) (mint l n rs) ≡ []
    foreign-mint l k n rs ne = no-matches (mint l n rs) (mint-shape l n rs)
      where
      -- A list of requests from the mint is excluded by the other owner's filter.
      no-matches : ∀ xs → All (λ r → (l ≡ owner r) × (charge r ≡ declaredBytes (kind r))) xs →
        filterᵇ (owned k) xs ≡ []
      no-matches [] All.[] = refl
      no-matches (r ∷ xs) ((own , _) All.∷ rest) with k ≟ᵖ owner r
      ... | yes eq = ⊥-elim (ne (trans own (sym eq)))
      ... | no _ = no-matches xs rest

    -- One fold iteration only mints for its selected registered key.
    mint-effect : ∀ s l next rs drops → l ∈ registry s → DecisionEffect s (minted s l next rs drops)
    mint-effect s l next rs drops reg = decision-effect refl owners waiting-unchanged
      where
      -- The prefix of the post-decision live list is the new mint.
      owners : ∀ {r} → r ∈ live (minted s l next rs drops) →
        (r ∈ live s) ⊎ (owner r ∈ registry s)
      owners member with Mem.∈-++⁻ (mint l (nextId s) rs) member
      ... | inj₁ fresh = inj₂ (subst (_∈ registry s) (proj₁ (All.lookup (mint-shape l (nextId s) rs) fresh)) reg)
      ... | inj₂ old = inj₁ old

      -- An absent key cannot receive any of this mint's pending tokens.
      waiting-unchanged : ∀ k → k ∉ registry s → waiting k (minted s l next rs drops) ≡ waiting k s
      waiting-unchanged k absent =
        trans (waiting-append k s (mint l (nextId s) rs))
          (trans (cong (waiting k s ++_) (foreign-mint l k (nextId s) rs
            (λ eq → absent (subst (_∈ registry s) eq reg))))
            (Listₚ.++-identityʳ (waiting k s)))

    -- Induct over the registered roster from the actual dispatcher.
    fold-effect : ∀ fc pick order peers s → (∀ {l} → l ∈ peers → l ∈ registry s) →
      DecisionEffect s (assignAll fc pick order peers s)
    fold-effect fc pick order [] s include = decision-effect refl inj₁ (λ _ _ → refl)
    fold-effect fc pick order (l ∷ ls) s include
      with assignPeer l (orderOffers (order l) (lookup′ l (offers s))) fc pick (out s)
    ... | next , rs , drops =
      compose (mint-effect s l next rs drops (include (here refl)))
        (fold-effect fc pick order ls (minted s l next rs drops) (include ∘ there))

    -- Read the locked fold's effect from a successful decide step.
    decide-effect : ∀ {s t fc pk ord} → step s (decide fc pk ord) ≡ just t →
      DecisionEffect (record s { deciding = false }) t
    decide-effect {s} {t} {fc} {pk} {ord} eq =
      subst (DecisionEffect start) (enabled (deciding s) eq)
        (fold-effect fc pk ord (registry s) start (λ m → m))
      where
      -- Consuming the deciding flag leaves the roster and live ledger unchanged.
      start = record s { deciding = false }

  -- Every request newly charged by a decision belongs to its locked registry snapshot.
  decide-charges-registered : ∀ {t t′ fc pk ord} →
    step t (decide fc pk ord) ≡ just t′ → ∀ r → r ∈ live t′ → r ∉ live t → owner r ∈ registry t
  decide-charges-registered {t} {t′} {fc} {pk} {ord} eq r now fresh
    with new-owner (decide-effect {t} {t′} {fc} {pk} {ord} eq) now
  ... | inj₁ old = ⊥-elim (fresh old)
  ... | inj₂ reg = reg

  private
    -- A decision preserves both old ownership and the snapshots of absent keys.
    decide-facts : ∀ {s t fc pk ord} → RegistryFacts s →
      step s (decide fc pk ord) ≡ just t → RegistryFacts t
    decide-facts {s} {t} {fc} {pk} {ord} inv eq = facts owners covers
      where
      -- Inspect the exact fold executed by this successful step.
      change = decide-effect {s} {t} {fc} {pk} {ord} eq

      -- An old request inherits registration and a new one is licensed by the fold.
      owners : ∀ {r} → r ∈ live t → owner r ∈ registry t
      owners m with new-owner change m
      ... | inj₁ old = subst (_ ∈_) (same-registry change) (live-owners inv old)
      ... | inj₂ reg = subst (_ ∈_) (same-registry change) reg

      -- The decision added nothing to an absent owner's pending stages.
      covers : ∀ l → l ∉ registry t → Covered l (waiting l t)
      covers l absent-t =
        subst (Covered l) (sym (absent-waiting change l absent-s)) (absent-cover inv l absent-s)
        where
        -- The roster is unchanged by the locked decision.
        absent-s : l ∉ registry s
        absent-s = absent-t ∘ subst (l ∈_) (same-registry change)

    -- Retirement only removes a live request and one waiting token.
    retire-facts : ∀ s l r rs o → lookup′ l (arrived s) ≡ r ∷ rs →
      RegistryFacts s → RegistryFacts (retire l r rs o s)
    retire-facts s l r rs o head-eq inv =
      restrict inv (proj₁ ∘ filter-member (λ q → not (rid r ≡ᵇ rid q)) {rs = live s})
        (retire-waiting-sub s l r rs o head-eq)

    -- The body-size check only changes the failure flag.
    finish-facts : ∀ l r s → RegistryFacts s → RegistryFacts (finishBody l r s)
    finish-facts l r s inv with bodySize (pt r) ≡ᵇ charge r
    ... | false = inv
    ... | true = inv

    -- Writing, rejecting or accepting a processed body preserves the registry facts.
    disposition-facts : ∀ l r ok s → RegistryFacts s → RegistryFacts (bodyDisposition l r ok s)
    disposition-facts l r false s inv = inv
    disposition-facts l r true s inv with PointMap.lookup (pt r) (ebState (out s))
    ... | just noBody = inv
    ... | just (bodyAcquired _) = finish-facts l r s inv
    ... | nothing = finish-facts l r s inv

    -- A successful body callback retires the arrived head before its disposition.
    body-facts : ∀ {s t l p ok} → RegistryFacts s →
      step s (processBody l p ok) ≡ just t → RegistryFacts t
    body-facts {s} {t} {l} {p} {ok} inv eq with lookup′ l (arrived s) in head-eq
    ... | [] = ⊥-elim (impossible eq)
    ... | r ∷ rs with kind r
    ...   | txs _ _ = ⊥-elim (impossible eq)
    ...   | Req₀.body q size bound =
      subst RegistryFacts (enabled
        (does (p ≟ᴾ q) ∧ wellFormed q ∧ (if ok then bodySize q ≤ᵇ bound else not (bodySize q ≤ᵇ bound))) eq)
        (disposition-facts l r ok (retire l r rs (refundEbRequest l q size (out s)) s)
          (retire-facts s l r rs (refundEbRequest l q size (out s)) head-eq inv))

    -- A successful transaction callback retires the arrived head in either outcome.
    txs-facts : ∀ {s t l p ok} → RegistryFacts s →
      step s (processTxs l p ok) ≡ just t → RegistryFacts t
    txs-facts {s} {t} {l} {p} {ok} inv eq with lookup′ l (arrived s) in head-eq
    ... | [] = ⊥-elim (impossible eq)
    ... | r ∷ rs with kind r
    ...   | Req₀.body _ _ _ = ⊥-elim (impossible eq)
    ...   | txs q jobs with ok
    ...     | true = subst RegistryFacts (enabled (does (p ≟ᴾ q) ∧ true) eq)
        (retire-facts s l r rs (refundTxRequest l (charge r) (out s)) head-eq inv)
    ...     | false = subst RegistryFacts
        (enabled (does (p ≟ᴾ q) ∧ hasPendingJob q jobs (refundTxRequest l (charge r) (out s))) eq)
        (retire-facts s l r rs (refundTxRequest l (charge r) (out s)) head-eq inv)

    -- Name the callback bookkeeping performed before the final size check.
    finishSettle : Peer → St → St
    finishSettle = reuse "finishSettle" step St

    -- The bracket exit itself leaves the transport-stage tables unchanged.
    exit-fifos : ∀ l s →
      (arrived (exitBracket l s) ≡ arrived s) ×
      (inflight (exitBracket l s) ≡ inflight s) ×
      (held (exitBracket l s) ≡ held s)
    exit-fifos l s with holderCount l s
    ... | 0 = refl , refl , refl
    ... | suc n with registered l s
    ...   | false = refl , refl , refl
    ...   | true = refl , refl , refl

    -- Failure drops the local stages from the tables unchanged by the bracket exit.
    failure-waiting : ∀ s l k →
      waiting k
        (record (exitBracket l s) { held = PeerMap.delete l (held s)
                                  ; inflight = PeerMap.delete l (inflight s)
                                  ; arrived = PeerMap.delete l (arrived s) })
      Sub.⊆ waiting k (exitBracket l s)
    failure-waiting s l k with exit-fifos l s
    ... | received , sent , held-eq rewrite sym received | sym sent | sym held-eq =
      fail-waiting (exitBracket l s) l k

    -- Carry the invariant through an enabled machine operation.
    step-facts : ∀ {w s a t} → Run s₀ w s → RegistryFacts s →
      step s a ≡ just t → RegistryFacts t
    step-facts {s = s} {register l} _ inv eq with registered l s
    ... | true = subst RegistryFacts (Maybeₚ.just-injective eq) inv
    ... | false with clientUp s l
    ...   | just _ = ⊥-elim (impossible eq)
    ...   | nothing = subst RegistryFacts (Maybeₚ.just-injective eq) (extend l inv)
    step-facts {s = s} {release l} run inv eq =
      subst RegistryFacts (enabled (registered l s ∧ (0 <ᵇ holderCount l s)) eq) (exit-facts l run inv)
    step-facts {s = s} {exitLater l} run inv eq =
      subst RegistryFacts (enabled (not (registered l s) ∧ (0 <ᵇ holderCount l s)) eq) (exit-facts l run inv)
    step-facts {s = s} {stopClient l} _ inv eq =
      subst RegistryFacts (enabled (running l s ∧ not (nonEmpty (lookup′ l (held s))) ∧ not (mustFail l s)) eq)
        (restrict inv (λ m → m) (stop-waiting s l))
    step-facts {s = s} {offer l _ _ _} _ inv eq =
      subst RegistryFacts (enabled (PeerMap.member l (clientUp s)) eq) inv
    step-facts {s = s} {focus p} _ inv eq with slotOf p <ᵇ prunedSlot (out s)
    ... | false = subst RegistryFacts (Maybeₚ.just-injective eq) inv
    ... | true = subst RegistryFacts (Maybeₚ.just-injective eq) inv
    step-facts {a = unfocus _} _ inv eq = subst RegistryFacts (Maybeₚ.just-injective eq) inv
    step-facts {s = s} {prune _} _ inv eq with pendingSweep s
    ... | nothing = subst RegistryFacts (Maybeₚ.just-injective eq) inv
    ... | just _ = ⊥-elim (impossible eq)
    step-facts {s = s} {sweepOffers} _ inv eq with pendingSweep s
    ... | nothing = ⊥-elim (impossible eq)
    ... | just _ = subst RegistryFacts (Maybeₚ.just-injective eq) inv
    step-facts {s = s} {wake} _ inv eq =
      subst RegistryFacts
        (enabled (ready s ∧ not (deciding s) ∧ not (nonEmpty (toPublish s)) ∧ not (nonEmpty (dropsToPublish s))) eq) inv
    step-facts {a = decide fc pk ord} _ inv eq = decide-facts {fc = fc} {pk = pk} {ord = ord} inv eq
    step-facts {s = s} {publish} _ inv eq =
      subst RegistryFacts (enabled (nonEmpty (toPublish s) ∨ nonEmpty (dropsToPublish s)) eq)
        (move inv (publish-waiting s))
    step-facts {s = s} {pop l} _ inv eq with running l s ∧ not (mustFail l s)
      | lookup′ l (held s) in held-eq | lookup′ l (queue s) in queue-eq
    ... | false | _ | _ = ⊥-elim (impossible eq)
    ... | true | _ ∷ _ | _ = ⊥-elim (impossible eq)
    ... | true | [] | [] = ⊥-elim (impossible eq)
    ... | true | [] | r ∷ rs = subst RegistryFacts (Maybeₚ.just-injective eq)
      (move inv (pop-waiting s l r rs held-eq queue-eq))
    step-facts {s = s} {send l} _ inv eq
      with running l s ∧ not (mustFail l s) ∧ (pipeUsage l s <ᵇ (1 ⊔ depth)) | lookup′ l (held s) in held-eq
    ... | false | _ = ⊥-elim (impossible eq)
    ... | true | [] = ⊥-elim (impossible eq)
    ... | true | _ ∷ _ ∷ _ = ⊥-elim (impossible eq)
    ... | true | r ∷ [] = subst RegistryFacts (Maybeₚ.just-injective eq)
      (move inv (send-waiting s l r held-eq))
    step-facts {s = s} {reply l} _ inv eq
      with running l s ∧ not (mustFail l s) ∧ not (busy l s) | lookup′ l (inflight s) in flight-eq
    ... | false | _ = ⊥-elim (impossible eq)
    ... | true | [] = ⊥-elim (impossible eq)
    ... | true | r ∷ rs = subst RegistryFacts (Maybeₚ.just-injective eq)
      (move inv (reply-waiting s l r rs flight-eq))
    step-facts {s = s} {processBody l p ok} _ inv eq =
      body-facts {s = s} {l = l} {p = p} {ok = ok} inv eq
    step-facts {s = s} {processTxs l p ok} _ inv eq =
      txs-facts {s = s} {l = l} {p = p} {ok = ok} inv eq
    step-facts {s = s} {fail l} run inv eq =
      subst RegistryFacts (enabled (running l s ∨ busy l s ∨ mustFail l s) eq)
        (restrict (exit-facts l run inv) (λ m → m) (failure-waiting s l))
    step-facts {s = s} {writeDone l p} _ inv eq with lookup′ l (writing s)
    ... | [] = ⊥-elim (impossible eq)
    ... | r ∷ _ = subst RegistryFacts (enabled (does (p ≟ᴾ pt r)) eq) inv
    step-facts {s = s} {writeDoneWithJobs l p jobs} _ inv eq with lookup′ l (writing s)
    ... | [] = ⊥-elim (impossible eq)
    ... | r ∷ _ = subst RegistryFacts (enabled (isBodyAt p r ∧ nonEmpty jobs ∧ validPool jobs) eq) inv
    step-facts {s = s} {settleBody l p} _ inv eq with PeerMap.lookup l (written s)
    ... | nothing = ⊥-elim (impossible eq)
    ... | just (r , jobs) = subst RegistryFacts (enabled (isBodyAt p r ∧ needsBody p s) eq)
      (finish-facts l r (finishSettle l (record s { out = acquireEbBody p jobs (out s) })) inv)
    step-facts {s = s} {settleExtra l p} _ inv eq with PeerMap.lookup l (written s)
    ... | nothing = ⊥-elim (impossible eq)
    ... | just (r , _) = subst RegistryFacts (enabled (isBodyAt p r ∧ not (needsBody p s)) eq)
      (finish-facts l r (finishSettle l s) inv)
    step-facts {s = s} {settleTxs l p} _ inv eq with Maybe.map (λ entry → kind (proj₁ entry)) (PeerMap.lookup l (written s))
    ... | nothing = ⊥-elim (impossible eq)
    ... | just (Req₀.body _ _ _) = ⊥-elim (impossible eq)
    ... | just (txs q _) = subst RegistryFacts (enabled (does (p ≟ᴾ q)) eq) inv

    -- Append one machine transition to a reachable prefix.
    snoc-run : ∀ {s w t a u} → Run s w t → step t a ≡ just u → Run s (w ++ (a ∷ [])) u
    snoc-run stop eq = visibleStep eq stop
    snoc-run (internal () _) eq
    snoc-run (visibleStep head-eq tail) eq = visibleStep head-eq (snoc-run tail eq)

    -- Accumulate the reachable prefix so a cancellation can use Conservation at its source.
    run-facts : ∀ {before s w t} → Run s₀ before s → RegistryFacts s → Run s w t → RegistryFacts t
    run-facts prefix inv stop = inv
    run-facts prefix inv (internal () _)
    run-facts prefix inv (visibleStep {a = a} eq tail) =
      run-facts (snoc-run {a = a} prefix eq) (step-facts {a = a} prefix inv eq) tail

    -- The empty machine has neither live charges nor anything to cover.
    registry-facts : ∀ {w t} → Run s₀ w t → RegistryFacts t
    registry-facts run = run-facts stop (facts (λ ()) (λ _ _ → [] , 0 , no-capture , λ ())) run

  -- Each live request at a reachable lock boundary belongs to a registered lifetime.
  live-registered : ∀ {w t} → Run s₀ w t → ∀ r → r ∈ live t → owner r ∈ registry t
  live-registered run r = live-owners (registry-facts run)

  -- Reconstruct a source run and read registered ownership at the trace endpoint.
  live-registered-trace : ∀ {w P} → Sys s₀ Traces.⟹∖√⟨ map event w ⟩ P →
    Σ[ t ∈ St ] ((P ≡ Sys t) × (∀ r → r ∈ live t → owner r ∈ registry t))
  live-registered-trace {w} trace with run-elim {es = w} trace
  ... | t , run , at = t , at , live-registered run

  private
    -- Read the final labelled step of a source run.
    last-step : ∀ {s w a t′} → Run s (w ++ (a ∷ [])) t′ →
      Σ[ t ∈ St ] (Run s w t × (step t a ≡ just t′))
    last-step {w = []} (visibleStep eq stop) = _ , stop , eq
    last-step {w = []} (visibleStep _ (internal () _))
    last-step {w = _ ∷ w} {a = a} (visibleStep eq tail) with last-step {w = w} {a = a} tail
    ... | t , prefix , end = t , visibleStep eq prefix , end
    last-step {w = []} (internal () _)
    last-step {w = _ ∷ _} (internal () _)

  -- A process trace ending in decide recovers its lock boundaries and registered charges.
  decide-charges-registered-trace : ∀ {w P fc pk ord} →
    Sys s₀ Traces.⟹∖√⟨ map event (w ++ (decide fc pk ord ∷ [])) ⟩ P →
    Σ[ t ∈ St ] Σ[ t′ ∈ St ]
      ((P ≡ Sys t′) × Run s₀ w t × (step t (decide fc pk ord) ≡ just t′) ×
       (∀ r → r ∈ live t′ → r ∉ live t → owner r ∈ registry t))
  decide-charges-registered-trace {w} {fc = fc} {pk = pk} {ord = ord} trace
    with run-elim {es = w ++ (decide fc pk ord ∷ [])} trace
  ... | t′ , run , at with last-step {w = w} {a = decide fc pk ord} run
  ...   | t , prefix , eq = t , t′ , at , prefix , eq ,
      decide-charges-registered {t} {t′} {fc} {pk} {ord} eq

  private
    -- A unique ledger's released suffix shares no ID with its live prefix.
    unique-cross : ∀ {x : ℕ} xs ys → Unique (xs ++ ys) → x ∈ ys → x ∉ xs
    unique-cross [] ys un released-id ()
    unique-cross (y ∷ xs) ys (not-head Unique.∷ rest) released-id (here refl) =
      All.lookup not-head (Mem.∈-++⁺ʳ xs released-id) refl
    unique-cross (_ ∷ xs) ys (_ Unique.∷ rest) released-id (there live-id) =
      unique-cross xs ys rest released-id live-id

    -- An ID in the released ledger cannot occur in the same state's live ledger.
    released-id-missing : ∀ {w s r} → Run s₀ w s → r ∈ released s → rid r ∉ map rid (live s)
    released-id-missing {s = s} run retired =
      unique-cross (map rid (live s)) (map rid (released s))
        (subst Unique (Listₚ.map-++ rid (live s) (released s)) (proj₁ (G.exactlyOnce run)))
        (Mem.∈-map⁺ rid retired)

    -- At a reachable state a waiting token with no live charge has no live ID.
    pending-not-live-id : ∀ {w s l r} → Run s₀ w s → r ∈ waiting l s → r ∉ live s →
      rid r ∉ map rid (live s)
    pending-not-live-id {s = s} {l} {r} run member uncharged-r
      with All.lookup (waiting-tokens (conservation-invariant run) l) member
    ... | _ , _ , inj₁ live-r = ⊥-elim (uncharged-r live-r)
    ... | _ , _ , inj₂ (_ , retired) =
      released-id-missing {s = s} {r = r} run retired

  -- The ID filter selects exactly the pending requests absent from the live ledger.
  uncharged-members : ∀ {w s} → Run s₀ w s → ∀ l r →
    (r ∈ uncharged l s → (r ∈ waiting l s) × r ∉ live s) ×
    ((r ∈ waiting l s) × r ∉ live s → r ∈ uncharged l s)
  uncharged-members {s = s} run l r = selected , eligible
    where
    -- A live instance of the same token would supply a live ID.
    selected : r ∈ uncharged l s → (r ∈ waiting l s) × r ∉ live s
    selected m with Mem.∈-filter⁻ (no-live-id s) m
    ... | pending , missing = pending , missing ∘ Mem.∈-map⁺ rid

    -- A waiting token absent from the live ledger passes the ID filter.
    eligible : (r ∈ waiting l s) × r ∉ live s → r ∈ uncharged l s
    eligible (pending , missing) = Mem.∈-filter⁺ (no-live-id s) pending
      (pending-not-live-id {l = l} run pending missing)

  private
    -- The credit counts charges of the selected lifetime only.
    weight : Peer → Req → ℕ
    weight l r with l ≟ᵖ owner r
    ... | yes _ = charge r
    ... | no _ = 0

    -- Summing the selected owner's weights computes Conservation's charge sum.
    weighted : ∀ l rs → sum (map (weight l) rs) ≡ chargesOf l rs
    weighted l [] = refl
    weighted l (r ∷ rs) with l ≟ᵖ owner r
    ... | yes _ = cong (charge r +_) (weighted l rs)
    ... | no _ = weighted l rs

    -- The weight and declared bytes agree for pending tokens at their owner key.
    declared-sum : ∀ s l rs → All (WaitingToken s l) rs →
      sum (map (declaredBytes ∘ kind) rs) ≡ sum (map (weight l) rs)
    declared-sum s l [] All.[] = refl
    declared-sum s l (r ∷ rs) ((own , bytes-eq , _) All.∷ tokens) with l ≟ᵖ owner r
    ... | yes _ = cong₂ _+_ (sym bytes-eq) (declared-sum s l rs tokens)
    ... | no ne = ⊥-elim (ne own)

    -- Extract one covered occurrence while preserving every different member.
    remove-weight : ∀ (f : Req → ℕ) {rs r} → r ∈ rs →
      Σ[ rest ∈ List Req ]
        ((sum (map f rs) ≡ f r + sum (map f rest)) ×
         (∀ {q} → q ≢ r → q ∈ rs → q ∈ rest))
    remove-weight f {y ∷ ys} (here refl) = ys , refl , keep
      where
      -- Only the chosen head was removed.
      keep : ∀ {q} → q ≢ y → q ∈ y ∷ ys → q ∈ ys
      keep ne (here eq) = ⊥-elim (ne eq)
      keep ne (there loc) = loc
    remove-weight f {y ∷ ys} {r} (there loc) with remove-weight f loc
    ... | rest , eq , keep-tail =
      (y ∷ rest) ,
      trans (cong (f y +_) eq)
        (trans (sym (Natₚ.+-assoc (f y) (f r) (sum (map f rest))))
          (trans (cong (_+ sum (map f rest)) (Natₚ.+-comm (f y) (f r)))
            (Natₚ.+-assoc (f r) (f y) (sum (map f rest))))) , keep
      where
      -- A different member survives deletion from the tail.
      keep : ∀ {q} → q ≢ r → q ∈ y ∷ ys → q ∈ y ∷ rest
      keep ne (here eq) = here eq
      keep ne (there m) = there (keep-tail ne m)

    -- Distinct covered requests can each use one occurrence of the captured ledger.
    covered-sum : ∀ f xs ys → Unique xs →
      (∀ {r} → r ∈ xs → r ∈ ys) → sum (map f xs) ≤ sum (map f ys)
    covered-sum f [] ys un covers = Nat.z≤n
    covered-sum f (r ∷ rs) ys (not-head Unique.∷ unique-tail) covers
      with remove-weight f (covers (here refl))
    ... | rest , eq , keep =
      subst (sum (map f (r ∷ rs)) ≤_) (sym eq)
        (Natₚ.+-monoʳ-≤ (f r)
          (covered-sum f rs rest unique-tail
            (λ m → keep (λ { refl → All.lookup not-head m refl }) (covers (there m)))))

    -- Show the bound against the captured release balance before applying the cap.
    uncharged-credit : ∀ {w s} → Run s₀ w s → ∀ l → l ∉ registry s →
      Σ[ rs ∈ List Req ] Σ[ n ∈ ℕ ] (Capture l rs n × (uncharged-bytes l s ≤ n))
    uncharged-credit {s = s} run l absent with absent-cover (registry-facts run) l absent
    ... | snapshot , credit , origin , covers =
      snapshot , credit , origin ,
      subst₂≤ (declared-sum s l pending token-shapes)
        (trans (weighted l snapshot) (proj₁ (capture-balance origin)))
        (covered-sum (weight l) pending snapshot distinct (covers ∘ pending-member))
      where
      -- The uncharged list keeps the order of the waiting stages.
      pending = uncharged l s

      -- Every selected token came from one waiting stage.
      pending-member : ∀ {r} → r ∈ pending → r ∈ waiting l s
      pending-member m = proj₁ (Mem.∈-filter⁻ (no-live-id s) m)

      -- Reuse the scheduler's declared-byte correspondence for the selected requests.
      token-shapes : All (WaitingToken s l) pending
      token-shapes = All.tabulate (All.lookup (waiting-tokens (conservation-invariant run) l) ∘ pending-member)

      -- Every selected request is a distinct token.
      distinct : Unique pending
      distinct = Uniqueₚ.filter⁺ (no-live-id s)
        (Uniqueₚ.map⁻ (waiting-ids (conservation-invariant run) l))

      -- Transport both endpoints of the weighted-sum inequality.
      subst₂≤ : ∀ {x x′ y y′} → x ≡ x′ → y ≡ y′ → x′ ≤ y → x ≤ y′
      subst₂≤ refl refl le = le

  -- Unregistered lifetimes' outstanding uncharged work fits their cap in declared bytes.
  uncharged-bound : ∀ {w t} → Run s₀ w t → ∀ l → l ∉ registry t →
    uncharged-bytes l t ≤ cap l
  uncharged-bound run l absent with uncharged-credit run l absent
  ... | _ , _ , origin , lower = Natₚ.≤-trans lower (proj₂ (capture-balance origin))
