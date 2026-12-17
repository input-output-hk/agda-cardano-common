{-# OPTIONS --guardedness #-}

-- NO-WAKE controls for the decision kernel (G4). Each is a reachable run of the
-- machine to an idle, unsignalled state, with a theorem that no finite wake-free
-- continuation emits AcquiredEb for the target point.
module Cardano_network.LeiosFetchKernel.Decision.Controls where

open import Data.Bool using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat using (ℕ; zero; suc; _+_; _<ᵇ_; _⊔_)
import Data.Nat as Nat
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Relation.Binary using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong₂)
open import Relation.Nullary using (does; yes; no)

import Cardano_network.LeiosFetchKernel.Decision.Controls.Parts as Parts

-- Generic preservation lemmas, for every instance of the machine parameters.
module Forever
  (Peer Point : Set)
  (_≟ᵖ_ : DecidableEquality Peer)
  (_≟ᴾ_ : DecidableEquality Point)
  (slotOf : Point → ℕ)
  (cap : Peer → ℕ)
  (depth : ℕ)
  (wellFormed : Point → Bool)
  (bodySize : Point → ℕ)
  where

  open Parts.Parts Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize public

  -- Detect a first body settlement at the given point, the action that emits AcquiredEb.
  -- Haskell: settleBody LF/Client/Replies.hs:410-419
  isAcq : Point → Act → Bool
  isAcq p (settleBody _ q) = does (p ≟ᴾ q)
  isAcq p _ = false

  -- Count the AcquiredEb emissions for a point along a word.
  nAcqEbP : Point → List Act → ℕ
  nAcqEbP p [] = 0
  nAcqEbP p (a ∷ w) = (if isAcq p a then 1 else 0) + nAcqEbP p w

  -- The EB fetch entry recorded for a point.
  at : Point → St → Maybe EbFetch
  at p s = PointMap.lookup p (ebState (out s))

  -- No peer holds an entry in this FIFO stage.
  Empty : PeerMap.Map Peer (List Req) → Set
  Empty m = ∀ l → lookup′ l m ≡ []

  -- No peer holds a returned write.
  NoneWritten : PeerMap.Map Peer (Req × JobPool) → Set
  NoneWritten m = ∀ l → PeerMap.lookup l m ≡ nothing

  -- The decision loop is idle, nothing awaits publication, and every client stage is empty.
  Idle : St → Set
  Idle s = deciding s ≡ false × toPublish s ≡ [] × dropsToPublish s ≡ [] ×
           Empty (queue s) × Empty (held s) × Empty (inflight s) ×
           Empty (arrived s) × Empty (writing s) × NoneWritten (written s)

  private
    -- A false boolean is not true.
    no-true : false ≡ true → ⊥
    no-true ()

    -- Identify the actual successor of a dispatcher guard.
    from-guard : ∀ {A : Set} b {x y : A} → (if b then just x else nothing) ≡ just y → x ≡ y
    from-guard true = just-injective
    from-guard false ()

    -- A false guard disables the dispatcher.
    guard-off : ∀ {A : Set} b {x y : A} → b ≡ false → (if b then just x else nothing) ≡ just y → ⊥
    guard-off _ refl ()

    -- Deleting a key keeps an empty stage empty.
    delete-empty : ∀ k m → Empty m → Empty (PeerMap.delete k m)
    delete-empty k m e l with k ≟ᵖ l
    ... | yes refl = refl
    ... | no _ = e l

    -- Deleting a key keeps the written slots empty.
    delete-none : ∀ k m → NoneWritten m → NoneWritten (PeerMap.delete k m)
    delete-none k m e l with k ≟ᵖ l
    ... | yes refl = refl
    ... | no _ = e l

    -- Move idleness along the identified successor.
    keepI : ∀ {s t} → s ≡ t → Idle s → Idle t
    keepI refl i = i

    -- Exiting a bracket touches neither the decision loop nor any client stage.
    exit-idle : ∀ l s → Idle s → Idle (exitBracket l s)
    exit-idle l s i with holderCount l s
    ... | zero = i
    ... | suc _ with registered l s
    ...   | false = i
    ...   | true = i

  -- A counted action is a first settlement of the point itself.
  acq-only : ∀ p a → isAcq p a ≡ true → Σ[ l ∈ Peer ] a ≡ settleBody l p
  acq-only p (settleBody l q) e with p ≟ᴾ q
  ... | yes refl = l , refl
  ... | no _ = ⊥-elim (no-true e)
  acq-only p (register _) ()
  acq-only p (release _) ()
  acq-only p (exitLater _) ()
  acq-only p (stopClient _) ()
  acq-only p (pop _) ()
  acq-only p (send _) ()
  acq-only p (reply _) ()
  acq-only p (fail _) ()
  acq-only p (offer _ _ _ _) ()
  acq-only p (focus _) ()
  acq-only p (unfocus _) ()
  acq-only p (prune _) ()
  acq-only p sweepOffers ()
  acq-only p wake ()
  acq-only p (decide _ _ _) ()
  acq-only p publish ()
  acq-only p (processBody _ _ _) ()
  acq-only p (processTxs _ _ _) ()
  acq-only p (writeDone _ _) ()
  acq-only p (settleExtra _ _) ()
  acq-only p (settleTxs _ _) ()
  acq-only p (writeDoneWithJobs _ _ _) ()

  -- Every step other than wake keeps the decision loop and the client stages idle.
  idle-step : ∀ {s t} a → a ≢ wake → step s a ≡ just t → Idle s → Idle t
  idle-step {s} (register l) _ eq i with registered l s
  ... | true = keepI (just-injective eq) i
  ... | false with clientUp s l
  ...   | just _ with eq
  ...     | ()
  idle-step {s} (register l) _ eq i | false | nothing = keepI (just-injective eq) i
  idle-step {s} (release l) _ eq i =
    keepI (from-guard (registered l s ∧ (0 <ᵇ holderCount l s)) eq) (exit-idle l s i)
  idle-step {s} (exitLater l) _ eq i =
    keepI (from-guard (not (registered l s) ∧ (0 <ᵇ holderCount l s)) eq) (exit-idle l s i)
  idle-step {s} (stopClient l) _ eq (d , p , dr , q , h , f , a , w , wr) =
    keepI (from-guard (running l s ∧ not (nonEmpty (lookup′ l (held s))) ∧ not (mustFail l s)) eq)
      (d , p , dr , q , h , delete-empty l (inflight s) f , a , w , wr)
  idle-step {s} (offer l _ _ _) _ eq i = keepI (from-guard (PeerMap.member l (clientUp s)) eq) i
  idle-step (focus _) _ eq i = keepI (just-injective eq) i
  idle-step (unfocus _) _ eq i = keepI (just-injective eq) i
  idle-step {s} (prune _) _ eq i with pendingSweep s
  ... | nothing = keepI (just-injective eq) i
  ... | just _ with eq
  ...   | ()
  idle-step {s} sweepOffers _ eq i with pendingSweep s
  ... | just _ = keepI (just-injective eq) i
  ... | nothing with eq
  ...   | ()
  idle-step wake not-wake _ _ = ⊥-elim (not-wake refl)
  idle-step {s} (decide _ _ _) _ eq (d , _) = ⊥-elim (guard-off (deciding s) d eq)
  idle-step {s} publish _ eq (_ , p , dr , _) =
    ⊥-elim (guard-off (nonEmpty (toPublish s) ∨ nonEmpty (dropsToPublish s))
      (cong₂ (λ x y → nonEmpty x ∨ nonEmpty y) p dr) eq)
  idle-step {s} (pop l) _ eq (_ , _ , _ , q , _)
    with running l s ∧ not (mustFail l s) | lookup′ l (held s) | lookup′ l (queue s) | q l
  ... | false | _ | _ | _ with eq
  ...   | ()
  idle-step {s} (pop l) _ eq (_ , _ , _ , q , _) | true | _ ∷ _ | _ | _ with eq
  ... | ()
  idle-step {s} (pop l) _ eq (_ , _ , _ , q , _) | true | [] | [] | _ with eq
  ... | ()
  idle-step {s} (pop l) _ eq (_ , _ , _ , q , _) | true | [] | _ ∷ _ | ()
  idle-step {s} (send l) _ eq (_ , _ , _ , _ , h , _)
    with running l s ∧ not (mustFail l s) ∧ (pipeUsage l s <ᵇ (1 ⊔ depth)) | lookup′ l (held s) | h l
  ... | false | _ | _ with eq
  ...   | ()
  idle-step {s} (send l) _ eq (_ , _ , _ , _ , h , _) | true | [] | _ with eq
  ... | ()
  idle-step {s} (send l) _ eq (_ , _ , _ , _ , h , _) | true | _ ∷ _ | ()
  idle-step {s} (reply l) _ eq (_ , _ , _ , _ , _ , f , _)
    with running l s ∧ not (mustFail l s) ∧ not (busy l s) | lookup′ l (inflight s) | f l
  ... | false | _ | _ with eq
  ...   | ()
  idle-step {s} (reply l) _ eq (_ , _ , _ , _ , _ , f , _) | true | [] | _ with eq
  ... | ()
  idle-step {s} (reply l) _ eq (_ , _ , _ , _ , _ , f , _) | true | _ ∷ _ | ()
  idle-step {s} (processBody l _ _) _ eq (_ , _ , _ , _ , _ , _ , a , _)
    with lookup′ l (arrived s) | a l
  ... | [] | _ with eq
  ...   | ()
  idle-step {s} (processBody l _ _) _ eq (_ , _ , _ , _ , _ , _ , a , _) | _ ∷ _ | ()
  idle-step {s} (processTxs l _ _) _ eq (_ , _ , _ , _ , _ , _ , a , _)
    with lookup′ l (arrived s) | a l
  ... | [] | _ with eq
  ...   | ()
  idle-step {s} (processTxs l _ _) _ eq (_ , _ , _ , _ , _ , _ , a , _) | _ ∷ _ | ()
  idle-step {s} (fail l) _ eq i@(_ , _ , _ , _ , h , f , a , w , wr) with exit-idle l s i
  ... | d′ , p′ , dr′ , q′ , _ =
    keepI (from-guard (running l s ∨ busy l s ∨ mustFail l s) eq)
      (d′ , p′ , dr′ , q′ , delete-empty l (held s) h , delete-empty l (inflight s) f ,
       delete-empty l (arrived s) a , delete-empty l (writing s) w , delete-none l (written s) wr)
  idle-step {s} (writeDone l _) _ eq (_ , _ , _ , _ , _ , _ , _ , w , _)
    with lookup′ l (writing s) | w l
  ... | [] | _ with eq
  ...   | ()
  idle-step {s} (writeDone l _) _ eq (_ , _ , _ , _ , _ , _ , _ , w , _) | _ ∷ _ | ()
  idle-step {s} (writeDoneWithJobs l _ _) _ eq (_ , _ , _ , _ , _ , _ , _ , w , _)
    with lookup′ l (writing s) | w l
  ... | [] | _ with eq
  ...   | ()
  idle-step {s} (writeDoneWithJobs l _ _) _ eq (_ , _ , _ , _ , _ , _ , _ , w , _) | _ ∷ _ | ()
  idle-step {s} (settleBody l _) _ eq (_ , _ , _ , _ , _ , _ , _ , _ , wr)
    with PeerMap.lookup l (written s) | wr l
  ... | nothing | _ with eq
  ...   | ()
  idle-step {s} (settleBody l _) _ eq (_ , _ , _ , _ , _ , _ , _ , _ , wr) | just _ | ()
  idle-step {s} (settleExtra l _) _ eq (_ , _ , _ , _ , _ , _ , _ , _ , wr)
    with PeerMap.lookup l (written s) | wr l
  ... | nothing | _ with eq
  ...   | ()
  idle-step {s} (settleExtra l _) _ eq (_ , _ , _ , _ , _ , _ , _ , _ , wr) | just _ | ()
  idle-step {s} (settleTxs l _) _ eq (_ , _ , _ , _ , _ , _ , _ , _ , wr)
    with PeerMap.lookup l (written s) | wr l
  ... | nothing | _ with eq
  ...   | ()
  idle-step {s} (settleTxs l _) _ eq (_ , _ , _ , _ , _ , _ , _ , _ , wr) | just _ | ()

  -- No settlement is enabled while every written slot is empty.
  idle-no-settle : ∀ {s t} l q → Idle s → step s (settleBody l q) ≡ just t → ⊥
  idle-no-settle {s} l q (_ , _ , _ , _ , _ , _ , _ , _ , wr) eq with PeerMap.lookup l (written s) | wr l
  ... | nothing | _ with eq
  ...   | ()
  idle-no-settle {s} l q (_ , _ , _ , _ , _ , _ , _ , _ , wr) eq | just _ | ()

  -- From an idle state, no finite continuation without a wake emits AcquiredEb for the point.
  idle-forever : ∀ p {s w t} → Run s w t → All (_≢ wake) w → Idle s → nAcqEbP p w ≡ 0
  idle-forever p stop [] i = refl
  idle-forever p (internal () _) _ _
  idle-forever p {s} (visibleStep {a = a} eq run) (not-wake ∷ rest) i with isAcq p a in counted
  ... | false = idle-forever p run rest (idle-step a not-wake eq i)
  ... | true with acq-only p a counted
  ...   | l , refl = ⊥-elim (idle-no-settle {s} l p i eq)

-- The concrete controls use upstream byte sizes: an ordinary peer's cap of 5 000 000,
-- 40-byte EB bodies (the encoding of a singleton reference map: map header plus one
-- 34-byte hash and a 5-byte size), the 524 288-byte body bound, natural-number peers and
-- points (slot = point), and the node's pipeline depth 150.
-- Haskell: defaultLeiosFetchStaticEnv LF/Decision.hs:757-765; leiosFetchPipelineDepth N/Network/LeiosFetch.hs:20-21;
--          sizeEndorserBlockReference/encodeEndorserBlock C/Leios/Types.hs:391-413
module Concrete where
  open Forever ℕ ℕ Nat._≟_ Nat._≟_ (λ n → n) (λ _ → 5000000) 150 (λ _ → true) (λ _ → 40) public

  -- The successor of an enabled step, or the same state when the step is disabled.
  runWord : St → List Act → St
  runWord s [] = s
  runWord s (a ∷ w) with step s a
  ... | nothing = s
  ... | just t = runWord t w

  -- Whether every step of a word is enabled in turn.
  enabled : St → List Act → Bool
  enabled s [] = true
  enabled s (a ∷ w) with step s a
  ... | nothing = false
  ... | just t = enabled t w

  -- An enabled word is a run to its computed successor.
  replay : ∀ s w → enabled s w ≡ true → Run s w (runWord s w)
  replay s [] _ = stop
  replay s (a ∷ w) ok with step s a in eq
  ... | just t = visibleStep eq (replay t w ok)
  ... | nothing with ok
  ...   | ()

  -- A decision ranks points; orderOffers reads only the point of each entry.
  -- Haskell: fetchPriorityTiers LF/Decision.hs:869-880
  ranked : List ℕ → List Offer
  ranked = map (λ q → q , nothing , Offered.closure)

  -- Keep the pool's own job order.
  -- Haskell: pickJobs LF/Decision.hs:1134-1149
  poolOrder : ℕ → JobPool → JobPool
  poolOrder _ jobs = jobs

  ------------------------------------------------------------------------
  -- NO-WAKE. Conditional on the ledger decoder assumption: the ledger accepts an EB whose
  -- only tx reference declares a size strictly above 5 MB (here 6 000 000), within the
  -- 12 MiB closure bound. Q's offers pass the pinned receiver checks; Q need not be a
  -- stock sender. Q = 0, P' = 6, P = 7. Q fetches P' with its single
  -- oversized job, then offers P; the decision stops at P' with zero balance and nothing
  -- signals the loop again.

  -- LeiosNotify body offers carry no bound; the forecast gives the 512 KiB body bound.
  -- Haskell: forecastEbBounds LF/Kernel.hs:563-564; eEbBounds LF/Decision.hs:1041-1043
  wideForecast : ℕ → Maybe ℕ
  wideForecast _ = just 524288

  -- With no horizon or while neither point is stale, the high tier is ranked oldest first.
  -- Haskell: fetchPriorityTiers LF/Decision.hs:869-880
  oldestFirst : ℕ → List Offer
  oldestFirst _ = ranked (6 ∷ 7 ∷ [])

  -- The oversized reference forms a solo job of 6 000 000 bytes.
  -- Haskell: newLeiosJobPool LF/Decision.hs:352-356; mkJobPool LF/Jobs.hs:125-128,148-158; settleBody LF/Client/Replies.hs:410-420
  soloJob : JobPool
  soloJob = (0 , job (0 ∷ []) 6000000) ∷ []

  -- Fetch P' with its oversized job, offer its closure and then P, and run the stalling decision.
  -- Q has relayed accepted announcements for both points before offering them.
  -- Haskell: leiosNotifyClient N/Network/NodeToNode/LeiosNotify.hs:128-156;
  --          announcedIt C/MiniProtocol/LeiosNotify/Client/State.hs:234-277;
  --          onNewLeiosAnnouncement LF/Kernel.hs:486-504; checkedEb LF/Client/Replies.hs:366-374;
  --          pickJobs/NextJobOverBudget LF/Decision.hs:1137-1143; requestClosure LF/Decision.hs:974-977
  blockWord : List Act
  blockWord =
    register 0 ∷ focus 6 ∷ offer 0 6 nothing (Offered.body 40) ∷
    wake ∷ decide wideForecast poolOrder oldestFirst ∷
    publish ∷ pop 0 ∷ send 0 ∷ reply 0 ∷ processBody 0 6 true ∷
    writeDoneWithJobs 0 6 soloJob ∷ settleBody 0 6 ∷
    offer 0 6 nothing Offered.closure ∷ focus 7 ∷ offer 0 7 nothing (Offered.body 40) ∷
    wake ∷ decide wideForecast poolOrder oldestFirst ∷ []

  -- The stalled state, which is also the tier-reorder control.
  blockState : St
  blockState = runWord s₀ blockWord

  -- The prefix is a run of the machine.
  block-run : Run s₀ blockWord blockState
  block-run = replay s₀ blockWord refl

  private
    -- Lift a check at keys 0, 1 and above to every key.
    keys : ∀ {V : Set} (f : ℕ → V) {v : V} → f 0 ≡ v → f 1 ≡ v → (∀ n → f (suc (suc n)) ≡ v) → ∀ l → f l ≡ v
    keys f z o r zero = z
    keys f z o r (suc zero) = o
    keys f z o r (suc (suc n)) = r n

  -- The stalled state is idle: nothing is deciding, staged, queued, in flight or written.
  block-idle : Idle blockState
  block-idle =
    refl , refl , refl ,
    keys (λ l → lookup′ l (queue blockState)) refl refl (λ _ → refl) ,
    keys (λ l → lookup′ l (held blockState)) refl refl (λ _ → refl) ,
    keys (λ l → lookup′ l (inflight blockState)) refl refl (λ _ → refl) ,
    keys (λ l → lookup′ l (arrived blockState)) refl refl (λ _ → refl) ,
    keys (λ l → lookup′ l (writing blockState)) refl refl (λ _ → refl) ,
    keys (λ l → PeerMap.lookup l (written blockState)) refl refl (λ _ → refl)

  -- The decision signal is not raised.
  block-unsignalled : ready blockState ≡ false
  block-unsignalled = refl

  -- Wake is disabled.
  block-no-wake : step blockState wake ≡ nothing
  block-no-wake = refl

  -- No decision is enabled.
  block-no-decide : ∀ fc pick order → step blockState (decide fc pick order) ≡ nothing
  block-no-decide _ _ _ = refl

  -- P is still missing at the stall.
  block-missing : at 7 blockState ≡ just noBody
  block-missing = refl

  -- Tier reorder: once P' alone is stale, a signalled decision ranks P first and requests it.
  -- Haskell: fetchPriorityTiers/stale LF/Decision.hs:869-880; mbHorizon LF/Kernel.hs:568-580
  block-tier-eligible :
    toPublish (runWord (record blockState { ready = true })
                       (wake ∷ decide wideForecast poolOrder (λ _ → ranked (7 ∷ 6 ∷ [])) ∷ []))
      ≡ req 1 0 7 (Req₀.body 7 40 524288) 40 ∷ []
  block-tier-eligible = refl

  -- tier-reorder: from the stall, no finite continuation without a wake emits AcquiredEb for P.
  -- Conditional on the ledger decoder assumption (a missing reference strictly above 5 MB, within the closure bound).
  tier-reorder-starves : ∀ {w t′} → Run blockState w t′ → All (_≢ wake) w → nAcqEbP 7 w ≡ 0
  tier-reorder-starves run nw = idle-forever 7 run nw block-idle

  -- prune-blocker: the immutable tip passes P' (not P), and the offers are swept, without a signal.
  -- Haskell: pruneLeiosFetchToImmTip LF/Kernel.hs:655-667; leiosImmutableTipPruner N/NodeKernel.hs:884-897
  pruneWord : List Act
  pruneWord = blockWord ++ prune 7 ∷ sweepOffers ∷ []

  -- The state after the unsignalled prune.
  pruneState : St
  pruneState = runWord s₀ pruneWord

  -- The prefix is a run of the machine.
  prune-run : Run s₀ pruneWord pruneState
  prune-run = replay s₀ pruneWord refl

  -- The blocker is gone and Q's sole stored offer is P's body.
  prune-offers : lookup′ 0 (offers pruneState) ≡ (7 , nothing , Offered.body 40) ∷ []
  prune-offers = refl

  -- P is still missing and P' is no longer tracked.
  prune-tracked : at 7 pruneState ≡ just noBody × at 6 pruneState ≡ nothing
  prune-tracked = refl , refl

  -- The decision signal is still not raised.
  prune-unsignalled : ready pruneState ≡ false
  prune-unsignalled = refl

  -- The pruned state is idle.
  prune-idle : Idle pruneState
  prune-idle =
    refl , refl , refl ,
    keys (λ l → lookup′ l (queue pruneState)) refl refl (λ _ → refl) ,
    keys (λ l → lookup′ l (held pruneState)) refl refl (λ _ → refl) ,
    keys (λ l → lookup′ l (inflight pruneState)) refl refl (λ _ → refl) ,
    keys (λ l → lookup′ l (arrived pruneState)) refl refl (λ _ → refl) ,
    keys (λ l → lookup′ l (writing pruneState)) refl refl (λ _ → refl) ,
    keys (λ l → PeerMap.lookup l (written pruneState)) refl refl (λ _ → refl)

  -- Spot checks of Pending clauses other than the signal: P focused, no live charge,
  -- Q's byte and request indices absent, Q's client running and not failing.
  prune-near-pending :
    focused (out pruneState) 7 ≡ true × live pruneState ≡ [] ×
    PeerMap.lookup 0 (requestedBytes (out pruneState)) ≡ nothing ×
    PeerMap.lookup 0 (requestedEbsPerPeer (out pruneState)) ≡ nothing ×
    PeerMap.lookup 0 (requestedJobsPerPeer (out pruneState)) ≡ nothing ×
    PointMap.lookup 7 (requestedEbPeers (out pruneState)) ≡ nothing ×
    PeerMap.findWithDefault false 0 (clientUp pruneState) ≡ true ×
    PeerMap.findWithDefault false 0 (failing pruneState) ≡ false
  prune-near-pending = refl , refl , refl , refl , refl , refl , refl , refl

  -- A signalled decision would request P.
  prune-eligible :
    toPublish (runWord (record pruneState { ready = true })
                       (wake ∷ decide wideForecast poolOrder oldestFirst ∷ []))
      ≡ req 1 0 7 (Req₀.body 7 40 524288) 40 ∷ []
  prune-eligible = refl

  -- prune-blocker: from the pruned state, no finite continuation without a wake emits AcquiredEb for P.
  -- Conditional on the ledger decoder assumption (a missing reference strictly above 5 MB, within the closure bound).
  prune-blocker-starves : ∀ {w t′} → Run pruneState w t′ → All (_≢ wake) w → nAcqEbP 7 w ≡ 0
  prune-blocker-starves run nw = idle-forever 7 run nw prune-idle
