{-# OPTIONS --guardedness #-}

-- F3 at upstream commit 89d8569de16c99bbea4d160bdd728e5c5ddd64fc.
-- C/ = ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/.
-- C/MiniProtocol/LeiosFetch/Client.hs:91-102,109-137,139-168 gives next,
-- collection, the held-job send, reply handling and drain.
-- C/MiniProtocol/LeiosFetch/Client/Replies.hs:233-240 supplies the stop signal.
-- C/MiniProtocol/LeiosNotify/Client.hs:151-184 supplies the stop-priority discipline.
-- typed-protocols Driver.hs:315-322 distinguishes the poll from its fallback.
-- FIFO replies are indistinguishable. The modeled depth is two.
module Cardano_network.LeiosFetchKernel.StopAtDepth where

open import Data.Bool using (Bool; false; true; _∧_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.Maybe using (Maybe; nothing; just)
import Data.Maybe as Maybe
import Data.Maybe.Relation.Unary.All as All
open import Data.Nat using (ℕ; zero; suc; _+_; _<ᵇ_)
open import Data.Nat.Properties using (+-suc)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)

import Cardano_network.mini-protocols.node2node.LeiosNotifyPipeLookahead.OperationalTree as OperationalTree

-- The fixed policy gives stop priority and leaves jobs queued at full depth.
data Mode : Set where
  AsBuilt Fixed : Mode

-- Record whether the client is polling, waiting in next, or holding a job.
data Ph : Set where
  idle inNext holding sendHeld draining finished : Ph

-- Count queued jobs and distinguish outstanding replies from ready replies.
record St : Set where
  constructor st
  field
    ph : Ph
    stopSig : Bool
    jobs out ready : ℕ

open St public

-- All modeled decisions and their environment inputs are observable.
data Act : Set where
  assign terminate request arrive collect poll takeJob dropHeld startDrain done : Act

-- The client begins idle without queued jobs or requests in flight.
s₀ : St
s₀ = st idle false 0 0 0

private
  -- The model keeps two pipeline slots.
  k : ℕ
  k = 2

  -- Ready replies occupy slots until the client collects them.
  belowDepth : ℕ → ℕ → Bool
  belowDepth o r = (o + r) <ᵇ k

  -- As-built collection and held-job handling ignore the stop signal.
  continuing : Bool → Mode → Bool
  continuing false _ = true
  continuing true AsBuilt = true
  continuing true Fixed = false

  -- Only the as-built client can wait for another job at full depth.
  canTake : Mode → ℕ → ℕ → Bool
  canTake m o r with belowDepth o r
  ... | true = true
  ... | false with m
  ...   | AsBuilt = true
  ...   | Fixed = false

  -- Offer an action when its guard holds.
  when : Bool → St → Maybe St
  when false _ = nothing
  when true t = just t

  -- A send is available directly at depth zero or after the second collect or poll.
  sendTarget : St → Maybe St
  sendTarget (st holding b j zero zero) = just (st idle b j 1 zero)
  sendTarget (st sendHeld b j o r) = just (st idle b j (suc o) r)
  sendTarget _ = nothing

  -- Dispatch client and environment actions before applying the stop-signal update.
  advance : Mode → St → Act → Maybe St
  advance _ s assign = just (record s { jobs = suc (jobs s) })
  advance _ s@(st _ false _ _ _) terminate = just s
  advance _ _ terminate = nothing
  advance _ s arrive with out s
  ... | zero = nothing
  ... | suc n = just (record s { out = n ; ready = suc (ready s) })
  advance m (st idle b j o (suc r)) collect =
    when (continuing b m) (st idle b j o r)
  advance m (st holding b j o (suc r)) collect =
    when (continuing b m) (st sendHeld b j o r)
  advance _ (st draining b j o (suc r)) collect = just (st draining b j o r)
  advance _ _ collect = nothing
  -- A failed Collect Just poll commits to its fallback even if a reply then arrives.
  advance m (st idle b j (suc o) zero) poll =
    when (continuing b m ∧ canTake m (suc o) 0) (st inNext b j (suc o) zero)
  advance m (st holding b j (suc o) zero) poll =
    when (continuing b m ∧ belowDepth (suc o) 0) (st sendHeld b j (suc o) zero)
  advance _ _ poll = nothing
  advance _ (st idle false (suc j) zero zero) takeJob =
    just (st holding false j zero zero)
  advance m (st inNext false (suc j) o r) takeJob =
    when (canTake m o r) (st holding false j o r)
  advance _ _ takeJob = nothing
  advance _ (st inNext true j o r) startDrain = just (st draining true j o r)
  advance Fixed (st idle true j o r) startDrain = just (st draining true j o r)
  advance AsBuilt (st idle true j zero zero) startDrain = just (st draining true j zero zero)
  advance _ _ startDrain = nothing
  advance Fixed (st holding true j o r) dropHeld = just (st draining true j o r)
  advance Fixed (st sendHeld true j o r) dropHeld = just (st draining true j o r)
  advance _ _ dropHeld = nothing
  -- In Fixed, request marks the client's commitment in the STM decision that
  -- checks stop. Once that decision sees Terminate, it cannot commit a request.
  -- The driver yields separately. A prior commitment can still reach the wire
  -- after Terminate, in the ephemeral window with no blocking before yield.
  -- See LeiosNotify/Client.hs:151-184 and typed-protocols Driver.hs:304-307.
  -- A dropped job is refunded by unregister.
  advance m s request with continuing (stopSig s) m
  ... | false = nothing
  ... | true = sendTarget s
  advance _ (st draining b j zero zero) done = just (st finished b j zero zero)
  advance _ _ done = nothing

  -- Terminate sets the stop signal, which then stays set.
  signalAfter : Bool → Act → Bool
  signalAfter _ terminate = true
  signalAfter b _ = b

-- Apply the chosen transition and its stop-signal effect.
step : Mode → St → Act → Maybe St
step m s a = Maybe.map (λ t → record t { stopSig = signalAfter (stopSig s) a }) (advance m s a)

-- Count requests in a suffix using the stop signal at its start.
lateFrom : Bool → List Act → ℕ
lateFrom _ [] = 0
lateFrom _ (terminate ∷ w) = lateFrom true w
lateFrom false (request ∷ w) = lateFrom false w
lateFrom true (request ∷ w) = suc (lateFrom true w)
lateFrom b (_ ∷ w) = lateFrom b w

-- Count request actions after the first terminate action (commitments in Fixed).
lateRequests : List Act → ℕ
lateRequests = lateFrom false

private
  -- Pair a candidate target with the equation identifying it as the step result.
  visible-result : ∀ {m s a} (target : Maybe St) → step m s a ≡ target →
    Maybe (Σ[ t ∈ St ] step m s a ≡ just t)
  visible-result nothing _ = nothing
  visible-result (just t) eq = just (t , eq)

  -- Forgetting the step equation recovers the original candidate.
  visible-result-target : ∀ {m s a} (target : Maybe St) (eq : step m s a ≡ target) →
    Maybe.map proj₁ (visible-result {m} {s} {a} target eq) ≡ target
  visible-result-target nothing _ = refl
  visible-result-target (just _) _ = refl

  -- A successful application of step gives the target and its transition proof.
  visible : (m : Mode) (s : St) (a : Act) → Maybe (Σ[ t ∈ St ] step m s a ≡ just t)
  visible m s a = visible-result {m} {s} {a} (step m s a) refl

  -- Every successful step appears in the visible offer map.
  visible-complete : ∀ {m s a t} → step m s a ≡ just t →
    Maybe.map proj₁ (visible m s a) ≡ just t
  visible-complete {m} {s} {a} eq =
    trans (visible-result-target {m} {s} {a} (step m s a) refl) eq

  -- All scheduler choices are visible.
  hidden : (s : St) → ⊥ → Maybe (Σ[ t ∈ St ] ⊥)
  hidden s ()

  -- The hidden relation is empty.
  hidden-complete : ∀ {s t} → ⊥ → Σ[ c ∈ ⊥ ] Maybe.map proj₁ (hidden s c) ≡ just t
  hidden-complete ()

-- Compile the machine for each stop policy.
module Inst (m : Mode) =
  OperationalTree St Act ⊥ ⊥ (λ s a t → step m s a ≡ just t) (λ _ _ → ⊥)
    (visible m) hidden
    (λ {s a t} → visible-complete {m} {s} {a} {t})
    (λ {s t} → hidden-complete {s} {t})
    (λ _ → nothing) (λ _ → refl) (λ _ → refl)

open Inst public using (Run; stop; internal; visibleStep; run-intro; run-elim)

-- The process starts at the supplied machine state.
Sys : (m : Mode) → St → Inst.Proc m
Sys = Inst.tree

-- An action is observed as the compiler's operation event.
event : ∀ {m} → Act → Inst.LTS.Event m
event {m} = Inst.event m

-- Use the compiler's termination-free trace relation.
module Traces = Inst.Traces

private
  -- Instantiate the as-built process trace relation.
  module AsBuiltTraces = Traces AsBuilt

  -- Instantiate the fixed process trace relation.
  module FixedTraces = Traces Fixed

  -- Append consecutive executions at their common endpoint.
  append-run : ∀ {m s u t w v} → Run m s w u → Run m u v t → Run m s (w ++ v) t
  append-run stop ys = ys
  append-run (internal () _) _
  append-run (visibleStep eq xs) ys = visibleStep eq (append-run xs ys)

  -- Send two jobs without receiving a reply.
  pipeline-word : List Act
  pipeline-word = takeJob ∷ request ∷ poll ∷ takeJob ∷ poll ∷ request ∷ []

  -- Both pipeline slots can be used in either mode.
  pipeline-run : ∀ {m j} → Run m (st idle false (2 + j) 0 0) pipeline-word (st idle false j 2 0)
  pipeline-run {m} {j} =
    visibleStep {m = m} {t = st holding false (suc j) 0 0} refl $
    visibleStep {t = st idle false (suc j) 1 0} refl $
    visibleStep {t = st inNext false (suc j) 1 0} refl $
    visibleStep {t = st holding false j 1 0} refl $
    visibleStep {t = st sendHeld false j 1 0} refl $
    visibleStep {t = st idle false j 2 0} refl stop

  -- Fill both pipeline slots with one job still queued.
  full-word : List Act
  full-word = assign ∷ assign ∷ assign ∷ pipeline-word

  -- Both slots are occupied and no reply is ready for collection.
  tF′ : St
  tF′ = st idle false 1 2 0

  -- Both policies can reach full depth with a job still queued.
  full-run : ∀ m → Run m s₀ full-word tF′
  full-run m =
    visibleStep {m = m} {t = st idle false 1 0 0} refl $
    visibleStep {t = st idle false 2 0 0} refl $
    visibleStep {t = st idle false 3 0 0} refl $
    pipeline-run {m} {1}

  -- The as-built client holds the third job with no reply ready when stop arrives.
  tB : St
  tB = st holding true 0 2 0

  -- Dequeuing the third job brings the as-built client into the blind wait.
  blind-wait-run : Run AsBuilt s₀ (full-word ++ poll ∷ takeJob ∷ terminate ∷ []) tB
  blind-wait-run = append-run (full-run AsBuilt) $
    visibleStep {t = st inNext false 1 2 0} refl $
    visibleStep {t = st holding false 0 2 0} refl $
    visibleStep {t = tB} refl stop

  -- The client sends the held job, drains both replies and finishes.
  late-end : St
  late-end = st finished true 0 0 0

  -- Both pipeline slots are occupied after sending the only two queued jobs.
  pipelines-end : St
  pipelines-end = st idle false 0 2 0

-- The as-built client sends its held request after stop, then drains.
late-word : List Act
late-word = full-word ++
  poll ∷ takeJob ∷ terminate ∷ arrive ∷ collect ∷ request ∷ poll ∷ startDrain ∷
  arrive ∷ collect ∷ arrive ∷ collect ∷ done ∷ []

-- The as-built word reaches the finished state.
late-run : Run AsBuilt s₀ late-word late-end
late-run = append-run blind-wait-run $
  visibleStep {t = st holding true 0 1 1} refl $
  visibleStep {t = st sendHeld true 0 1 0} refl $
  visibleStep {t = st idle true 0 2 0} refl $
  visibleStep {t = st inNext true 0 2 0} refl $
  visibleStep {t = st draining true 0 2 0} refl $
  visibleStep {t = st draining true 0 1 1} refl $
  visibleStep {t = st draining true 0 1 0} refl $
  visibleStep {t = st draining true 0 0 1} refl $
  visibleStep {t = st draining true 0 0 0} refl $
  visibleStep {t = late-end} refl stop

-- Exactly one request is sent after the stop signal.
late-count : lateRequests late-word ≡ 1
late-count = refl

-- The late request word is realized by the as-built process.
late-trace : Sys AsBuilt s₀ AsBuiltTraces.⟹∖√⟨ map (event {m = AsBuilt}) late-word ⟩
  Sys AsBuilt late-end
late-trace = run-intro AsBuilt {es = late-word} late-run

private
  -- At depth one, a reply arrives after the idle poll and before next dequeues a job.
  below-depth-word : List Act
  below-depth-word =
    assign ∷ assign ∷ takeJob ∷ request ∷ poll ∷ arrive ∷ takeJob ∷
    terminate ∷ collect ∷ request ∷ []

-- The as-built client also sends after stop with a held job below full depth.
late-below-depth :
  Run AsBuilt s₀ below-depth-word (st idle true 0 1 0) ×
  lateRequests below-depth-word ≡ 1
late-below-depth =
  (visibleStep {t = st idle false 1 0 0} refl $
   visibleStep {t = st idle false 2 0 0} refl $
   visibleStep {t = st holding false 1 0 0} refl $
   visibleStep {t = st idle false 1 1 0} refl $
   visibleStep {t = st inNext false 1 1 0} refl $
   visibleStep {t = st inNext false 1 0 1} refl $
   visibleStep {t = st holding false 0 0 1} refl $
   visibleStep {t = st holding true 0 0 1} refl $
   visibleStep {t = st sendHeld true 0 0 0} refl $
   visibleStep {t = st idle true 0 1 0} refl stop) , refl

-- The client waiting for a reply with a held job cannot start draining.
blind-wait : step AsBuilt tB startDrain ≡ nothing
blind-wait = refl

-- The fixed client starts draining from idle with or without a ready reply.
fixed-sees-stop : ∀ {j o r} → step Fixed (st idle true j o r) startDrain ≡ just (st draining true j o r)
fixed-sees-stop = refl

-- With a reply already ready, the fixed client can reach the stop-priority transition.
fixed-sees-stop-ready : Run Fixed s₀
  (full-word ++ arrive ∷ terminate ∷ startDrain ∷ []) (st draining true 1 1 1)
fixed-sees-stop-ready = append-run (full-run Fixed) $
  visibleStep {t = st idle false 1 1 1} refl $
  visibleStep {t = st idle true 1 1 1} refl $
  visibleStep fixed-sees-stop stop

-- The fixed client cannot dequeue directly from this full-depth idle state.
fixed-no-take : step Fixed tF′ takeJob ≡ nothing
fixed-no-take = refl

private
  -- Both phases retain a job that has been removed from the queue.
  holdsJob : Ph → Bool
  holdsJob holding = true
  holdsJob sendHeld = true
  holdsJob _ = false

-- A held job requires strictly fewer than k uncollected replies (out + ready).
HeldBelowDepth : St → Set
HeldBelowDepth s = holdsJob (ph s) ≡ true → belowDepth (out s) (ready s) ≡ true

private
  -- Fixed can take a job exactly when the pipeline is below depth.
  canTake-fixed : ∀ o r → canTake Fixed o r ≡ belowDepth o r
  canTake-fixed o r with belowDepth o r
  ... | false = refl
  ... | true = refl

  -- Removing one uncollected reply preserves the bound for the two-slot model.
  pred-below-depth : ∀ n → (suc n <ᵇ k) ≡ true → (n <ᵇ k) ≡ true
  pred-below-depth zero _ = refl
  pred-below-depth (suc _) ()

  -- A guarded transition only needs an invariant proof when the guard holds.
  when-preserves-depth : ∀ {b t} → (b ≡ true → HeldBelowDepth t) →
    All.All HeldBelowDepth (when b t)
  when-preserves-depth {false} _ = All.nothing
  when-preserves-depth {true} inv = All.just (inv refl)

  -- Every successful request clears the held slot and returns to idle.
  sendTarget-preserves-depth : ∀ s → All.All HeldBelowDepth (sendTarget s)
  sendTarget-preserves-depth (st holding _ _ zero zero) = All.just (λ ())
  sendTarget-preserves-depth (st holding _ _ zero (suc _)) = All.nothing
  sendTarget-preserves-depth (st holding _ _ (suc _) _) = All.nothing
  sendTarget-preserves-depth (st sendHeld _ _ _ _) = All.just (λ ())
  sendTarget-preserves-depth (st idle _ _ _ _) = All.nothing
  sendTarget-preserves-depth (st inNext _ _ _ _) = All.nothing
  sendTarget-preserves-depth (st draining _ _ _ _) = All.nothing
  sendTarget-preserves-depth (st finished _ _ _ _) = All.nothing

  -- Taking a job requires spare capacity, and arrival preserves occupancy.
  -- Collection lowers occupancy, and committing a request clears the held slot.
  advance-preserves-depth : ∀ s a → HeldBelowDepth s → All.All HeldBelowDepth (advance Fixed s a)
  advance-preserves-depth s assign inv = All.just inv
  advance-preserves-depth (st _ false _ _ _) terminate inv = All.just inv
  advance-preserves-depth (st _ true _ _ _) terminate _ = All.nothing
  advance-preserves-depth (st _ _ _ zero _) arrive _ = All.nothing
  advance-preserves-depth (st _ _ _ (suc o) r) arrive inv = All.just λ held →
    trans (cong (λ n → n <ᵇ k) (+-suc o r)) (inv held)
  advance-preserves-depth (st idle b j o (suc r)) collect _ =
    when-preserves-depth {b = continuing b Fixed} {t = st idle b j o r} (λ _ ())
  advance-preserves-depth (st holding b j o (suc r)) collect inv =
    when-preserves-depth {b = continuing b Fixed} {t = st sendHeld b j o r} λ _ _ →
      pred-below-depth (o + r) (trans (cong (λ n → n <ᵇ k) (sym (+-suc o r))) (inv refl))
  advance-preserves-depth (st draining _ _ _ (suc _)) collect _ = All.just (λ ())
  advance-preserves-depth (st idle _ _ _ zero) collect _ = All.nothing
  advance-preserves-depth (st holding _ _ _ zero) collect _ = All.nothing
  advance-preserves-depth (st draining _ _ _ zero) collect _ = All.nothing
  advance-preserves-depth (st inNext _ _ _ _) collect _ = All.nothing
  advance-preserves-depth (st sendHeld _ _ _ _) collect _ = All.nothing
  advance-preserves-depth (st finished _ _ _ _) collect _ = All.nothing
  advance-preserves-depth (st idle b j (suc o) zero) poll _ =
    when-preserves-depth {b = continuing b Fixed ∧ canTake Fixed (suc o) zero}
      {t = st inNext b j (suc o) zero} (λ _ ())
  advance-preserves-depth (st holding b j (suc o) zero) poll inv =
    when-preserves-depth {b = continuing b Fixed ∧ belowDepth (suc o) zero}
      {t = st sendHeld b j (suc o) zero} (λ _ → inv)
  advance-preserves-depth (st idle _ _ zero _) poll _ = All.nothing
  advance-preserves-depth (st idle _ _ (suc _) (suc _)) poll _ = All.nothing
  advance-preserves-depth (st holding _ _ zero _) poll _ = All.nothing
  advance-preserves-depth (st holding _ _ (suc _) (suc _)) poll _ = All.nothing
  advance-preserves-depth (st inNext _ _ _ _) poll _ = All.nothing
  advance-preserves-depth (st sendHeld _ _ _ _) poll _ = All.nothing
  advance-preserves-depth (st draining _ _ _ _) poll _ = All.nothing
  advance-preserves-depth (st finished _ _ _ _) poll _ = All.nothing
  advance-preserves-depth (st idle false (suc _) zero zero) takeJob _ = All.just (λ _ → refl)
  advance-preserves-depth (st inNext false (suc j) o r) takeJob _ =
    when-preserves-depth {b = canTake Fixed o r} {t = st holding false j o r} λ guard _ →
      trans (sym (canTake-fixed o r)) guard
  advance-preserves-depth (st idle true _ _ _) takeJob _ = All.nothing
  advance-preserves-depth (st idle false zero _ _) takeJob _ = All.nothing
  advance-preserves-depth (st idle false (suc _) zero (suc _)) takeJob _ = All.nothing
  advance-preserves-depth (st idle false (suc _) (suc _) _) takeJob _ = All.nothing
  advance-preserves-depth (st inNext true _ _ _) takeJob _ = All.nothing
  advance-preserves-depth (st inNext false zero _ _) takeJob _ = All.nothing
  advance-preserves-depth (st holding _ _ _ _) takeJob _ = All.nothing
  advance-preserves-depth (st sendHeld _ _ _ _) takeJob _ = All.nothing
  advance-preserves-depth (st draining _ _ _ _) takeJob _ = All.nothing
  advance-preserves-depth (st finished _ _ _ _) takeJob _ = All.nothing
  advance-preserves-depth (st idle true _ _ _) startDrain _ = All.just (λ ())
  advance-preserves-depth (st inNext true _ _ _) startDrain _ = All.just (λ ())
  advance-preserves-depth (st idle false _ _ _) startDrain _ = All.nothing
  advance-preserves-depth (st inNext false _ _ _) startDrain _ = All.nothing
  advance-preserves-depth (st holding _ _ _ _) startDrain _ = All.nothing
  advance-preserves-depth (st sendHeld _ _ _ _) startDrain _ = All.nothing
  advance-preserves-depth (st draining _ _ _ _) startDrain _ = All.nothing
  advance-preserves-depth (st finished _ _ _ _) startDrain _ = All.nothing
  advance-preserves-depth (st holding true _ _ _) dropHeld _ = All.just (λ ())
  advance-preserves-depth (st sendHeld true _ _ _) dropHeld _ = All.just (λ ())
  advance-preserves-depth (st holding false _ _ _) dropHeld _ = All.nothing
  advance-preserves-depth (st sendHeld false _ _ _) dropHeld _ = All.nothing
  advance-preserves-depth (st idle _ _ _ _) dropHeld _ = All.nothing
  advance-preserves-depth (st inNext _ _ _ _) dropHeld _ = All.nothing
  advance-preserves-depth (st draining _ _ _ _) dropHeld _ = All.nothing
  advance-preserves-depth (st finished _ _ _ _) dropHeld _ = All.nothing
  advance-preserves-depth s@(st _ false _ _ _) request _ = sendTarget-preserves-depth s
  advance-preserves-depth (st _ true _ _ _) request _ = All.nothing
  advance-preserves-depth (st draining _ _ zero zero) done _ = All.just (λ ())
  advance-preserves-depth (st draining _ _ zero (suc _)) done _ = All.nothing
  advance-preserves-depth (st draining _ _ (suc _) _) done _ = All.nothing
  advance-preserves-depth (st idle _ _ _ _) done _ = All.nothing
  advance-preserves-depth (st inNext _ _ _ _) done _ = All.nothing
  advance-preserves-depth (st holding _ _ _ _) done _ = All.nothing
  advance-preserves-depth (st sendHeld _ _ _ _) done _ = All.nothing
  advance-preserves-depth (st finished _ _ _ _) done _ = All.nothing

  -- Updating the stop flag leaves all fields of the depth invariant unchanged.
  step-preserves-depth : ∀ {s a t} → HeldBelowDepth s → step Fixed s a ≡ just t → HeldBelowDepth t
  step-preserves-depth {s} {a} inv eq with advance Fixed s a | advance-preserves-depth s a inv
  step-preserves-depth _ () | nothing | _
  step-preserves-depth _ refl | just _ | All.just inv′ = inv′

  -- Propagate the depth invariant through each visible action in a run.
  run-preserves-depth : ∀ {s w t} → HeldBelowDepth s → Run Fixed s w t → HeldBelowDepth t
  run-preserves-depth inv stop = inv
  run-preserves-depth _ (internal () _)
  run-preserves-depth {s} inv (visibleStep {a = a} eq tail) =
    run-preserves-depth (step-preserves-depth {s} {a} inv eq) tail

-- In every reachable Fixed state, both holding and sendHeld imply out + ready < k.
fixed-never-holds-at-depth : ∀ {w t} → Run Fixed s₀ w t → HeldBelowDepth t
fixed-never-holds-at-depth = run-preserves-depth (λ ())

-- The fixed policy can still use both pipeline slots.
fixed-pipelines : Run Fixed s₀ (assign ∷ assign ∷ pipeline-word) pipelines-end
fixed-pipelines =
  visibleStep {m = Fixed} {t = st idle false 1 0 0} refl $
  visibleStep {t = st idle false 2 0 0} refl $
  pipeline-run {Fixed} {0}

-- After stop, the fixed client drains both replies and finishes.
fixed-drains : Run Fixed pipelines-end
  (terminate ∷ startDrain ∷ arrive ∷ collect ∷ arrive ∷ collect ∷ done ∷ []) late-end
fixed-drains =
  visibleStep {m = Fixed} {t = st idle true 0 2 0} refl $
  visibleStep {t = st draining true 0 2 0} refl $
  visibleStep {t = st draining true 0 1 1} refl $
  visibleStep {t = st draining true 0 1 0} refl $
  visibleStep {t = st draining true 0 0 1} refl $
  visibleStep {t = st draining true 0 0 0} refl $
  visibleStep {t = late-end} refl stop

private
  -- Every enabled action has precisely its specified effect on the stop signal.
  target-signal : ∀ {m s a t} →
    step m s a ≡ just t → stopSig t ≡ signalAfter (stopSig s) a
  target-signal {m} {s} {a} eq with advance m s a
  target-signal () | nothing
  target-signal refl | just _ = refl

  -- The fixed request guard excludes a commitment once stop is observed.
  no-stopped-request : ∀ {s a t} →
    step Fixed s a ≡ just t → stopSig s ≡ true → a ≡ request → ⊥
  no-stopped-request {st p .true j o r} () refl refl

  -- A step contributes zero to the late count if a stopped request is impossible.
  count-step : ∀ b a w → (b ≡ true → a ≡ request → ⊥) →
    lateFrom b (a ∷ w) ≡ lateFrom (signalAfter b a) w
  count-step b assign w _ = refl
  count-step b terminate w _ = refl
  count-step false request w _ = refl
  count-step true request w impossible = ⊥-elim (impossible refl refl)
  count-step b arrive w _ = refl
  count-step b collect w _ = refl
  count-step b poll w _ = refl
  count-step b takeJob w _ = refl
  count-step b dropHeld w _ = refl
  count-step b startDrain w _ = refl
  count-step b done w _ = refl

  -- Induct on a fixed execution, counting late requests relative to its initial signal.
  no-late-run : ∀ {s w t} → Run Fixed s w t → lateFrom (stopSig s) w ≡ 0
  no-late-run stop = refl
  no-late-run (internal () _)
  no-late-run {s} (visibleStep {t = t} {a = a} {es = w} eq tail) =
    trans (count-step (stopSig s) a w (no-stopped-request {s} {a} {t} eq)) $
    trans (cong (λ b → lateFrom b w) (sym (target-signal {Fixed} {s} {a} {t} eq))) $
    no-late-run tail

-- No fixed process trace commits a request after the stop signal is set.
fixed-no-late-request : ∀ {w P} → Sys Fixed s₀ FixedTraces.⟹∖√⟨ map (event {m = Fixed}) w ⟩ P →
  lateRequests w ≡ 0
fixed-no-late-request {w} trace with run-elim Fixed {es = w} trace
... | _ , run , _ = no-late-run run
