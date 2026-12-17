{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.DecisionEB where

open import Data.Bool using (Bool; true; false; not)
open import Data.Bool.ListAction using (any)
open import Data.List using (List; []; _∷_; _++_; filterᵇ)
open import Data.Maybe using (Maybe; nothing; just; maybe′)
open import Data.Nat as Nat using (ℕ; _<ᵇ_; _+_)
open import Data.Product using (_×_; _,_; proj₁)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
open import Relation.Nullary using (does)
import Cardano_network.LeiosFetchKernel.Decision.Liveness.MachineParts as MachineParts

-- An assignment only changes the accounting indices and leaves EB fetch state intact.
module Assignment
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
    -- A closure charge touches only the job and byte accounting maps.
    closure-keeps : ∀ q p jobs o → ebState (assignClosure q p jobs o) ≡ ebState o
    closure-keeps q p [] o = refl
    closure-keeps q p (_ ∷ _) o = refl

    -- The job IDs held at the peer exclude those candidates from the new request.
    eligible : Peer → Point → JobPool → Outstanding → JobPool
    eligible q p jobs o = filterᵇ (λ entry → not (any (λ i → does (proj₁ entry Nat.≟ i)) held-ids)) jobs
      where
      -- Read the current per-point job index of the selected peer.
      held-ids : List JobId
      held-ids = maybe′ (PointMap.findWithDefault [] p) [] (PeerMap.lookup q (requestedJobsPerPeer o))

    -- Feed the user's preference and the omitted eligible jobs to the real ordering.
    ordered : (Point → JobPool → JobPool) → Peer → Point → JobPool → Outstanding → JobPool
    ordered pick q p jobs o = orderJobs (pick p candidates ++ candidates) candidates
      where
      -- Use exactly the eligible candidates of this offer.
      candidates : JobPool
      candidates = eligible q p jobs o

    -- The classifier cannot change any EB fetch entry in any offer case.
    classify-keeps : ∀ l os fc pick initial entry rest o →
      ebState (offer-state (classify l os fc pick initial entry rest o)) ≡ ebState o
    classify-keeps l os fc pick initial (p , b , offered) rest o with focused o p
    ... | false = refl
    ... | true with PointMap.lookup p (ebState o) | offered
    ...   | nothing | _ = refl
    ...   | just noBody | closure = refl
    ...   | just (bodyAcquired _) | Offered.body _ = refl
    classify-keeps l os fc pick initial (p , b , offered) rest o
      | true | just noBody | Offered.body n′
      with any (λ q → does (l ≟ᵖ q)) (PointMap.findWithDefault [] p (requestedEbPeers o))
    ... | true = refl
    ... | false with b
    ...   | just b′ with cap l <ᵇ (balance l o + n′)
    ...     | true = refl
    ...     | false = refl
    classify-keeps l os fc pick initial (p , b , offered) rest o
      | true | just noBody | Offered.body n′ | false | nothing with fc p
    ... | nothing = refl
    ... | just b′ with cap l <ᵇ (balance l o + n′)
    ...   | true = refl
    ...   | false = refl
    classify-keeps l os fc pick initial (p , b , offered) rest o
      | true | just noBody | bodyAndClosure n′
      with any (λ q → does (l ≟ᵖ q)) (PointMap.findWithDefault [] p (requestedEbPeers o))
    ... | true = refl
    ... | false with b
    ...   | just b′ with cap l <ᵇ (balance l o + n′)
    ...     | true = refl
    ...     | false = refl
    classify-keeps l os fc pick initial (p , b , offered) rest o
      | true | just noBody | bodyAndClosure n′ | false | nothing with fc p
    ... | nothing = refl
    ... | just b′ with cap l <ᵇ (balance l o + n′)
    ...   | true = refl
    ...   | false = refl
    classify-keeps l os fc pick initial (p , b , offered) rest o
      | true | just (bodyAcquired jobs) | closure with pickFitting (cap l) (balance l o) (ordered pick l p jobs o)
    ... | selected , saturated with pick-stop-cases saturated
    ...   | inj₁ refl = closure-keeps l p selected o
    ...   | inj₂ refl = closure-keeps l p selected o
    classify-keeps l os fc pick initial (p , b , offered) rest o
      | true | just (bodyAcquired jobs) | bodyAndClosure n′
      with pickFitting (cap l) (balance l o) (ordered pick l p jobs o)
    ... | selected , saturated with pick-stop-cases saturated
    ...   | inj₁ refl = closure-keeps l p selected o
    ...   | inj₂ refl = closure-keeps l p selected o

    -- Walking the remaining offers composes classifier preservation.
    walk-keeps : ∀ l os fc pick initial rest o →
      ebState (proj₁ (walk l os fc pick initial rest o)) ≡ ebState o

    -- The returned state is either the stopped classifier's state or its continuation's.
    continue-keeps : ∀ l os fc pick initial entry rest o after request drop saturated →
      ebState (proj₁ (walk-classified l os fc pick initial entry rest o
        (offer-step after request drop saturated))) ≡ ebState after
    continue-keeps l os fc pick initial entry rest o after request drop true = refl
    continue-keeps l os fc pick initial entry rest o after request drop false
      with walk l os fc pick initial rest after | walk-keeps l os fc pick initial rest after
    ... | final , rs , drops | keeps = keeps

    walk-keeps l os fc pick initial [] o = refl
    walk-keeps l os fc pick initial (entry ∷ rest) o =
      trans (continue-keeps l os fc pick initial entry rest o
        (offer-state c) (offer-request c) (offer-drop c) (offer-stopped c))
        (classify-keeps l os fc pick initial entry rest o)
      where
      -- The checked classifier record has constructor η.
      c : OfferStep
      c = classify l os fc pick initial entry rest o

  -- Assigning across one peer's offers preserves the EB fetch table.
  assign-peer-keeps : ∀ l os fc pick o →
    ebState (proj₁ (assignPeer l os fc pick o)) ≡ ebState o
  assign-peer-keeps l os fc pick o = walk-keeps l os fc pick o os o

  -- The locked decision composes the same preservation over its entire registry.
  assign-all-keeps : ∀ fc pick order peers s →
    ebState (out (assignAll fc pick order peers s)) ≡ ebState (out s)
  assign-all-keeps fc pick order [] s = refl
  assign-all-keeps fc pick order (l ∷ ls) s
    with assignPeer l (orderOffers (order l) (lookup′ l (offers s))) fc pick (out s)
       | assign-peer-keeps l (orderOffers (order l) (lookup′ l (offers s))) fc pick (out s)
  ... | after , rs , drops | keeps =
    trans (assign-all-keeps fc pick order ls _) keeps
