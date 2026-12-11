{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.DecisionCharge where

open import Data.Bool using (Bool; false; true; T)
open import Data.Bool.ListAction using (any)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing; maybe′)
open import Data.Nat using (ℕ; _+_; _≤_; _<ᵇ_)
open import Data.Nat.Properties using (<ᵇ⇒<; ≤⇒≯)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
import Data.Unit
open import Relation.Binary using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Relation.Nullary using (does; yes; no)
import Cardano_network.LeiosFetchKernel.Decision.Liveness.MachineParts as MachineParts

-- Describe the body charge of the one-offer walk used in S1.
module Snapshot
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

  -- A one-item offer cannot be omitted or reordered by the resolved choice order.
  resolve-singleton : ∀ (entry : Offer) choices →
    orderOffers choices (entry ∷ []) ≡ entry ∷ []
  resolve-singleton entry [] = refl
  resolve-singleton entry@(p , _) ((choice , _) ∷ rest) with choice ≟ᴾ p
  ... | no _ = resolve-singleton entry rest
  ... | yes refl with p ≟ᴾ p
  ...   | no other = ⊥-elim (other refl)
  ...   | yes _ = cong (entry ∷_) (empty-walk rest)
    where
    -- Walking with no remaining candidates cannot add an offer.
    empty-walk : ∀ xs → orderOffers xs [] ≡ []
    empty-walk [] = refl
    empty-walk ((_ , _) ∷ xs) = empty-walk xs

  private
    -- A fit excludes the worker's over-budget comparison.
    fit-guard : ∀ n m → n ≤ m → (m <ᵇ n) ≡ false
    fit-guard n m fits with m <ᵇ n in cmp
    ... | false = refl
    ... | true = ⊥-elim (≤⇒≯ fits (<ᵇ⇒< m n (true-evidence cmp)))
      where
      -- Turn the exact Boolean comparison into its truth predicate.
      true-evidence : ∀ {b} → b ≡ true → T b
      true-evidence refl = Data.Unit.tt

  -- A focused missing body with a usable bound and no duplicate gets exactly one request.
  singleton-charges-body : ∀ q p advertised fc pick o offered size bound →
    OffersBody size offered →
    focused o p ≡ true →
    PointMap.lookup p (ebState o) ≡ just noBody →
    any (λ l → does (q ≟ᵖ l)) (PointMap.findWithDefault [] p (requestedEbPeers o)) ≡ false →
    maybe′ just (fc p) advertised ≡ just bound →
    balance q o + size ≤ cap q →
    proj₁ (proj₂ (assignPeer q ((p , advertised , offered) ∷ []) fc pick o)) ≡
      Req₀.body p size bound ∷ []
  singleton-charges-body q p (just _) fc pick o _ size bound (inj₁ refl) focused′ missing no-duplicate
    refl fits rewrite focused′ | missing | no-duplicate | fit-guard (balance q o + size) (cap q) fits = refl
  singleton-charges-body q p (just _) fc pick o _ size bound (inj₂ refl) focused′ missing no-duplicate
    refl fits rewrite focused′ | missing | no-duplicate | fit-guard (balance q o + size) (cap q) fits = refl
  singleton-charges-body q p nothing fc pick o _ size bound (inj₁ refl) focused′ missing no-duplicate
    usable fits rewrite focused′ | missing | no-duplicate | usable | fit-guard (balance q o + size) (cap q) fits = refl
  singleton-charges-body q p nothing fc pick o _ size bound (inj₂ refl) focused′ missing no-duplicate
    usable fits rewrite focused′ | missing | no-duplicate | usable | fit-guard (balance q o + size) (cap q) fits = refl
