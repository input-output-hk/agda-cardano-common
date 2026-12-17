open import Relation.Binary using (DecidableEquality)

module Cardano_network.LeiosFetchKernel.Decision.Maps
  {K : Set} (_≟_ : DecidableEquality K) where

open import Data.Bool using (Bool; false; true)
open import Data.Maybe using (Maybe; nothing; just; maybe′)
open import Relation.Nullary.Negation using (contradiction)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Relation.Nullary using (yes; no)

-- A functional map gives an optional value for each key.
-- Haskell: LeiosOutstanding LF/Decision.hs:274-283
Map : Set → Set → Set
Map Key V = Key → Maybe V

-- The empty map has no value at any key.
-- Haskell: Data.Map.empty LF/Decision.hs:301-307
empty : ∀ {V} → Map K V
empty _ = nothing

-- Read the optional value at a key.
-- Haskell: Data.Map.lookup LF/Decision.hs:927,1081
lookup : ∀ {V} → K → Map K V → Maybe V
lookup key m = m key

-- Change just one key, supplying its previous optional value to the update.
-- Haskell: Data.Map.alter LF/Decision.hs:571
alter : ∀ {V} → (Maybe V → Maybe V) → K → Map K V → Map K V
alter f key m query with key ≟ query
... | yes _ = f (lookup key m)
... | no _ = lookup query m

-- Store a value at one key.
-- Haskell: Data.Map.insert LF/Decision.hs:1098
insert : ∀ {V} → K → V → Map K V → Map K V
insert key value = alter (λ _ → just value) key

-- Combine a new and old value in that order when the key is already present.
-- Haskell: Data.Map.insertWith LF/Decision.hs:1022-1026
insertWith : ∀ {V} → (V → V → V) → K → V → Map K V → Map K V
insertWith combine key value = alter (maybe′ (λ old → just (combine value old)) (just value)) key

-- Remove the value at one key.
-- Haskell: Data.Map.delete LF/Decision.hs:608,614-615
delete : ∀ {V} → K → Map K V → Map K V
delete key = alter (λ _ → nothing) key

-- Test whether the key has a stored value, including a stored zero.
-- Haskell: Data.Map.member LF/Decision.hs:650,672
member : ∀ {V} → K → Map K V → Bool
member key m with lookup key m
... | nothing = false
... | just _ = true

-- Read the stored value or use the supplied default.
-- Haskell: Data.Map.findWithDefault LF/Decision.hs:845
findWithDefault : ∀ {V} → V → K → Map K V → V
findWithDefault default key m with lookup key m
... | nothing = default
... | just value = value

-- Looking up the altered key applies the update to its previous lookup.
-- Haskell: Data.Map.alter LF/Decision.hs:571
lookup-alter-same : ∀ {V} (f : Maybe V → Maybe V) key (m : Map K V) →
                    lookup key (alter f key m) ≡ f (lookup key m)
lookup-alter-same f key m with key ≟ key
... | yes _ = refl
... | no key≢key = contradiction refl key≢key

-- Altering one key preserves the lookup at a distinct key.
-- Haskell: Data.Map.alter LF/Decision.hs:571
lookup-alter-other : ∀ {V} (f : Maybe V → Maybe V) key query (m : Map K V) →
                     key ≢ query → lookup query (alter f key m) ≡ lookup query m
lookup-alter-other f key query m key≢query with key ≟ query
... | yes key≡query = contradiction key≡query key≢query
... | no _ = refl

-- Looking up the inserted key returns the new value.
-- Haskell: Data.Map.insert LF/Decision.hs:1098
lookup-insert-same : ∀ {V} key (value : V) (m : Map K V) →
                     lookup key (insert key value m) ≡ just value
lookup-insert-same key value m = lookup-alter-same (λ _ → just value) key m

-- Inserting at one key preserves the lookup at a distinct key.
-- Haskell: Data.Map.insert LF/Decision.hs:1098
lookup-insert-other : ∀ {V} key query (value : V) (m : Map K V) →
                      key ≢ query → lookup query (insert key value m) ≡ lookup query m
lookup-insert-other key query value m = lookup-alter-other (λ _ → just value) key query m

-- Looking up the combined insertion returns the new value or its combination.
-- Haskell: Data.Map.insertWith LF/Decision.hs:1022-1026
lookup-insertWith-same : ∀ {V} (combine : V → V → V) key value (m : Map K V) →
                         lookup key (insertWith combine key value m) ≡
                         maybe′ (λ old → just (combine value old)) (just value) (lookup key m)
lookup-insertWith-same combine key value m =
  lookup-alter-same (maybe′ (λ old → just (combine value old)) (just value)) key m

-- Combining values at one key preserves the lookup at a distinct key.
-- Haskell: Data.Map.insertWith LF/Decision.hs:1022-1026
lookup-insertWith-other : ∀ {V} (combine : V → V → V) key query value (m : Map K V) →
                          key ≢ query →
                          lookup query (insertWith combine key value m) ≡ lookup query m
lookup-insertWith-other combine key query value m =
  lookup-alter-other (maybe′ (λ old → just (combine value old)) (just value)) key query m

-- The deleted key has no value.
-- Haskell: Data.Map.delete LF/Decision.hs:608,614-615
lookup-delete-same : ∀ {V} key (m : Map K V) → lookup key (delete key m) ≡ nothing
lookup-delete-same key m = lookup-alter-same (λ _ → nothing) key m

-- Deleting one key preserves the lookup at a distinct key.
-- Haskell: Data.Map.delete LF/Decision.hs:608,614-615
lookup-delete-other : ∀ {V} key query (m : Map K V) →
                      key ≢ query → lookup query (delete key m) ≡ lookup query m
lookup-delete-other key query m = lookup-alter-other (λ _ → nothing) key query m
