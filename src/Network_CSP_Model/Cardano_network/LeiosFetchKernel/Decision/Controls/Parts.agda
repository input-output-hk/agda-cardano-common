{-# OPTIONS --guardedness #-}

-- Safe access to the machine's private helpers used by the necessity controls.
-- It repeats the reflection helper of Liveness/MachineParts, because that module opens
-- Liveness/Conditions, whose import closure reaches the two LEM-derivable axioms of
-- Semantics/LTL/Traces_Based.agda and so cannot pass --safe.
module Cardano_network.LeiosFetchKernel.Decision.Controls.Parts where

open import Data.Bool using (Bool; true; false; _∧_)
open import Data.Bool.ListAction using (any)
open import Data.Char using (Char) renaming (_≟_ to _≟ᶜ_)
open import Data.List using (List; []; _∷_; _++_; filterᵇ; concatMap)
open import Data.Nat using (ℕ; suc)
open import Data.String using (String; toList; fromList) renaming (_≟_ to _≟ˢ_)
open import Data.Unit using (⊤)
open import Function using (_∘_)
open import Relation.Binary using (DecidableEquality)
open import Relation.Nullary using (yes; no; does)
import Agda.Builtin.Reflection as R

private
  open R using (TC; Term; Name; Arg; arg; Clause)
    renaming (bindTC to _>>=_; returnTC to pure)

  -- Recover the last component of a reflected name.
  basename : String → String
  basename = fromList ∘ go ∘ toList
    where
    -- Start over at each module separator.
    go : List Char → List Char
    go = scan []
      where
      -- Keep the characters since the last separator in reverse order.
      scan : List Char → List Char → List Char
      scan acc [] = Data.List.reverse acc
      scan acc ('.' ∷ cs) = scan [] cs
      scan acc (c ∷ cs) = scan (c ∷ acc) cs

  -- Restrict reflection to the three modules under Decision.
  decisionName : Name → Bool
  decisionName q = prefix (toList "Cardano_network.LeiosFetchKernel.Decision.") (toList (R.primShowQName q))
    where
    -- Compare a literal module prefix to the qualified name.
    prefix : List Char → List Char → Bool
    prefix [] _ = true
    prefix (_ ∷ _) [] = false
    prefix (x ∷ xs) (y ∷ ys) = does (x ≟ᶜ y) ∧ prefix xs ys

  -- Collect references from a checked body.
  names : Term → List Name
  -- Collect references from an argument spine.
  argNames : List (Arg Term) → List Name
  names (R.def q as) = q ∷ argNames as
  names (R.con q as) = q ∷ argNames as
  names (R.var _ as) = argNames as
  names (R.lam _ (R.abs _ t)) = names t
  names (R.pi (arg _ t) (R.abs _ u)) = names t ++ names u
  names _ = []
  argNames [] = []
  argNames (arg _ t ∷ as) = names t ++ argNames as

  -- Collect references from a clause, ignoring its local patterns.
  clauseNames : Clause → List Name
  clauseNames (R.clause _ _ t) = names t
  clauseNames _ = []

  -- Follow checked dispatcher clauses, including Agda's auxiliary with-functions.
  references : Name → TC (List Name)
  references q = R.getDefinition q >>= λ where
    (R.function clauses) → pure (filterᵇ decisionName (concatMap clauseNames clauses))
    _ → pure []

  -- Search breadth-first so a helper is found before its recursive descendants.
  findHelper : ℕ → String → List Name → List Name → TC Name
  findHelper 0 wanted _ _ = R.typeError (R.strErr "Missing decision helper " ∷ R.strErr wanted ∷ [])
  findHelper (suc n) wanted [] _ = findHelper 0 wanted [] []
  findHelper (suc n) wanted (q ∷ qs) seen with wanted ≟ˢ basename (R.primShowQName q)
  ... | yes _ = pure q
  ... | no _ with any (R.primQNameEquality q) seen
  ...   | true = findHelper n wanted qs seen
  ...   | false = references q >>= λ next → findHelper n wanted (qs ++ next) (q ∷ seen)

  -- Use the actual private helper with the parameters of the public module carrier.
  applyHelper : String → Name → Term → Term → TC ⊤
  applyHelper wanted root (R.def _ params) goal =
    references root >>= λ first →
    findHelper 1000 wanted first [] >>= λ q →
    R.getDefinition q >>= λ where
      (R.data-cons _ _) → R.unify goal (R.con q [])
      _ → R.unify goal (R.def q params)
  applyHelper wanted root _ _ =
    R.typeError (R.strErr "Expected a decision module carrier for " ∷ R.strErr wanted ∷ [])

  macro
    -- Expose a checked private definition locally without copying its implementation.
    helper : String → Name → Term → Term → TC ⊤
    helper wanted root carrier goal = R.reduce carrier >>= λ actual → applyHelper wanted root actual goal

-- The private dispatcher helpers that the idleness proofs of Controls must name.
module Parts
  (Peer Point : Set)
  (_≟ᵖ_ : DecidableEquality Peer)
  (_≟ᴾ_ : DecidableEquality Point)
  (slotOf : Point → ℕ)
  (cap : Peer → ℕ)
  (depth : ℕ)
  (wellFormed : Point → Bool)
  (bodySize : Point → ℕ)
  where

  open import Cardano_network.LeiosFetchKernel.Decision.Machine
    Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize public

  -- Name the registry test used by the dispatcher.
  registered : Peer → St → Bool
  registered = helper "registered" step St

  -- Name the bracket's holder count.
  holderCount : Peer → St → ℕ
  holderCount = helper "holderCount" step St

  -- Name the client running flag.
  running : Peer → St → Bool
  running = helper "running" step St

  -- Name the failed-callback flag.
  mustFail : Peer → St → Bool
  mustFail = helper "mustFail" step St

  -- Name the receiver's busy test.
  busy : Peer → St → Bool
  busy = helper "busy" step St

  -- Name the count of sent requests whose receiver has yet to return.
  pipeUsage : Peer → St → ℕ
  pipeUsage = helper "pipeUsage" step St

  -- Name the list emptiness test.
  nonEmpty : ∀ {A : Set} → List A → Bool
  nonEmpty = helper "nonEmpty" step St

  -- Name the bracket exit.
  exitBracket : Peer → St → St
  exitBracket = helper "exitBracket" step St
