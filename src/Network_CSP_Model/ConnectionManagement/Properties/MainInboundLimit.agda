{-# OPTIONS --guardedness #-}

-- Inbound counter at atomic CM map boundaries, patched main 2faf2f765.
module ConnectionManagement.Properties.MainInboundLimit where

import Data.Empty
open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat using (ℕ; suc; _≤?_; _+_; _∸_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using
  (≤-refl; ≤-trans; +-monoʳ-≤; +-monoˡ-≤; +-suc; +-assoc; +-comm;
   +-identityʳ; m≤n+o⇒m∸n≤o; m≤n⇒m∸n≡0; +-cancelˡ-≤; m≤n+m∸n; m≤n⇒m≤o+n)
open import Data.Product using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_)
open import Relation.Nullary using (yes; no)
open import ConnectionManagement.Domain
open import ConnectionManagement.State as S using (ConnectionState; inboundCount)
open import ConnectionManagement.Store using (Store; lookup)

-- One row per map binding. Unknown-local bindings count but cannot be victims.
Row = Maybe ConnectionKey × ConnectionState
Rows = List Row

count : Rows → ℕ
count [] = 0
count ((_ , st) ∷ xs) = inboundCount st + count xs

-- A policy selects distinct positions in the prospective map. Only a known
-- key contributing one inbound connection may be terminated. Payloads and
-- nonselected rows survive exactly, including the prospective self row.
data Selection : Rows → ℕ → Rows → Set where
  end : Selection [] 0 []
  keep : ∀ {xs n ys} row → Selection xs n ys → Selection (row ∷ xs) n (row ∷ ys)
  prune : ∀ {xs n ys k st} → inboundCount st ≡ 1 → Selection xs n ys →
    Selection ((just k , st) ∷ xs) (suc n) ((just k , S.terminated nothing) ∷ ys)

-- The counter decreases by exactly the cardinality of the effective selection.
balance : ∀ {xs n ys} → Selection xs n ys → count xs ≡ n + count ys
balance end = refl
balance (keep {n = n} {ys = ys} (_ , st) sel) rewrite balance sel
  | sym (+-assoc (inboundCount st) n (count ys)) | +-comm (inboundCount st) n
  | +-assoc n (inboundCount st) (count ys) = refl
balance (prune unit sel) rewrite unit | balance sel = refl

-- The need is computed before pruning. The policy may choose any sufficient
-- subset; random ordering plays no role in the arithmetic.
enough : ∀ {xs n ys} limit → Selection xs n ys → count xs ∸ limit ≤ n → count ys ≤ limit
enough {xs} {n} {ys} limit sel sufficient = +-cancelˡ-≤ n _ _ bound
  where
  bound : n + count ys ≤ n + limit
  bound rewrite sym (balance sel) | +-comm n limit =
    ≤-trans (m≤n+m∸n (count xs) limit) (+-monoʳ-≤ limit sufficient)

-- Exactly one binding is inserted or replaced. Surrounding map order is
-- irrelevant, and a replacement can also overwrite an already counted row.
data Edit (k : ConnectionKey) (old : Maybe ConnectionState) (new : ConnectionState) :
          Rows → Rows → Set where
  insert : ∀ {xs} → old ≡ nothing → Edit k old new xs ((just k , new) ∷ xs)
  replace : ∀ {xs st} → old ≡ just st →
    Edit k old new ((just k , st) ∷ xs) ((just k , new) ∷ xs)
  later : ∀ {xs ys} row → Edit k old new xs ys → Edit k old new (row ∷ xs) (row ∷ ys)

edit-bound : ∀ {k old new xs ys} → inboundCount new ≡ 1 →
  Edit k old new xs ys → count ys ≤ suc (count xs)
edit-bound unit (insert _) rewrite unit = ≤-refl
edit-bound unit (replace {st = st} _) rewrite unit = s≤s (m≤n⇒m≤o+n (inboundCount st) ≤-refl)
edit-bound unit (later {xs = xs} (_ , st) ed) rewrite sym (+-suc (inboundCount st) (count xs)) =
  +-monoʳ-≤ (inboundCount st) (edit-bound unit ed)

-- These are the three count-increasing promotion/release branches.
data Prospective (k : ConnectionKey) : ConnectionState → ConnectionState → Set where
  promoteDup : ∀ {w h t} → Prospective k (S.outboundDup k w h t) (S.duplexActive k w h)
  promoteIdle : ∀ {w h} → Prospective k (S.outboundIdle k w h duplex) (S.inboundActive k w h duplex)
  releaseTicking : ∀ {w h} → Prospective k (S.outboundDup k w h ticking) (S.inboundIdle k w h duplex)

unit : ∀ {k old new} → Prospective k old new → inboundCount new ≡ 1
unit promoteDup = refl
unit promoteIdle = refl
unit releaseTicking = refl

-- A prospective map is local to the transaction. Only its selected output is
-- visible. Ordinary nonincreasing branches may be composed by their count law.
data Step (limit : ℕ) : Rows → Rows → Set where
  unchanged-or-decrease : ∀ {xs ys} → count ys ≤ count xs → Step limit xs ys
  admit : ∀ {k w old xs ys} → suc (count xs) ≤ limit →
    Edit k old (S.unnegotiated inbound k w) xs ys → Step limit xs ys
  commit : ∀ {k old new xs proposed ys n} → Prospective k old new →
    Edit k (just old) new xs proposed → Selection proposed n ys →
    (suc (count xs) ≤ limit → n ≡ 0) → suc (count xs) ∸ limit ≤ n → Step limit xs ys

step-bound : ∀ {limit xs ys} → Step limit xs ys → count xs ≤ limit → count ys ≤ limit
step-bound (unchanged-or-decrease le) initial = ≤-trans le initial
step-bound (admit guard edit) initial = ≤-trans (edit-bound refl edit) guard
step-bound {limit} (commit branch edit sel headroom sufficient) initial =
  enough limit sel (≤-trans (Data.Nat.Properties.∸-monoˡ-≤ limit (edit-bound (unit branch) edit)) sufficient)
-- Preservation at every finite prefix from any within-limit starting map.
runs-bound : ∀ {limit xs ys} → Star (Step limit) xs ys → count xs ≤ limit → count ys ≤ limit
runs-bound ε initial = initial
runs-bound (edge ◅ rest) initial = runs-bound rest (step-bound edge initial)

-- An executable admissible policy exists even with no other eligible peer.
-- It retains all rows when there is room and selects exactly self otherwise.
keep-all : ∀ xs → Selection xs 0 xs
keep-all [] = end
keep-all (row ∷ xs) = keep row (keep-all xs)

self-only : ∀ {k old new xs proposed} → inboundCount new ≡ 1 →
  Edit k (just old) new xs proposed → Σ Rows (Selection proposed 1)
self-only counted (replace refl) = _ , prune counted (keep-all _)
self-only counted (later row ed) with self-only counted ed
... | ys , selected = _ , keep row selected

self-policy : ∀ {limit k old new xs proposed} → count xs ≤ limit →
  Prospective k old new → Edit k (just old) new xs proposed → Σ Rows (Step limit xs)
self-policy {limit} {xs = xs} bounded branch ed with suc (count xs) ≤? limit
... | yes fits =
  _ , commit branch ed (keep-all _) (λ _ → refl)
    (subst (_≤ 0) (sym (m≤n⇒m∸n≡0 fits)) z≤n)
... | no full with self-only (unit branch) ed
...   | ys , sel = ys , commit branch ed sel (λ fits → Data.Empty.⊥-elim (full fits))
  (m≤n+o⇒m∸n≤o _ limit (subst (suc (count xs) ≤_)
    (sym (trans (+-suc limit 0) (cong suc (+-identityʳ limit)))) (s≤s bounded)))

-- Connect a row observation back to the nested CM map and mutable entry heap.
-- Every referenced TVar must be readable. The count includes unknown locals.
rowKey : PeerAddr → LocalKey → Maybe ConnectionKey
rowKey r unknownLocal = nothing
rowKey r (knownLocal l) = just (connection l r)

data Inner (h : S.EntryHeap) (r : PeerAddr) : Store LocalKey EntryId → Rows → Set where
  empty : Inner h r [] []
  binding : ∀ {e l st rest xs} → lookup e h ≡ just st → Inner h r rest xs →
    Inner h r ((l , e) ∷ rest) ((rowKey r l , st) ∷ xs)

data View (h : S.EntryHeap) : S.ConnMap → Rows → Set where
  empty : View h [] []
  bucket : ∀ {r inner rest xs ys} → Inner h r inner xs → View h rest ys →
    View h ((r , inner) ∷ rest) (xs ++ ys)

inner-count : ∀ {h r m xs} → Inner h r m xs → S.countInner h m ≡ just (count xs)
inner-count empty = refl
inner-count (binding found rest) rewrite found | inner-count rest = refl

count-append : ∀ xs ys → count (xs ++ ys) ≡ count xs + count ys
count-append [] ys = refl
count-append ((_ , st) ∷ xs) ys rewrite count-append xs ys =
  sym (+-assoc (inboundCount st) (count xs) (count ys))

view-count : ∀ {h m xs} → View h m xs → S.countIncoming h m ≡ just (count xs)
view-count empty = refl
view-count (bucket {xs = xs} {ys} inner rest)
  rewrite inner-count inner | view-count rest | count-append xs ys = refl

-- Transport the finite-run invariant to successful concrete CM count reads.
map-count-bound : ∀ {h m xs h′ m′ ys initial final limit} →
  View h m xs → S.countIncoming h m ≡ just initial → initial ≤ limit →
  Star (Step limit) xs ys → View h′ m′ ys → S.countIncoming h′ m′ ≡ just final →
  final ≤ limit
map-count-bound before pre bounded path after post =
  subst (_≤ _) (just-injective (trans (sym (view-count after)) post))
    (runs-bound path (subst (_≤ _) (just-injective (trans (sym pre) (view-count before))) bounded))
