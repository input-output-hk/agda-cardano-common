{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Conservation where

open import Data.Bool using (Bool; true; false; not; _∧_; _∨_; if_then_else_; T; T?)
open import Data.Bool.ListAction using (any)
open import Data.Char using (Char) renaming (_≟_ to _≟ᶜ_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; map; filter; filterᵇ; foldl; length; concat; concatMap; deduplicate; zip)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
import Data.List.Properties as Listₚ
import Data.Nat.ListAction.Properties
import Data.List.Membership.Propositional.Properties as Mem
import Data.List.Relation.Binary.Sublist.Propositional as Sub
import Data.List.Relation.Binary.Sublist.Propositional.Properties as Subₚ
open import Data.List.Relation.Unary.Any using (here; there)
import Data.List.Relation.Unary.Any as Any
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-sym; ↭-reflexive) renaming (refl to ↭refl; prep to ↭prep; swap to ↭swap; trans to ↭trans)
import Data.List.Relation.Binary.Permutation.Propositional.Properties as Perm
open import Data.List.Relation.Unary.Unique.Propositional using (Unique; []; _∷_)
import Data.List.Relation.Unary.Unique.Propositional.Properties as Unique
open import Data.Maybe using (Maybe; just; nothing; maybe′)
import Data.Maybe as Maybe
import Data.Maybe.Properties as Maybeₚ
open import Data.Nat as Nat using (ℕ; suc; _+_; _∸_; _<ᵇ_; _≤ᵇ_; _≡ᵇ_; _⊔_; _<_; _≤_; _^_)
import Data.Nat.Properties as ℕₚ
open import Data.Nat.DivMod using (_%_; m<n⇒m%n≡m)
open import Data.Nat.ListAction using (sum)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ-syntax)
open import Data.String using (String; toList; fromList) renaming (_≟_ to _≟ˢ_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Function using (_∘_)
open import Relation.Binary using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂; subst; sym; trans)
open import Relation.Nullary using (Dec; yes; no; does; ¬?)
open import Data.List.Sort ℕₚ.≤-decTotalOrder using (SortingAlgorithm)
open import Data.List.Sort.MergeSort ℕₚ.≤-decTotalOrder using (mergeSort)
open SortingAlgorithm mergeSort using (sort; sort-↭)
import Agda.Builtin.Reflection as R

import Cardano_network.LeiosFetchKernel.Decision.Machine as Machine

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

  -- Collect references from a checked body and its argument spine.
  names : Term → List Name

  -- Collect references from each reflected argument in order.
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

  -- Use the checked datatype of a constructor appearing in an accounting worker.
  applyDatatype : Name → String → Term → Term → TC ⊤
  applyDatatype root ctor (R.def _ params) goal =
    references root >>= λ first →
    findHelper 1000 ctor first [] >>= λ q →
    R.getDefinition q >>= λ where
      (R.data-cons d _) → R.unify goal (R.def d params)
      _ → R.typeError (R.strErr "Expected a constructor " ∷ R.nameErr q ∷ [])
  applyDatatype root ctor _ goal =
    R.typeError (R.strErr "Expected a carrier for " ∷ R.nameErr root ∷ [])

  -- Find a projection by its checked field name.
  findProjection : String → List (R.Arg Name) → TC Name
  findProjection fieldName [] = R.typeError (R.strErr "Missing projection " ∷ R.strErr fieldName ∷ [])
  findProjection fieldName (R.arg _ q ∷ qs) with fieldName ≟ˢ basename (R.primShowQName q)
  ... | yes _ = pure q
  ... | no _ = findProjection fieldName qs

  -- Project the checked record, using its module arguments at the call site.
  applyProjection : String → Term → Term → Term → TC ⊤
  applyProjection fieldName (R.def d _) x goal = R.getDefinition d >>= λ where
    (R.record-type _ fields) → findProjection fieldName fields >>= λ f →
      R.unify goal (R.def f (R.arg (R.arg-info R.visible (R.modality R.relevant R.quantity-ω)) x ∷ []))
    _ → R.typeError (R.strErr "Expected a decision record " ∷ R.nameErr d ∷ [])
  applyProjection fieldName _ _ goal = R.typeError (R.strErr "Expected a record for " ∷ R.strErr fieldName ∷ [])

  -- Locate the classified offer passed as a with-argument by the offer walk.
  selectArgument : Term → Term → List (Arg Term) → TC ⊤
  selectArgument goal ty [] = R.typeError (R.strErr "Missing classified offer in the walk" ∷ [])
  selectArgument goal ty (arg _ x ∷ xs) =
    R.catchTC (R.noConstraints (R.checkType x ty) >>= R.unify goal)
      (selectArgument goal ty xs)

  -- Substitute a checked classifier argument in the exact compiled walk clause.
  replaceArgument : Term → Term → List (Arg Term) → TC (List (Arg Term))
  replaceArgument replacement ty [] = R.typeError (R.strErr "Missing classified offer in the walk" ∷ [])
  replaceArgument replacement ty (arg info x ∷ xs) =
    R.catchTC (R.noConstraints (R.checkType x ty) >>= λ _ → pure (arg info replacement ∷ xs))
      (replaceArgument replacement ty xs >>= λ rest → pure (arg info x ∷ rest))

  -- Make a visible argument for the classifier's two nullary cases.
  visibleArg : ∀ {A : Set} → A → Arg A
  visibleArg = R.arg (R.arg-info R.visible (R.modality R.relevant R.quantity-ω))

  -- Generate the two reflexive branches of the private stopping flag's eliminator.
  twoCases : Name → Name → Term → TC ⊤
  twoCases a b goal = R.unify goal (R.pat-lam
    ( branch a (quote inj₁) ∷ branch b (quote inj₂) ∷ [] ) [])
    where
    -- Match a nullary constructor and return its equality in the relevant summand.
    branch : Name → Name → Clause
    branch ctor injection = R.clause [] (visibleArg (R.con ctor []) ∷ [])
      (R.con injection (visibleArg (R.con (quote refl) []) ∷ []))

  macro
    -- Expose a checked private definition locally without copying its implementation.
    helper : String → Name → Term → Term → TC ⊤
    helper wanted root carrier goal = R.reduce carrier >>= λ actual → applyHelper wanted root actual goal

    -- Name the checked data behind one of the private constructors.
    datatype : Name → String → Term → Term → TC ⊤
    datatype root ctor carrier goal =
      R.reduce carrier >>= λ actual → applyDatatype root ctor actual goal

    -- Read a field of the private offer-step record.
    projection : String → Term → Term → TC ⊤
    projection fieldName x goal =
      R.inferType x >>= λ inferred → R.reduce inferred >>= λ ty → applyProjection fieldName ty x goal

    -- Read the classifier argument directly from the actual offer-walk clause.
    classified : Term → Term → TC ⊤
    classified call goal = R.inferType goal >>= λ ty →
      R.reduce call >>= λ where
        (R.def _ args) → selectArgument goal ty args
        _ → R.typeError (R.strErr "Expected the offer walk's with-call" ∷ [])

    -- Split a private two-constructor type without exposing it from the machine.
    split-choice : Name → String → String → Term → TC ⊤
    split-choice root a b goal =
      references root >>= λ first →
      findHelper 1000 a first [] >>= λ qa →
      findHelper 1000 b first [] >>= λ qb → twoCases qa qb goal

    -- Expose the walk's actual with-clause so its record argument can be split.
    apply-classified : Term → Term → Term → TC ⊤
    apply-classified call replacement goal = R.inferType replacement >>= λ ty →
      R.reduce call >>= λ where
        (R.def q args) → replaceArgument replacement ty args >>= λ updated →
          R.unify goal (R.def q updated)
        _ → R.typeError (R.strErr "Expected the offer walk's with-call" ∷ [])

-- Prove the guarantees for every instantiation of the decision machine.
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

  open Machine Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize public

  private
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

    -- Name the count of in-flight requests.
    pipeUsage : Peer → St → ℕ
    pipeUsage = helper "pipeUsage" step St

    -- Name the list-empty test, instantiated by each caller.
    nonEmpty : ∀ {A : Set} → List A → Bool
    nonEmpty = helper "nonEmpty" step St

    -- Name the FIFO's tail insertion.
    enqueue : ∀ {A : Set} → Peer → A → PeerMap.Map Peer (List A) → PeerMap.Map Peer (List A)
    enqueue = helper "enqueue" step St

    -- Name the locked cancellation update.
    unregister : Peer → St → St
    unregister = helper "unregister" step St

    -- Name the bracket exit update.
    exitBracket : Peer → St → St
    exitBracket = helper "exitBracket" step St

    -- Name the common reply retirement update.
    retire : Peer → Req → List Req → Outstanding → St → St
    retire = helper "retire" step St

    -- Name the body acceptance or rejection update.
    bodyDisposition : Peer → Req → Bool → St → St
    bodyDisposition = helper "bodyDisposition" step St

    -- Name the post-body size check.
    finishBody : Peer → Req → St → St
    finishBody = helper "finishBody" step St

    -- Name the check on a transaction reply's refunded snapshot.
    hasPendingJob : Point → JobPool → Outstanding → Bool
    hasPendingJob = helper "hasPendingJob" step St

    -- Name the test for a completed body request.
    isBodyAt : Point → Req → Bool
    isBodyAt = helper "isBodyAt" step St

    -- Name the test for a first body settlement.
    needsBody : Point → St → Bool
    needsBody = helper "needsBody" step St

    -- Name the validity check for a written job pool.
    validPool : JobPool → Bool
    validPool = helper "validPool" step St

    -- Name the common balance-map refund and its zero-deleting subtraction.
    refundBytes : Peer → ℕ → Outstanding → PeerMap.Map Peer ℕ
    refundBytes = helper "refundBytes" refundTxRequest Outstanding

    -- Name the actual representation of a decremented balance.
    subtractBalance : ℕ → ℕ → Maybe ℕ
    subtractBalance = helper "subtractBalance" refundBytes Outstanding

    -- Name the decision fold used by the checked dispatcher.
    assignAll : (Point → Maybe ℕ) → (Point → JobPool → JobPool) →
      (Peer → List Offer) → List Peer → St → St
    assignAll = helper "assignAll" step St

    -- Name the minting function used by the decision fold.
    mint : Peer → ℕ → List Req₀ → List Req
    mint = helper "mint" assignAll St

    -- Name the actual order of offers consumed at decision time.
    orderOffers : List Offer → List Offer → List Offer
    orderOffers = helper "orderOffers" assignAll St

    -- Name the offer walk with its captured assignment arguments.
    walk : Peer → List Offer → (Point → Maybe ℕ) → (Point → JobPool → JobPool) →
      Outstanding → List Offer → Outstanding → Outstanding × List Req₀ × List (Point × Drop)
    walk = helper "go" assignPeer Outstanding

    -- The decision of a single offer carries its accounting state and request.
    OfferStep : Set
    OfferStep = datatype assignPeer "offerStep" Outstanding

    -- The actual classifier is the offer decision passed to the walk's with-clause.
    classify : Peer → List Offer → (Point → Maybe ℕ) → (Point → JobPool → JobPool) →
      Outstanding → Offer → List Offer → Outstanding → OfferStep
    classify l offers₀ forecast pick initial₀ entry rest o =
      classified (walk l offers₀ forecast pick initial₀ (entry ∷ rest) o)

    -- The compiled continuation of the offer walk after classification.
    walk-classified : Peer → List Offer → (Point → Maybe ℕ) → (Point → JobPool → JobPool) →
      Outstanding → Offer → List Offer → Outstanding → OfferStep → Outstanding × List Req₀ × List (Point × Drop)
    walk-classified l offers₀ forecast pick initial₀ entry rest o c =
      apply-classified (walk l offers₀ forecast pick initial₀ (entry ∷ rest) o) c

    -- Read the new accounting state of a classified offer.
    offer-state : OfferStep → Outstanding
    offer-state x = projection "state" x

    -- Read the requests of a classified offer.
    offer-request : OfferStep → List Req₀
    offer-request x = projection "request" x

    -- Read whether this offer stopped the walk on budget.
    offer-stopped : OfferStep → Bool
    offer-stopped x = projection "saturated" x

    -- Read the optional drop used by the private offer walk.
    offer-drop : OfferStep → Maybe Drop
    offer-drop x = projection "drop" x

    -- Construct the classifier record from its projections.
    offer-step : Outstanding → List Req₀ → Maybe Drop → Bool → OfferStep
    offer-step = helper "offerStep" assignPeer Outstanding

    -- Name the two possible ways the picked job prefix can end.
    PickStop : Set
    PickStop = datatype assignPeer "exhausted" Outstanding

    -- Name the flag for a fully exhausted eligible job pool.
    exhausted : PickStop
    exhausted = helper "exhausted" assignPeer Outstanding

    -- Name the flag for the first job that would exceed the budget.
    overBudget : PickStop
    overBudget = helper "overBudget" assignPeer Outstanding

    -- Split the actual private flag by its two constructors.
    pick-stop-cases : ∀ x → (x ≡ exhausted) ⊎ (x ≡ overBudget)
    pick-stop-cases = split-choice assignPeer "exhausted" "overBudget"

    -- Name the actual fitting-prefix algorithm.
    pickFitting : ℕ → ℕ → JobPool → JobPool × PickStop
    pickFitting = helper "pickFitting" assignPeer Outstanding

    -- Name the actual resolution of client choices against eligible jobs.
    orderJobs : JobPool → JobPool → JobPool
    orderJobs = helper "orderJobs" assignPeer Outstanding

  private
    -- A request contributes to its own lifetime's sum.
    contribution : Peer → Req → ℕ
    contribution l r with l ≟ᵖ owner r
    ... | yes _ = charge r
    ... | no _ = 0

  -- Sum live charges for one lifetime, taking all other owners out of the sum.
  chargesOf : Peer → List Req → ℕ
  chargesOf l [] = 0
  chargesOf l (r ∷ rs) = contribution l r + chargesOf l rs

  -- At lock boundaries, balances match live charges and unregistered lifetimes have no entry.
  Conserved : St → Set
  Conserved s =
    (∀ l → balance l (out s) ≡ chargesOf l (live s)) ×
    (∀ l → l ∉ registry s → PeerMap.lookup l (requestedBytes (out s)) ≡ nothing)

  private
    -- An absent optional value cannot be present.
    absent≢present : ∀ {A : Set} {x : A} → nothing ≢ just x
    absent≢present ()

    -- Erase all observable effects of a body disposition on the balance map.
    disposition-bytes : ∀ l r ok s →
      requestedBytes (out (bodyDisposition l r ok s)) ≡ requestedBytes (out s)
    disposition-bytes l r false s = refl
    disposition-bytes l r true s with PointMap.lookup (pt r) (ebState (out s))
    ... | just noBody = refl
    ... | just (bodyAcquired _) with bodySize (pt r) ≡ᵇ charge r
    ...   | true = refl
    ...   | false = refl
    disposition-bytes l r true s | nothing with bodySize (pt r) ≡ᵇ charge r
    ... | true = refl
    ... | false = refl

    -- Record the exact changes made by retiring an arrived request.
    ReplyLedgers : St → St → Req → Set
    ReplyLedgers s t r =
      (live t ≡ filterᵇ (λ q → not (rid r ≡ᵇ rid q)) (live s)) ×
      (released t ≡ (if any (λ q → rid r ≡ᵇ rid q) (live s)
                     then r ∷ released s else released s))

    -- The late size check leaves the retirement ledgers intact.
    finish-ledgers : ∀ l r s →
      (live (finishBody l r s) ≡ live s) × (released (finishBody l r s) ≡ released s)
    finish-ledgers l r s with bodySize (pt r) ≡ᵇ charge r
    ... | true = refl , refl
    ... | false = refl , refl

    -- The disposition leaves exactly the ledgers produced by the refund.
    disposition-ledgers : ∀ l r ok s →
      (live (bodyDisposition l r ok s) ≡ live s) × (released (bodyDisposition l r ok s) ≡ released s)
    disposition-ledgers l r false s = refl , refl
    disposition-ledgers l r true s with PointMap.lookup (pt r) (ebState (out s))
    ... | just noBody = refl , refl
    ... | just (bodyAcquired _) = finish-ledgers l r s
    ... | nothing = finish-ledgers l r s

    -- Invert a successful body reply to recover its refund and retirement.
    body-refund-view : ∀ {s t l p ok} →
      step s (processBody l p ok) ≡ just t →
      Σ[ r ∈ Req ] Σ[ rs ∈ List Req ] Σ[ q ∈ Point ] Σ[ size ∈ ℕ ] Σ[ bound ∈ ℕ ]
        ((lookup′ l (arrived s) ≡ r ∷ rs) ×
         (kind r ≡ Req₀.body q size bound) ×
         (requestedBytes (out t) ≡ requestedBytes (refundEbRequest l q size (out s))) ×
         ReplyLedgers s t r)
    body-refund-view {s} {t} {l} {p} {ok} eq with lookup′ l (arrived s)
    ... | [] = ⊥-elim (absent≢present eq)
    ... | r ∷ rs with kind r in kind-eq
    ...   | txs _ _ = ⊥-elim (absent≢present eq)
    ...   | Req₀.body q size bound with
      does (p ≟ᴾ q) ∧ wellFormed q ∧
        (if ok then bodySize q ≤ᵇ bound else not (bodySize q ≤ᵇ bound))
    ...     | false = ⊥-elim (absent≢present eq)
    ...     | true = r , rs , q , size , bound , refl , kind-eq ,
      trans (cong (requestedBytes ∘ out) target) (disposition-bytes l r ok refunded) ,
      subst (λ u → ReplyLedgers s u r) (sym target)
        (disposition-ledgers l r ok refunded)
      where
      -- The reply first refunds the declared bytes and retires the arrived head.
      refunded = retire l r rs (refundEbRequest l q size (out s)) s

      -- The successful step identifies the target after the disposition.
      target = sym (Maybeₚ.just-injective eq)

    -- The body refund returns the original accounting state when the key is absent.
    absent-body-refund : ∀ l p size o → PeerMap.lookup l (requestedBytes o) ≡ nothing →
      refundEbRequest l p size o ≡ o
    absent-body-refund l p size o absent rewrite absent = refl

    -- Apply absence of a balance entry to the byte map of a successful reply.
    late-reply-from-invariant : ∀ {s t l p ok} →
      Conserved s → l ∉ registry s → step s (processBody l p ok) ≡ just t →
      ∀ k → PeerMap.lookup k (requestedBytes (out t)) ≡ PeerMap.lookup k (requestedBytes (out s))
    late-reply-from-invariant {s} {t} {l} {p} {ok} inv absent success
      with body-refund-view {s} {t} {l} {p} {ok} success
    ... | r , rs , q , n , b , he , ke , balance-eq , _ =
      λ k → cong (PeerMap.lookup k) (trans balance-eq
        (cong requestedBytes (absent-body-refund l q n (out s) (proj₂ inv l absent))))

  -- Distinct requested offsets encode disjoint sets of offsets for the jobs.
  Disjoint : List (List ℕ) → Set
  Disjoint groups = Unique (concat groups)

  -- Flatten the offset sets represented by the jobs.
  requestedOffsets : JobPool → List ℕ
  requestedOffsets = concatMap (offsets ∘ proj₂)

  -- Enumerate the union of the requested offsets in ascending order.
  -- Haskell: processLeiosBlockTxs LF/Client/Replies.hs:660-663
  ascendingOffsets : JobPool → List ℕ
  ascendingOffsets = sort ∘ deduplicate Nat._≟_ ∘ requestedOffsets

  -- Match each received transaction size to its offset by position.
  -- Haskell: processLeiosBlockTxs LF/Client/Replies.hs:658-663
  alignTxs : JobPool → List ℕ → List (ℕ × ℕ)
  alignTxs js = zip (ascendingOffsets js)

  private
    -- Decide whether an aligned transaction belongs to a particular job.
    inJob? : ∀ j (entry : ℕ × ℕ) → Dec (proj₁ entry ∈ offsets j)
    inJob? j entry = Any.any? (proj₁ entry Nat.≟_) (offsets j)

    -- Restrict the aligned reply to a job's offsets.
    -- Haskell: checkJobSize LF/Client/Replies.hs:739-745
    jobEntries : Job → List (ℕ × ℕ) → List (ℕ × ℕ)
    jobEntries j = filter (inJob? j)

    -- Interpret the result of a Word32 conversion as a natural number.
    word32Value : ℕ → ℕ
    word32Value n = n % (2 ^ 32)

    -- Convert the job's received byte sum to Word32 and compare with its declaration.
    -- Haskell: checkJobSize LF/Client/Replies.hs:739-742
    jobSizeOK : List (ℕ × ℕ) → Job → Set
    jobSizeOK aligned j = word32Value (sum (map proj₂ (jobEntries j aligned))) ≡ bytes j

  -- The handler checks the count against the union and the Word32 sum for every job.
  -- Haskell: processLeiosBlockTxs LF/Client/Replies.hs:593-603
  TxReplyChecks : JobPool → List ℕ → Set
  TxReplyChecks js recv =
    (length recv ≡ length (ascendingOffsets js)) × All (jobSizeOK (alignTxs js recv) ∘ proj₂) js

  -- Bound the total payload bytes by the Word32 modulus. The transaction reply codec
  -- caps the entire encoded reply at 550000 bytes including margin (LF/Type.hs:205-238).
  ReplyBelowWord32 : List ℕ → Set
  ReplyBelowWord32 recv = sum recv < 2 ^ 32

  -- Each aligned group has exactly its job's offsets and its declared natural-number sum.
  data CheckedGroups : JobPool → List (List (ℕ × ℕ)) → Set where
    -- The empty request covers no reply entries.
    empty-groups : CheckedGroups [] []
    -- An individual check accounts for the bytes of the entire group.
    checked-group : ∀ {i j js group groups} →
      map proj₁ group ↭ offsets j →
      sum (map proj₂ group) ≡ bytes j →
      CheckedGroups js groups →
      CheckedGroups ((i , j) ∷ js) (group ∷ groups)

  -- The checked offset alignment partitions the whole received reply into job groups.
  PerJobOK : JobPool → List (ℕ × ℕ) → Set
  PerJobOK js recv =
    Σ[ groups ∈ List (List (ℕ × ℕ)) ] ((recv ↭ concat groups) × CheckedGroups js groups)

  private
    -- Summing received lengths is independent of their aligned order.
    perm-sum : ∀ {xs ys : List (ℕ × ℕ)} → xs ↭ ys → sum (map proj₂ xs) ≡ sum (map proj₂ ys)
    perm-sum p = Data.Nat.ListAction.Properties.sum-↭ (Perm.map⁺ proj₂ p)

    -- The count check ensures the zip retains every offset and size.
    zip-projections : ∀ (os recv : List ℕ) → length recv ≡ length os →
      (map proj₁ (zip os recv) ≡ os) × (map proj₂ (zip os recv) ≡ recv)
    zip-projections [] [] _ = refl , refl
    zip-projections [] (_ ∷ _) ()
    zip-projections (_ ∷ _) [] ()
    zip-projections (o ∷ os) (n ∷ ns) count with zip-projections os ns (ℕₚ.suc-injective count)
    ... | offsets-ok , sizes-ok = cong (o ∷_) offsets-ok , cong (n ∷_) sizes-ok

    -- A disjoint batch already has unique offsets, so deduplication removes none.
    deduplicate-unique : ∀ {os} → Unique os → deduplicate Nat._≟_ os ≡ os
    deduplicate-unique [] = refl
    deduplicate-unique {o ∷ os} (fresh ∷ unique) rewrite deduplicate-unique unique =
      cong (o ∷_) (Listₚ.filter-all (¬? ∘ (o Nat.≟_))
        (All.tabulate (λ member eq → All.lookup fresh member eq)))

    -- Cut aligned entries where the first job's offsets end.
    split-entries : ∀ prefix {rest entries} → map proj₁ entries ≡ prefix ++ rest →
      Σ[ front ∈ List (ℕ × ℕ) ] Σ[ tail ∈ List (ℕ × ℕ) ]
        ((entries ≡ front ++ tail) × (map proj₁ front ≡ prefix) × (map proj₁ tail ≡ rest))
    split-entries [] eq = [] , _ , refl , refl , eq
    split-entries (_ ∷ _) {entries = []} ()
    split-entries (o ∷ os) {entries = e ∷ es} eq
      with split-entries os (Listₚ.∷-injectiveʳ eq)
    ... | front , tail , refl , front-offsets , tail-offsets =
      (e ∷ front) , tail , refl , cong₂ _∷_ (Listₚ.∷-injectiveˡ eq) front-offsets , tail-offsets

    -- The remaining jobs have unique offsets and share none with the first job.
    cut-unique : ∀ (prefix : List ℕ) {rest} → Unique (prefix ++ rest) →
      Unique rest × (∀ {o} → o ∈ prefix → o ∉ rest)
    cut-unique [] unique = unique , λ ()
    cut-unique (o ∷ os) {rest} (fresh ∷ unique) with cut-unique os {rest} unique
    ... | tail-unique , separate = tail-unique , λ where
      (here refl) member → All.lookup fresh (Mem.∈-++⁺ʳ os member) refl
      (there first) member → separate first member

    -- Reordering the aligned map preserves the sum checked for each job.
    permute-checks : ∀ {js : JobPool} {xs ys : List (ℕ × ℕ)} → xs ↭ ys →
      All (jobSizeOK xs ∘ proj₂) js → All (jobSizeOK ys ∘ proj₂) js
    permute-checks {xs = xs} {ys = ys} p =
      All.map {P = jobSizeOK xs ∘ proj₂} {Q = jobSizeOK ys ∘ proj₂} λ {(_ , j)} check →
        trans (cong word32Value (sym (perm-sum (Perm.filter-↭ (inJob? j) p)))) check

    -- Recover exact checked groups once the entries are in job order.
    checked-groups : ∀ js {entries} →
      map proj₁ entries ≡ requestedOffsets js →
      Unique (requestedOffsets js) →
      ReplyBelowWord32 (map proj₂ entries) →
      All (jobSizeOK entries ∘ proj₂) js →
      Σ[ groups ∈ List (List (ℕ × ℕ)) ] ((entries ≡ concat groups) × CheckedGroups js groups)
    checked-groups [] {entries = []} _ _ _ _ = [] , refl , empty-groups
    checked-groups [] {entries = _ ∷ _} () _ _ _
    checked-groups ((_ , j) ∷ js) eq unique bound (check ∷ checks)
      with split-entries (offsets j) eq | cut-unique (offsets j) {requestedOffsets js} unique
    ... | front , tail , refl , front-offsets , tail-offsets | tail-unique , separate =
      let groups , tail-eq , tail-checked = checked-groups js tail-offsets tail-unique
            (ℕₚ.≤-<-trans (ℕₚ.m≤n+m tail-sum front-sum) split-bound)
            (All.tabulate tail-check)
      in (front ∷ groups) , cong (front ++_) tail-eq ,
         checked-group (↭-reflexive front-offsets) exact-size tail-checked
      where
      -- Name the byte sums of the two portions of this suffix.
      front-sum tail-sum : ℕ
      front-sum = sum (map proj₂ front)
      tail-sum = sum (map proj₂ tail)

      -- The suffix bound also bounds each portion, since byte sizes are nonnegative.
      split-bound : front-sum + tail-sum < 2 ^ 32
      split-bound rewrite sym (Data.Nat.ListAction.Properties.sum-++ (map proj₂ front) (map proj₂ tail))
                        | sym (Listₚ.map-++ proj₂ front tail) = bound

      -- The first job's restriction selects the whole front and none of the tail.
      first-entries : jobEntries j (front ++ tail) ≡ front
      first-entries =
        trans (Listₚ.filter-++ (inJob? j) front tail)
          (trans (cong₂ _++_ (Listₚ.filter-all (inJob? j) included)
                             (Listₚ.filter-none (inJob? j) excluded))
                 (Listₚ.++-identityʳ front))
        where
        -- Front entries project into the first job's offsets.
        included : All (λ e → proj₁ e ∈ offsets j) front
        included = All.tabulate λ {e} m →
          subst (proj₁ e ∈_) front-offsets (Mem.∈-map⁺ proj₁ m)

        -- The remaining offsets are disjoint from the first job's offsets.
        excluded : All (λ e → proj₁ e ∉ offsets j) tail
        excluded = All.tabulate λ {e} m first → separate first
          (subst (proj₁ e ∈_) tail-offsets (Mem.∈-map⁺ proj₁ m))

      -- The first job's sum is below the modulus, so the Word32 check is exact.
      exact-size : front-sum ≡ bytes j
      exact-size = trans (sym (m<n⇒m%n≡m (ℕₚ.≤-<-trans (ℕₚ.m≤m+n front-sum tail-sum) split-bound)))
        (trans (cong (word32Value ∘ sum ∘ map proj₂) (sym first-entries)) check)

      -- Restricting to any later job ignores the entire first group.
      tail-check : ∀ {ij} → ij ∈ js → jobSizeOK tail (proj₂ ij)
      tail-check {ij = _ , k} member =
        trans (cong (word32Value ∘ sum ∘ map proj₂) (sym entries-eq))
              (All.lookup checks member)
        where
        -- No entry in the front belongs to this later job.
        excluded : All (λ e → proj₁ e ∉ offsets k) front
        excluded = All.tabulate λ {e} m later → separate
          (subst (proj₁ e ∈_) front-offsets (Mem.∈-map⁺ proj₁ m))
          (Mem.∈-concatMap⁺ (offsets ∘ proj₂) {xs = js} {y = proj₁ e}
            (Any.map {Q = λ ij → proj₁ e ∈ offsets (proj₂ ij)} (λ { refl → later }) member))

        -- The same entries are selected before and after dropping the front.
        entries-eq : jobEntries k (front ++ tail) ≡ jobEntries k tail
        entries-eq = trans (Listₚ.filter-++ (inJob? k) front tail)
          (cong (_++ jobEntries k tail) (Listₚ.filter-none (inJob? k) excluded))

  -- The handler checks and codec bound give the exact partition of the aligned reply.
  handler-checks⇒PerJobOK : ∀ {js recv} →
    Disjoint (map (offsets ∘ proj₂) js) → TxReplyChecks js recv → ReplyBelowWord32 recv →
    PerJobOK js (alignTxs js recv)
  handler-checks⇒PerJobOK {js} {recv} unique (count , checks) bound
    with zip-projections (ascendingOffsets js) recv count
  ... | offsets-ok , sizes-ok
    with Perm.↭-map-inv proj₁
      (↭trans (↭-reflexive offsets-ok)
        (↭trans (sort-↭ (deduplicate Nat._≟_ (requestedOffsets js)))
                (↭-reflexive (deduplicate-unique unique))))
  ... | entries , eq , permutation
    with checked-groups js (sym eq) unique
      (subst (_< 2 ^ 32) (trans (cong sum (sym sizes-ok)) (perm-sum permutation)) bound)
      (permute-checks {js = js} permutation checks)
  ... | groups , entries-eq , checked =
    groups , ↭trans permutation (↭-reflexive entries-eq) , checked

  private
    -- The separate per-job size checks sum to the batch charge.
    group-sum : ∀ {js groups} → CheckedGroups js groups →
      sum (map proj₂ (concat groups)) ≡ sum (map (bytes ∘ proj₂) js)
    group-sum empty-groups = refl
    group-sum (checked-group {group = group} {groups = groups} _ eq rest)
      rewrite Listₚ.map-++ proj₂ group (concat groups)
            | Data.Nat.ListAction.Properties.sum-++ (map proj₂ group) (map proj₂ (concat groups)) =
      cong₂ _+_ eq (group-sum rest)

  -- At the refund boundary the bytes of a checked transaction batch equal its charge.
  txRefund≡charge : ∀ {js recv} →
    Disjoint (map (offsets ∘ proj₂) js) → TxReplyChecks js recv → ReplyBelowWord32 recv →
    sum recv ≡ sum (map (bytes ∘ proj₂) js)
  txRefund≡charge {js} {recv} disjoint handler@(count , _) bound
    with handler-checks⇒PerJobOK {js} {recv} disjoint handler bound
  ... | groups , alignment , checks =
    trans (cong sum (sym (proj₂ (zip-projections (ascendingOffsets js) recv count))))
      (trans (perm-sum alignment) (group-sum checks))

  private
    -- Equality of a guarded success identifies the next state.
    enabled : ∀ {A : Set} (b : Bool) {x y : A} →
      (if b then just x else nothing) ≡ just y → x ≡ y
    enabled true = Maybeₚ.just-injective
    enabled false eq = ⊥-elim (absent≢present eq)

    -- Convert an absent balance to zero.
    value : Maybe ℕ → ℕ
    value = maybe′ (λ n → n) 0

    -- Test the owner of a request.
    owned : Peer → Req → Bool
    owned l r = does (l ≟ᵖ owner r)

    -- Read the charge declared by a request.
    amount : Req₀ → ℕ
    amount (Req₀.body _ size _) = size
    amount (txs _ jobs) = sum (map (bytes ∘ proj₂) jobs)

    -- Flatten the FIFO stages in arrival order, with the unpublished suffix last.
    waiting : Peer → St → List Req
    waiting l s = lookup′ l (arrived s) ++
      (lookup′ l (inflight s) ++ (lookup′ l (held s) ++
        (lookup′ l (queue s) ++ filterᵇ (owned l) (toPublish s))))

    -- The client marker remains present after a stop or failure.
    Seen : St → Peer → Set
    Seen s l = PeerMap.lookup l (clientUp s) ≢ nothing

    -- A scheduler token identifies its mint and whether cancellation retired it.
    Token : St → Peer → Req → Set
    Token s l r =
      (l ≡ owner r) × (charge r ≡ amount (kind r)) ×
      ((r ∈ live s) ⊎ ((l ∉ registry s) × (r ∈ released s)))

    -- Track the allocated IDs in the half-open range 0 ≤ i < nextId.
    record Ids (n : ℕ) (rs : List Req) : Set where
      constructor ids
      field
        distinct : Unique (map rid rs)
        allocated : ∀ i → i < n → i ∈ map rid rs
        below : ∀ {i} → i ∈ map rid rs → i < n
    open Ids

    -- Index the accounting facts by the fields they depend on.
    record Book (m : PeerMap.Map Peer ℕ) (reg : List Peer) (ls rs : List Req) (n : ℕ) : Set where
      constructor book
      field
        charges : ∀ l → value (m l) ≡ chargesOf l ls
        absent : ∀ l → l ∉ reg → m l ≡ nothing
        capped : ∀ l → value (m l) ≤ cap l
        serials : Ids n (ls ++ rs)
    open Book

    -- The inductive state also accounts for outstanding scheduler tokens.
    record Invariant (s : St) : Set where
      constructor invariant
      field
        accounting : Book (requestedBytes (out s)) (registry s) (live s) (released s) (nextId s)
        seen-registry : ∀ {l} → l ∈ registry s → Seen s l
        seen-waiting : ∀ l → waiting l s ≢ [] → Seen s l
        tokens : ∀ l → All (Token s l) (waiting l s)
        waiting-ids : ∀ l → Unique (map rid (waiting l s))
    open Invariant

    -- The empty state has no charges, scheduler tokens or issued IDs.
    initial : Invariant s₀
    initial = invariant
      (book (λ _ → refl) (λ _ _ → refl) (λ _ → Nat.z≤n)
        (ids [] (λ _ ()) (λ ())))
      (λ ()) (λ _ ne → ⊥-elim (ne refl)) (λ _ → []) (λ _ → [])

    -- Sum by owner distributes over concatenation.
    charges-++ : ∀ l xs ys → chargesOf l (xs ++ ys) ≡ chargesOf l xs + chargesOf l ys
    charges-++ l [] ys = refl
    charges-++ l (r ∷ xs) ys =
      trans (cong (contribution l r +_) (charges-++ l xs ys))
        (sym (ℕₚ.+-assoc (contribution l r) (chargesOf l xs) (chargesOf l ys)))

    -- A sum is invariant under moving a ghost request between positions.
    charges-permute : ∀ l {xs ys} → xs ↭ ys → chargesOf l xs ≡ chargesOf l ys
    charges-permute l ↭refl = refl
    charges-permute l (↭prep x pr) = cong (contribution l x +_) (charges-permute l pr)
    charges-permute l (↭swap {ys = ys} x y pr) =
      trans (cong (λ n → contribution l x + (contribution l y + n)) (charges-permute l pr))
        (trans (sym (ℕₚ.+-assoc (contribution l x) (contribution l y) _))
          (trans (cong (_+ chargesOf l ys) (ℕₚ.+-comm (contribution l x) (contribution l y)))
            (ℕₚ.+-assoc (contribution l y) (contribution l x) _)))
    charges-permute l (↭trans p q) = trans (charges-permute l p) (charges-permute l q)

    -- A permutation transports a list of pairwise distinct entries.
    unique-permute : ∀ {A : Set} {xs ys : List A} → xs ↭ ys → Unique xs → Unique ys
    unique-permute ↭refl u = u
    unique-permute (↭prep x p) (h ∷ u) =
      All.tabulate (λ m → All.lookup h (Perm.∈-resp-↭ (↭-sym p) m)) ∷ unique-permute p u
    unique-permute (↭swap x y p) ((x≢y ∷ hx) ∷ hy ∷ u) =
      ((λ q → x≢y (sym q)) ∷
        All.tabulate (λ m → All.lookup hy (Perm.∈-resp-↭ (↭-sym p) m))) ∷
      All.tabulate (λ m → All.lookup hx (Perm.∈-resp-↭ (↭-sym p) m)) ∷ unique-permute p u
    unique-permute (↭trans p q) u = unique-permute q (unique-permute p u)

    -- Reordering the ledger preserves its interval and uniqueness.
    ids-permute : ∀ {n xs ys} → xs ↭ ys → Ids n xs → Ids n ys
    ids-permute p (ids unique covers upper) =
      ids (unique-permute (Perm.map⁺ rid p) unique)
          (λ i lt → Perm.∈-resp-↭ (Perm.map⁺ rid p) (covers i lt))
          (λ m → upper (Perm.∈-resp-↭ (Perm.map⁺ rid (↭-sym p)) m))

    -- A Boolean filter includes matching members.
    filter-in : ∀ {A : Set} (f : A → Bool) {r xs} →
      r ∈ xs → T (f r) → r ∈ filterᵇ f xs
    filter-in f = Mem.∈-filter⁺ (T? ∘ f)

    -- Membership in the filter gives original membership and a passing test.
    filter-out : ∀ {A : Set} (f : A → Bool) {r xs} →
      r ∈ filterᵇ f xs → (r ∈ xs) × T (f r)
    filter-out f = Mem.∈-filter⁻ (T? ∘ f)

    -- Filtering both ways partitions a list up to permutation.
    partition-permute : ∀ {A : Set} (f : A → Bool) (xs : List A) →
      xs ↭ filterᵇ (not ∘ f) xs ++ filterᵇ f xs
    partition-permute f [] = ↭refl
    partition-permute f (x ∷ xs) with f x
    ... | false = ↭prep x (partition-permute f xs)
    ... | true = ↭trans (↭prep x (partition-permute f xs))
      (↭-sym (Perm.shift x (filterᵇ (not ∘ f) xs) (filterᵇ f xs)))

    -- Any client-flag write makes its own key known.
    seen-new : ∀ s l b → PeerMap.lookup l (PeerMap.insert l b (clientUp s)) ≢ nothing
    seen-new s l b eq = absent≢present (trans (sym eq) (PeerMap.lookup-insert-same l b (clientUp s)))

    -- Writing a client flag preserves any previously known key.
    seen-insert : ∀ {s l} k b → Seen s l →
      PeerMap.lookup l (PeerMap.insert k b (clientUp s)) ≢ nothing
    seen-insert {s} {l} k b old with k ≟ᵖ l
    ... | yes refl = λ eq → absent≢present (sym eq)
    ... | no ne = old

    -- A decidable mismatch passes the complementary Boolean filter.
    mismatch : ∀ {x y : Peer} → x ≢ y → T (not (does (x ≟ᵖ y)))
    mismatch {x} {y} neq with x ≟ᵖ y
    ... | yes eq = ⊥-elim (neq eq)
    ... | no _ = tt

    -- A decidable match passes the Boolean filter.
    match : ∀ {x y : Peer} → x ≡ y → T (does (x ≟ᵖ y))
    match {x} {.x} refl with x ≟ᵖ x
    ... | yes _ = tt
    ... | no neq = ⊥-elim (neq refl)

    -- A passing complementary filter implies that the keys differ.
    mismatch⁻ : ∀ {x y : Peer} → T (not (does (x ≟ᵖ y))) → x ≢ y
    mismatch⁻ {x} {y} p with x ≟ᵖ y
    ... | yes _ = ⊥-elim p
    ... | no neq = neq

    -- The cancellation filter removes all charges owned by its key.
    charges-remove-own : ∀ l rs → chargesOf l (filterᵇ (not ∘ owned l) rs) ≡ 0
    charges-remove-own l [] = refl
    charges-remove-own l (r ∷ rs) with l ≟ᵖ owner r in eq
    ... | yes _ = charges-remove-own l rs
    ... | no _ rewrite eq = charges-remove-own l rs

    -- Cancelled requests never contribute to the sum at a distinct key.
    charges-remove-other : ∀ l k rs → l ≢ k →
      chargesOf k (filterᵇ (not ∘ owned l) rs) ≡ chargesOf k rs
    charges-remove-other l k [] ne = refl
    charges-remove-other l k (r ∷ rs) ne with l ≟ᵖ owner r
    ... | yes lp with k ≟ᵖ owner r
    ...   | yes kp = ⊥-elim (ne (trans lp (sym kp)))
    ...   | no _ = charges-remove-other l k rs ne
    charges-remove-other l k (r ∷ rs) ne | no _ with k ≟ᵖ owner r
    ... | yes _ = cong (charge r +_) (charges-remove-other l k rs ne)
    ... | no _ = charges-remove-other l k rs ne

    -- Removing a key from the registry excludes it.
    unregistered-after : ∀ l s → l ∉ registry (unregister l s)
    unregistered-after l s member =
      mismatch⁻ {x = l} {y = l}
        (proj₂ (filter-out (λ k → not (does (l ≟ᵖ k))) {xs = registry s} member)) refl

    -- A distinct key's registry membership survives cancellation.
    keeps-registration : ∀ {s l k} → l ≢ k → k ∈ registry s → k ∈ registry (unregister l s)
    keeps-registration {s} {l} {k} ne mem =
      filter-in (λ v → not (does (l ≟ᵖ v))) mem (mismatch ne)

    -- Cancellation changes the balance and ledger only for the cancelled owner.
    cancel-book : ∀ s l → Invariant s →
      Book (requestedBytes (out (unregister l s))) (registry (unregister l s))
           (live (unregister l s)) (released (unregister l s)) (nextId s)
    cancel-book s l inv = book sums missing limit history
      where
      -- Read the pre-cancellation accounting facts.
      old = accounting inv

      -- A cancelled balance defaults to zero while other sums remain intact.
      sums : ∀ k → value (requestedBytes (out (unregister l s)) k) ≡ chargesOf k (live (unregister l s))
      sums k with l ≟ᵖ k
      ... | yes refl = sym (charges-remove-own l (live s))
      ... | no ne = trans (charges old k) (sym (charges-remove-other l k (live s) ne))

      -- Old absent keys and the deleted key have no balance entry.
      missing : ∀ k → k ∉ registry (unregister l s) →
        PeerMap.lookup k (requestedBytes (out (unregister l s))) ≡ nothing
      missing k out-of-registry with l ≟ᵖ k
      ... | yes refl = refl
      ... | no ne = absent old k (out-of-registry ∘ keeps-registration {s = s} ne)

      -- Deletion sets the cancelled balance to zero and preserves other caps.
      limit : ∀ k → value (requestedBytes (out (unregister l s)) k) ≤ cap k
      limit k with l ≟ᵖ k
      ... | yes refl = Nat.z≤n
      ... | no ne = capped old k

      -- Cancelling moves exactly the owner's live records into the released list.
      history : Ids (nextId s) (live (unregister l s) ++ released (unregister l s))
      history = ids-permute
        (↭trans (Perm.++⁺ʳ (released s) (partition-permute (owned l) (live s)))
          (↭-reflexive (Listₚ.++-assoc
            (live (unregister l s)) (filterᵇ (owned l) (live s)) (released s))))
        (serials old)

    -- Pending tokens remain identifiable through a cancellation.
    cancel-token : ∀ s l k {r} → Token s k r → Token (unregister l s) k r
    cancel-token s l k (own , shape , inj₂ (abs , done)) =
      own , shape , inj₂
        (abs ∘ proj₁ ∘ filter-out (λ k′ → not (does (l ≟ᵖ k′))) ,
         Mem.∈-++⁺ʳ (filterᵇ (owned l) (live s)) done)
    cancel-token s l k {r} (refl , shape , inj₁ active) with l ≟ᵖ owner r
    ... | yes refl = refl , shape , inj₂ (unregistered-after l s ,
      Mem.∈-++⁺ˡ (filter-in (owned l) active (match refl)))
    ... | no ne = refl , shape , inj₁ (filter-in (not ∘ owned l) active (mismatch ne))

    -- An unregister leaves waiting lists in place while recording the cancellation.
    cancel-invariant : ∀ l {s} → Invariant s → Invariant (unregister l s)
    cancel-invariant l {s} inv = invariant
      (cancel-book s l inv)
      (λ m → seen-registry inv (proj₁ (filter-out (λ k → not (does (l ≟ᵖ k))) m)))
      (seen-waiting inv)
      (λ k → All.map (cancel-token s l k) (tokens inv k))
      (waiting-ids inv)

    -- Comparing a default lookup to its explicit optional balance.
    balance-value : ∀ k o → balance k o ≡ value (requestedBytes o k)
    balance-value k o with requestedBytes o k
    ... | nothing = refl
    ... | just _ = refl

    -- Construct the head minted for a single charged request.
    ghost : Peer → ℕ → Req₀ → Req
    ghost l n (Req₀.body q size bound) = req n l q (Req₀.body q size bound) size
    ghost l n (txs q js) = req n l q (txs q js) (amount (txs q js))

    -- The machine mints one head and increments its ID for the remainder.
    mint-cons : ∀ l n r rs → mint l n (r ∷ rs) ≡ ghost l n r ∷ mint l (suc n) rs
    mint-cons l n (Req₀.body _ _ _) rs = refl
    mint-cons l n (txs _ _) rs = refl

    -- The ghost is owned by the assigned lifetime.
    ghost-owner : ∀ l n r → l ≡ owner (ghost l n r)
    ghost-owner l n (Req₀.body _ _ _) = refl
    ghost-owner l n (txs _ _) = refl

    -- The ghost uses the exact declared charge.
    ghost-amount : ∀ l n r → charge (ghost l n r) ≡ amount r
    ghost-amount l n (Req₀.body _ _ _) = refl
    ghost-amount l n (txs _ _) = refl

    -- The ghost retains the original request shape.
    ghost-kind : ∀ l n r → kind (ghost l n r) ≡ r
    ghost-kind l n (Req₀.body _ _ _) = refl
    ghost-kind l n (txs _ _) = refl

    -- The ghost takes precisely the next identifier.
    ghost-id : ∀ l n r → rid (ghost l n r) ≡ n
    ghost-id l n (Req₀.body _ _ _) = refl
    ghost-id l n (txs _ _) = refl

    -- The newest ID extends a completely allocated interval by one.
    issue-id : ∀ {n past r} → rid r ≡ n → Ids n past → Ids (suc n) (r ∷ past)
    issue-id {n} {past} {r} eq (ids unique covers upper) = ids
      (All.tabulate (λ {i} m e → ℕₚ.<-irrefl (trans (sym e) eq) (upper m)) ∷ unique)
      cover-next up-next
      where
      -- The extended interval is the old interval and its new endpoint.
      cover-next : ∀ i → i < suc n → i ∈ map rid (r ∷ past)
      cover-next i (Nat.s≤s i≤n) with i Nat.≟ n
      ... | yes same = here (trans same (sym eq))
      ... | no ne = there (covers i (ℕₚ.≤∧≢⇒< i≤n ne))

      -- Every old ID remains below the new next ID.
      up-next : ∀ {i} → i ∈ map rid (r ∷ past) → i < suc n
      up-next (here same) = subst (_< suc n) (sym (trans same eq)) (ℕₚ.n<1+n n)
      up-next (there mem) = ℕₚ.<-trans (upper mem) (ℕₚ.n<1+n n)

    -- Minting allocates every ID in its fresh interval exactly once.
    mint-ids : ∀ l n rs past → Ids n past → Ids (n + length rs) (mint l n rs ++ past)
    mint-ids l n [] past hist rewrite ℕₚ.+-identityʳ n = hist
    mint-ids l n (r ∷ rs) past hist rewrite mint-cons l n r rs | ℕₚ.+-suc n (length rs) =
      ids-permute (Perm.shift (ghost l n r) (mint l (suc n) rs) past)
        (mint-ids l (suc n) rs (ghost l n r ∷ past) (issue-id (ghost-id l n r) hist))

    -- Minted requests are consistently owned and carry their declared sizes.
    mint-shape : ∀ l n rs →
      All (λ r → (l ≡ owner r) × (charge r ≡ amount (kind r))) (mint l n rs)
    mint-shape l n [] = []
    mint-shape l n (r ∷ rs) rewrite mint-cons l n r rs =
      (ghost-owner l n r , trans (ghost-amount l n r) (cong amount (sym (ghost-kind l n r)))) ∷
      mint-shape l (suc n) rs

    -- The contributions by the minting owner equal the total decision charge.
    mint-charges : ∀ l n rs → chargesOf l (mint l n rs) ≡ sum (map amount rs)
    mint-charges l n [] = refl
    mint-charges l n (r ∷ rs) rewrite mint-cons l n r rs with l ≟ᵖ owner (ghost l n r)
    ... | yes _ = cong₂ _+_ (ghost-amount l n r) (mint-charges l (suc n) rs)
    ... | no ne = ⊥-elim (ne (ghost-owner l n r))

    -- A mint leaves the other peers' contributions at zero.
    mint-charges-other : ∀ l k n rs → l ≢ k → chargesOf k (mint l n rs) ≡ 0
    mint-charges-other l k n [] ne = refl
    mint-charges-other l k n (r ∷ rs) ne rewrite mint-cons l n r rs with k ≟ᵖ owner (ghost l n r)
    ... | yes eq = ⊥-elim (ne (trans (ghost-owner l n r) (sym eq)))
    ... | no _ = mint-charges-other l k (suc n) rs ne

    -- Map and filter distribute over appending pending writes.
    filter-append : ∀ {A : Set} (p : A → Bool) xs ys →
      filterᵇ p (xs ++ ys) ≡ filterᵇ p xs ++ filterᵇ p ys
    filter-append p [] ys = refl
    filter-append p (x ∷ xs) ys with p x
    ... | true = cong (x ∷_) (filter-append p xs ys)
    ... | false = filter-append p xs ys

    -- Inserting a FIFO returns that list at the inserted key.
    fifo-insert-same : ∀ {A : Set} l (xs : List A) m → lookup′ l (PeerMap.insert l xs m) ≡ xs
    fifo-insert-same l xs m rewrite PeerMap.lookup-insert-same l xs m = refl

    -- Inserting a FIFO leaves any distinct key unchanged.
    fifo-insert-other : ∀ {A : Set} l k (xs : List A) m → l ≢ k →
      lookup′ k (PeerMap.insert l xs m) ≡ lookup′ k m
    fifo-insert-other l k xs m ne rewrite PeerMap.lookup-insert-other l k xs m ne = refl

    -- Enqueue appends one token to the selected lifetime.
    fifo-enqueue-same : ∀ {A : Set} l (r : A) m → lookup′ l (enqueue l r m) ≡ lookup′ l m ++ (r ∷ [])
    fifo-enqueue-same l r m rewrite PeerMap.lookup-insertWith-same (λ new old → old ++ new) l (r ∷ []) m
      with PeerMap.lookup l m
    ... | nothing = refl
    ... | just _ = refl

    -- Enqueue leaves every other lifetime's FIFO in place.
    fifo-enqueue-other : ∀ {A : Set} l k (r : A) m → l ≢ k →
      lookup′ k (enqueue l r m) ≡ lookup′ k m
    fifo-enqueue-other l k r m ne
      rewrite PeerMap.lookup-insertWith-other (λ new old → old ++ new) l k (r ∷ []) m ne = refl

    -- Four preserved prefixes preserve the waiting list when its suffix changes.
    waiting-append : ∀ l s rs →
      waiting l (record s { toPublish = toPublish s ++ rs }) ≡ waiting l s ++ filterᵇ (owned l) rs
    waiting-append l s rs rewrite filter-append (owned l) (toPublish s) rs =
      sym (trans (Listₚ.++-assoc (lookup′ l (arrived s)) _ _)
        (cong (lookup′ l (arrived s) ++_)
          (trans (Listₚ.++-assoc (lookup′ l (inflight s)) _ _)
            (cong (lookup′ l (inflight s) ++_)
              (trans (Listₚ.++-assoc (lookup′ l (held s)) _ _)
                (cong (lookup′ l (held s) ++_)
                  (Listₚ.++-assoc (lookup′ l (queue s)) _ _)))))))

    -- Restrict distinct identifiers to a subsequence of scheduler tokens.
    unique-sub : ∀ {A : Set} {xs ys : List A} → xs Sub.⊆ ys → Unique ys → Unique xs
    unique-sub Sub.[] [] = []
    unique-sub (Sub._∷ʳ_ _ sub) (_ ∷ un) = unique-sub sub un
    unique-sub (Sub._∷_ refl sub) (hd ∷ un) =
      All.tabulate (λ m → All.lookup hd (Sub.lookup sub m)) ∷ unique-sub sub un

    -- Deleting any one contiguous FIFO stage leaves an ordered subsequence.
    drop-stage : ∀ (prefix removed suffix : List Req) → prefix ++ suffix Sub.⊆ prefix ++ removed ++ suffix
    drop-stage [] [] suffix = Sub.⊆-refl
    drop-stage [] (r ∷ rs) suffix = Sub._∷ʳ_ r (drop-stage [] rs suffix)
    drop-stage (r ∷ rs) removed suffix = Sub._∷_ refl (drop-stage rs removed suffix)

    -- A nonempty subsequence forces the original FIFO to be nonempty.
    sub-nonempty : ∀ {xs ys : List Req} → xs Sub.⊆ ys → xs ≢ [] → ys ≢ []
    sub-nonempty Sub.[] ne refl = ne refl
    sub-nonempty (Sub._∷_ _ _) ne ()
    sub-nonempty (Sub._∷ʳ_ _ _) ne ()

    -- Transfer waiting facts through an ordered deletion and a token update.
    advance-waiting : ∀ {s t} → Invariant s →
      Book (requestedBytes (out t)) (registry t) (live t) (released t) (nextId t) →
      (∀ {l} → l ∈ registry t → Seen t l) →
      (∀ {l} → Seen s l → Seen t l) →
      (∀ k → waiting k t Sub.⊆ waiting k s) →
      (∀ k {r} → r ∈ waiting k t → Token s k r → Token t k r) →
      Invariant t
    advance-waiting inv book′ seen′ keepSeen sub keepToken =
      invariant book′ seen′
        (λ k ne → keepSeen (seen-waiting inv k (sub-nonempty (sub k) ne)))
        (λ k → All.tabulate (λ member → keepToken k member (All.lookup (tokens inv k) (Sub.lookup (sub k) member))))
        (λ k → unique-sub (Subₚ.map⁺ rid (sub k)) (waiting-ids inv k))

    -- Move or discard FIFO entries while preserving the original book and registry.
    fifo-frame : ∀ {s t} → Invariant s →
      registry s ≡ registry t → live s ≡ live t → released s ≡ released t →
      requestedBytes (out s) ≡ requestedBytes (out t) → nextId s ≡ nextId t →
      (∀ {l} → Seen s l → Seen t l) → (∀ k → waiting k t Sub.⊆ waiting k s) → Invariant t
    fifo-frame {s} {t} inv reg-eq live-eq released-eq bytes-eq id-eq seen sub =
      advance-waiting inv
        (subst-book (accounting inv) bytes-eq reg-eq live-eq released-eq id-eq)
        (λ m → seen (seen-registry inv (subst (_ ∈_) (sym reg-eq) m)))
        seen sub
        (λ _ _ → map-token reg-eq live-eq released-eq)
      where
      -- Transport accounting along equality of its five indices.
      subst-book : ∀ {m m′ reg reg′ ls ls′ rs rs′ n n′} → Book m reg ls rs n →
        m ≡ m′ → reg ≡ reg′ → ls ≡ ls′ → rs ≡ rs′ → n ≡ n′ → Book m′ reg′ ls′ rs′ n′
      subst-book a refl refl refl refl refl = a

      -- Preserve each token when the registry and ghost lists agree.
      map-token : ∀ {reg reg′ ls ls′ rs rs′ k r} →
        reg ≡ reg′ → ls ≡ ls′ → rs ≡ rs′ →
        ((k ≡ owner r) × (charge r ≡ amount (kind r)) × (r ∈ ls ⊎ ((k ∉ reg) × (r ∈ rs)))) →
        ((k ≡ owner r) × (charge r ≡ amount (kind r)) × (r ∈ ls′ ⊎ ((k ∉ reg′) × (r ∈ rs′))))
      map-token refl refl refl p = p

    -- Fields outside the book, registry and waiting queues do not affect the invariant.
    unchanged : ∀ {s t} → Invariant s →
      requestedBytes (out s) ≡ requestedBytes (out t) →
      registry s ≡ registry t → live s ≡ live t → released s ≡ released t →
      nextId s ≡ nextId t → clientUp s ≡ clientUp t →
      (∀ k → waiting k s ≡ waiting k t) → Invariant t
    unchanged inv books reg ls rs ids-eq clients ws =
      fifo-frame inv reg ls rs books ids-eq
        (λ {l} p → subst (λ m → m l ≢ nothing) clients p)
        (λ k → Sub.⊆-reflexive (sym (ws k)))

    -- A Boolean expression selects one of two valid states.
    choose-invariant : ∀ b {s t} → Invariant s → Invariant t → Invariant (if b then s else t)
    choose-invariant true left right = left
    choose-invariant false left right = right

    -- A bracket exit either cancels the registration or leaves accounting intact.
    exit-preserves : ∀ l {s} → Invariant s → Invariant (exitBracket l s)
    exit-preserves l {s} inv with holderCount l s
    ... | 0 = unchanged inv refl refl refl refl refl refl (λ _ → refl)
    ... | suc n = unchanged (choose-invariant (registered l s) (cancel-invariant l inv) inv)
      refl refl refl refl refl refl (λ _ → refl)

    -- A missing client marker excludes an old waiting list for that lifetime.
    unseen-empty : ∀ {s l} → Invariant s → clientUp s l ≡ nothing → waiting l s ≡ []
    unseen-empty {s} {l} inv missing with waiting l s in eq
    ... | [] = refl
    ... | r ∷ rs = ⊥-elim (seen-waiting inv l (λ p → absent-list (trans (sym eq) p)) missing)
      where
      -- A nonempty FIFO cannot equal the empty list.
      absent-list : r ∷ rs ≢ []
      absent-list ()

    -- A fresh registration writes the client marker before creating any tokens.
    register-new : ∀ l {s} → Invariant s → clientUp s l ≡ nothing → Invariant
      (record s { registry = registry s ++ (l ∷ []) ; clientUp = PeerMap.insert l true (clientUp s) })
    register-new l {s} inv missing = invariant
      (book (charges old)
            (λ k absent-reg → absent old k (absent-reg ∘ Mem.∈-++⁺ˡ))
            (capped old) (serials old))
      known (λ k ne → seen-insert {s = s} {l = k} l true (seen-waiting inv k ne))
      new-tokens (waiting-ids inv)
      where
      -- A registration never changes the installed byte balances or ghost IDs.
      old = accounting inv

      -- Either existing known lifetime or the newly inserted client is registered.
      known : ∀ {k} → k ∈ registry s ++ (l ∷ []) →
        PeerMap.insert l true (clientUp s) k ≢ nothing
      known {k} m with Mem.∈-++⁻ (registry s) m
      ... | inj₁ prior = seen-insert {s = s} {l = k} l true (seen-registry inv prior)
      ... | inj₂ (here refl) = seen-new s l true
      ... | inj₂ (there ())

      -- A previously cancelled token of a different lifetime stays cancelled.
      new-tokens : ∀ k → All
        (Token (record s { registry = registry s ++ (l ∷ []) ; clientUp = PeerMap.insert l true (clientUp s) }) k)
        (waiting k s)
      new-tokens k with l ≟ᵖ k
      ... | yes refl rewrite unseen-empty inv missing = []
      ... | no ne = All.map go (tokens inv k)
        where
        -- The added registration is for a key distinct from this waiting token.
        go : ∀ {r} → Token s k r → Token
          (record s { registry = registry s ++ (l ∷ []) ; clientUp = PeerMap.insert l true (clientUp s) }) k r
        go (owner-eq , shape , inj₁ live-mem) = owner-eq , shape , inj₁ live-mem
        go (owner-eq , shape , inj₂ (no-reg , done)) = owner-eq , shape , inj₂ (still-absent , done)
          where
          -- Absent members cannot be introduced by registering another key.
          still-absent : k ∉ registry s ++ (l ∷ [])
          still-absent m with Mem.∈-++⁻ (registry s) m
          ... | inj₁ prior = no-reg prior
          ... | inj₂ (here eq) = ne (sym eq)
          ... | inj₂ (there ())

    -- Enqueuing a published batch distributes its per-peer subsequence into the FIFO map.
    published-fifo : ∀ k m batch →
      lookup′ k (foldl (λ table r → enqueue (owner r) r table) m batch) ≡
      lookup′ k m ++ filterᵇ (owned k) batch
    published-fifo k m [] = sym (Listₚ.++-identityʳ (lookup′ k m))
    published-fifo k m (r ∷ rs) with k ≟ᵖ owner r
    ... | yes refl rewrite published-fifo k (enqueue k r m) rs | fifo-enqueue-same k r m =
      Listₚ.++-assoc (lookup′ k m) (r ∷ []) (filterᵇ (owned k) rs)
    ... | no ne rewrite published-fifo k (enqueue (owner r) r m) rs
      | fifo-enqueue-other (owner r) k r m (ne ∘ sym) = refl

    -- Publication changes only the location of a suffix of waiting requests.
    publish-waiting : ∀ s k →
      waiting k (record s { queue = foldl (λ table r → enqueue (owner r) r table) (queue s) (toPublish s)
                          ; toPublish = [] }) ≡ waiting k s
    publish-waiting s k rewrite published-fifo k (queue s) (toPublish s)
      | Listₚ.++-identityʳ (lookup′ k (queue s) ++ filterᵇ (owned k) (toPublish s)) = refl

    -- Popping puts the current queue head in the empty held slot.
    pop-waiting : ∀ s l r rest →
      lookup′ l (held s) ≡ [] → lookup′ l (queue s) ≡ r ∷ rest →
      ∀ k → waiting k (record s { queue = PeerMap.insert l rest (queue s)
                                ; held = PeerMap.insert l (r ∷ []) (held s) }) ≡ waiting k s
    pop-waiting s l r rest held-eq queue-eq k with l ≟ᵖ k
    ... | yes refl rewrite held-eq | queue-eq = refl
    ... | no ne = refl

    -- Sending moves the held head to the end of the in-flight FIFO.
    send-waiting : ∀ s l r → lookup′ l (held s) ≡ r ∷ [] →
      ∀ k → waiting k (record s { held = PeerMap.delete l (held s)
                               ; inflight = enqueue l r (inflight s) }) ≡ waiting k s
    send-waiting s l r held-eq k with l ≟ᵖ k
    ... | yes refl rewrite held-eq with PeerMap.lookup l (inflight s)
    ...   | nothing = refl
    ...   | just rs = cong (lookup′ l (arrived s) ++_)
      (Listₚ.++-assoc rs (r ∷ []) (lookup′ l (queue s) ++ filterᵇ (owned l) (toPublish s)))
    send-waiting s l r held-eq k | no ne = refl

    -- Receiving moves the in-flight head to the end of the arrived FIFO.
    reply-waiting : ∀ s l r rest → lookup′ l (inflight s) ≡ r ∷ rest →
      ∀ k → waiting k (record s { inflight = PeerMap.insert l rest (inflight s)
                               ; arrived = enqueue l r (arrived s) }) ≡ waiting k s
    reply-waiting s l r rest head-eq k with l ≟ᵖ k
    ... | yes refl rewrite head-eq with PeerMap.lookup l (arrived s)
    ...   | nothing = refl
    ...   | just rs = Listₚ.++-assoc rs (r ∷ [])
        (rest ++ (lookup′ l (held s) ++ (lookup′ l (queue s) ++ filterᵇ (owned l) (toPublish s))))
    reply-waiting s l r rest head-eq k | no ne = refl

    -- Stopping discards the in-flight stage while preserving its charged ghost records.
    stop-waiting : ∀ s l k → waiting k
      (record s { inflight = PeerMap.delete l (inflight s) }) Sub.⊆ waiting k s
    stop-waiting s l k with l ≟ᵖ k
    ... | yes refl = drop-stage (lookup′ l (arrived s)) (lookup′ l (inflight s))
        (lookup′ l (held s) ++ (lookup′ l (queue s) ++ filterᵇ (owned l) (toPublish s)))
    ... | no ne = Sub.⊆-refl

    -- Failure drops all three client-side waiting stages for the failed lifetime.
    fail-waiting : ∀ s l k → waiting k
      (record s { arrived = PeerMap.delete l (arrived s) ; inflight = PeerMap.delete l (inflight s)
                ; held = PeerMap.delete l (held s) }) Sub.⊆ waiting k s
    fail-waiting s l k with l ≟ᵖ k
    ... | yes refl = Sub.⊆-trans
        (drop-stage [] (lookup′ l (held s)) _)
        (Sub.⊆-trans
          (drop-stage [] (lookup′ l (inflight s)) _)
          (drop-stage [] (lookup′ l (arrived s)) _))
    ... | no ne = Sub.⊆-refl

    -- The exact Boolean identity test used by retirement.
    same-id : Req → Req → Bool
    same-id r q = rid r ≡ᵇ rid q

    -- Choose equality evidence without abstracting occurrences of the decision procedure.
    compare-peer : ∀ {A : Set} x y → (x ≡ y → A) → (x ≢ y → A) → A
    compare-peer x y same other with x ≟ᵖ y
    ... | yes eq = same eq
    ... | no neq = other neq

    -- The complement of ID equality is sufficient to keep a live entry.
    keep-id : ∀ {r q} → rid r ≢ rid q → T (not (same-id r q))
    keep-id {r} {q} ne with same-id r q in eq
    ... | true = ⊥-elim (ne (ℕₚ.≡ᵇ⇒≡ (rid r) (rid q) (subst T (sym eq) tt)))
    ... | false = tt

    -- The identity test succeeds on a request itself.
    same-id-refl : ∀ r → same-id r r ≡ true
    same-id-refl r with same-id r r in eq
    ... | true = refl
    ... | false = ⊥-elim (subst T eq (ℕₚ.≡⇒≡ᵇ (rid r) (rid r) refl))

    -- Equal IDs in one unique ledger identify the very same request.
    unique-request : ∀ {rs r q} → Unique (map rid rs) →
      r ∈ rs → q ∈ rs → rid r ≡ rid q → r ≡ q
    unique-request (h ∷ u) (here refl) (here refl) _ = refl
    unique-request (h ∷ u) (here refl) (there loc) eq =
      ⊥-elim (All.lookup h (Mem.∈-map⁺ rid loc) eq)
    unique-request (h ∷ u) (there loc) (here refl) eq =
      ⊥-elim (All.lookup h (Mem.∈-map⁺ rid loc) (sym eq))
    unique-request (h ∷ u) (there r-mem) (there q-mem) eq = unique-request u r-mem q-mem eq

    -- A right-hand ledger member excludes the same ID from the left-hand list.
    unique-cross : ∀ {A : Set} (xs ys : List A) {x} →
      Unique (xs ++ ys) → x ∈ ys → x ∉ xs
    unique-cross [] ys u right ()
    unique-cross (y ∷ xs) ys (h ∷ u) right (here refl) =
      All.lookup h (Mem.∈-++⁺ʳ xs right) refl
    unique-cross (y ∷ xs) ys (h ∷ u) right (there left) = unique-cross xs ys u right left

    -- No live ID match means both detection and filtering leave the list intact.
    id-missing : ∀ r rs → rid r ∉ map rid rs →
      (any (same-id r) rs ≡ false) × (filterᵇ (not ∘ same-id r) rs ≡ rs) ×
      (filterᵇ (same-id r) rs ≡ [])
    id-missing r [] neq = refl , refl , refl
    id-missing r (q ∷ qs) neq with same-id r q in eq
    ... | true = ⊥-elim (neq (here (ℕₚ.≡ᵇ⇒≡ (rid r) (rid q) (subst T (sym eq) tt))))
    ... | false with id-missing r qs (neq ∘ there)
    ...   | p , q-eq , r-eq = p , cong (q ∷_) q-eq , r-eq

    -- Retirement of a live member selects exactly its one ledger entry.
    id-found : ∀ {r rs} → Unique (map rid rs) → r ∈ rs →
      (any (same-id r) rs ≡ true) × (filterᵇ (same-id r) rs ≡ r ∷ [])
    id-found {r} {q ∷ qs} (unique-head ∷ un) (here refl)
      rewrite same-id-refl r = refl , cong (r ∷_)
        (proj₂ (proj₂ (id-missing r qs (λ p → All.lookup unique-head p refl))))
    id-found {r} {q ∷ qs} (unique-head ∷ un) (there r-in-tail) with same-id r q in eq
    ... | true = ⊥-elim (All.lookup unique-head (Mem.∈-map⁺ rid r-in-tail)
      (sym (ℕₚ.≡ᵇ⇒≡ (rid r) (rid q) (subst T (sym eq) tt))))
    ... | false = id-found un r-in-tail

    -- Extract distinctness of a prefix of a distinct list.
    unique-prefix : ∀ {A : Set} (xs ys : List A) → Unique (xs ++ ys) → Unique xs
    unique-prefix [] ys u = []
    unique-prefix (x ∷ xs) ys (h ∷ u) =
      All.tabulate (λ m → All.lookup h (Mem.∈-++⁺ˡ m)) ∷ unique-prefix xs ys u

    -- View a reply's map effects independently of the EB and job indices.
    record Refund (l : Peer) (n : ℕ) (before after : PeerMap.Map Peer ℕ) : Set where
      constructor refunded
      field
        debit : value (after l) ≡ value (before l) ∸ n
        preserve-absent : before l ≡ nothing → after l ≡ nothing
        others : ∀ k → l ≢ k → after k ≡ before k
    open Refund

    -- The optional representation of a subtraction has the expected numeric value.
    subtraction-value : ∀ n old → value (subtractBalance n old) ≡ old ∸ n
    subtraction-value n old with old ∸ n
    ... | 0 = refl
    ... | suc rest = refl

    -- A stored balance is decremented only at the peer being refunded.
    tracked-refund : ∀ l n o → PeerMap.lookup l (requestedBytes o) ≡ just n →
      ∀ debitSize → Refund l debitSize (requestedBytes o) (refundBytes l debitSize o)
    tracked-refund l n o present charge₀ = refunded
      (trans (cong value at-l) (trans (subtraction-value charge₀ n)
        (cong (_∸ charge₀) (sym (cong value present)))))
      (λ e → ⊥-elim (absent≢present (trans (sym e) present)))
      (λ k ne → PeerMap.lookup-alter-other change l k _ ne)
      where
      -- Match the update used in the actual refund.
      change : Maybe ℕ → Maybe ℕ
      change previous = previous Maybe.>>= subtractBalance charge₀

      -- The present key is updated by the recorded subtraction.
      at-l : refundBytes l charge₀ o l ≡ subtractBalance charge₀ n
      at-l = trans (PeerMap.lookup-alter-same change l (requestedBytes o)) (cong change present)

    -- The absent refund preserves the optional map and the numeric zero.
    untracked-refund : ∀ l n m → m l ≡ nothing → Refund l n m m
    untracked-refund l n m missing = refunded
      (trans (cong value missing)
        (trans (sym (ℕₚ.0∸n≡0 n)) (cong (_∸ n) (sym (cong value missing)))))
      (λ e → e) (λ _ _ → refl)

    -- The body refund obeys the common debit specification.
    body-refund : ∀ l q n o → Refund l n (requestedBytes o) (requestedBytes (refundEbRequest l q n o))
    body-refund l q n o with requestedBytes o l in eq
    ... | nothing = untracked-refund l n _ eq
    ... | just old = tracked-refund l old o eq n

    -- The transaction refund obeys the common debit specification.
    tx-refund : ∀ l n o → Refund l n (requestedBytes o) (requestedBytes (refundTxRequest l n o))
    tx-refund l n o with requestedBytes o l in eq
    ... | nothing = untracked-refund l n _ eq
    ... | just old = tracked-refund l old o eq n

    -- The waiting list at the replying key loses precisely its arrived head.
    retire-waiting-same : ∀ s l r rs o →
      lookup′ l (arrived s) ≡ r ∷ rs →
      waiting l s ≡ r ∷ waiting l (retire l r rs o s)
    retire-waiting-same s l r rs o he rewrite he | fifo-insert-same l rs (arrived s) = refl

    -- Retirement preserves the waiting list at every distinct key.
    retire-waiting-other : ∀ s l k r rs o → l ≢ k →
      waiting k (retire l r rs o s) ≡ waiting k s
    retire-waiting-other s l k r rs o ne rewrite fifo-insert-other l k rs (arrived s) ne = refl

    -- Retirement only discards a scheduler token.
    retire-waiting-sub : ∀ s l r rs o →
      lookup′ l (arrived s) ≡ r ∷ rs →
      ∀ k → waiting k (retire l r rs o s) Sub.⊆ waiting k s
    retire-waiting-sub s l r rs o he k =
      compare-peer l k
        (λ { refl → subst (waiting l (retire l r rs o s) Sub.⊆_)
          (sym (retire-waiting-same s l r rs o he)) (Sub._∷ʳ_ r Sub.⊆-refl) })
        (λ ne → Sub.⊆-reflexive (retire-waiting-other s l k r rs o ne))

    -- Read the token being retired from the flattened waiting list.
    reply-token : ∀ {s l r rs} → Invariant s → lookup′ l (arrived s) ≡ r ∷ rs → Token s l r
    reply-token {s} {l} {r} {rs} inv he =
      All.lookup (tokens inv l) (subst (r ∈_)
        (sym (retire-waiting-same s l r rs (out s) he)) (here refl))

    -- Both active and cancelled scheduler tokens refer to the global ledger.
    token-ledger : ∀ {s k q} → Token s k q → q ∈ live s ++ released s
    token-ledger (_ , _ , inj₁ active) = Mem.∈-++⁺ˡ active
    token-ledger {s} (_ , _ , inj₂ (_ , done)) = Mem.∈-++⁺ʳ (live s) done

    -- Any surviving token has an ID different from the one being retired.
    retire-different : ∀ {s l r rs o} → (inv : Invariant s) →
      (he : lookup′ l (arrived s) ≡ r ∷ rs) → ∀ k {q} →
      q ∈ waiting k (retire l r rs o s) → Token s k q → rid r ≢ rid q
    retire-different {s} {l} {r} {rs} {o} inv he k {q} mem tok eq =
      compare-peer l k
        (λ { refl → Unique.Unique[x∷xs]⇒x∉xs
          (subst (Unique ∘ map rid) (retire-waiting-same s l r rs o he) (waiting-ids inv l))
          (subst (_∈ map rid (waiting l (retire l r rs o s))) (sym eq) (Mem.∈-map⁺ rid mem)) })
        (λ ne → ne (trans (proj₁ (reply-token inv he))
          (trans (cong owner (unique-request (distinct (serials (accounting inv)))
            (token-ledger {s = s} {k = l} {q = r} (reply-token inv he))
            (token-ledger {s = s} {k = k} {q = q} tok) eq)) (sym (proj₁ tok)))))

    -- The ledger's live list after deleting the replying ID.
    surviving : Req → St → List Req
    surviving r s = filterᵇ (not ∘ same-id r) (live s)

    -- The old live list is its filtered tail plus the unique retired request.
    live-partition : ∀ {s r} → Invariant s → r ∈ live s → live s ↭ r ∷ surviving r s
    live-partition {s} {r} inv member =
      ↭trans (partition-permute (same-id r) (live s))
        (↭trans (↭-reflexive (cong (surviving r s ++_) found))
          (↭trans (Perm.shift r (surviving r s) [])
            (↭-reflexive (cong (r ∷_) (Listₚ.++-identityʳ (surviving r s))))))
      where
      -- The retired ID occurs exactly once in the live list.
      found : filterᵇ (same-id r) (live s) ≡ r ∷ []
      found = proj₂ (id-found live-unique member)
        where
        -- Global distinctness implies distinctness of the live prefix.
        live-unique : Unique (map rid (live s))
        live-unique = unique-prefix (map rid (live s)) (map rid (released s))
          (subst Unique (Listₚ.map-++ rid (live s) (released s)) (distinct (serials (accounting inv))))

    -- A live member accounts for its exact contribution before retirement.
    live-charge : ∀ {s l r} → Invariant s → l ≡ owner r → r ∈ live s →
      value (requestedBytes (out s) l) ≡ charge r + chargesOf l (surviving r s)
    live-charge {s} {l} {r} inv own member =
      trans (charges (accounting inv) l)
        (trans (charges-permute l (live-partition inv member))
          (cong (_+ chargesOf l (surviving r s)) at-owner))
      where
      -- The selected token belongs to this lifetime by the waiting invariant.
      at-owner : contribution l r ≡ charge r
      at-owner with l ≟ᵖ owner r
      ... | yes _ = refl
      ... | no ne = ⊥-elim (ne own)

    -- An already released request cannot select a live entry with the same ID.
    released-id-missing : ∀ {s r} → Invariant s → r ∈ released s → rid r ∉ map rid (live s)
    released-id-missing {s} {r} inv done = unique-cross (map rid (live s)) (map rid (released s))
      (subst Unique (Listₚ.map-++ rid (live s) (released s)) (distinct (serials (accounting inv))))
      (Mem.∈-map⁺ rid done)

    -- At the refund key an absent entry remains absent, and other keys are unchanged.
    refund-absent : ∀ {s l n m} → Invariant s →
      Refund l n (requestedBytes (out s)) m →
      ∀ k → k ∉ registry s → m k ≡ nothing
    refund-absent {s} {l} inv ref k unreg with l ≟ᵖ k
    ... | yes refl = preserve-absent ref (absent (accounting inv) l unreg)
    ... | no ne = trans (others ref k ne) (absent (accounting inv) k unreg)

    -- No key's balance grows during a refund.
    refund-capped : ∀ {s l n m} → Invariant s →
      Refund l n (requestedBytes (out s)) m → ∀ k → value (m k) ≤ cap k
    refund-capped {s} {l} {n} {m} inv ref k with l ≟ᵖ k
    ... | yes refl = subst (_≤ cap l) (sym (debit ref))
      (ℕₚ.≤-trans (ℕₚ.m∸n≤m (value (requestedBytes (out s) l)) n) (capped (accounting inv) l))
    ... | no ne = subst (_≤ cap k) (sym (cong value (others ref k ne))) (capped (accounting inv) k)

    -- Moving a request to the released ledger preserves conservation and issued IDs.
    retire-book : ∀ {s l r rs o} → Invariant s → Token s l r →
      Refund l (charge r) (requestedBytes (out s)) (requestedBytes o) →
      Book (requestedBytes o) (registry s) (live (retire l r rs o s))
        (released (retire l r rs o s)) (nextId s)
    retire-book {s} {l} {r} {rs} {o} inv (own , _ , inj₁ member) ref
      with id-found (unique-prefix (map rid (live s)) (map rid (released s))
        (subst Unique (Listₚ.map-++ rid (live s) (released s)) (distinct (serials (accounting inv))))) member
    ... | found , _ rewrite found =
      book sums (refund-absent inv ref) (refund-capped inv ref)
        (ids-permute (↭trans (Perm.++⁺ʳ (released s) (live-partition inv member))
          (↭-sym (Perm.shift r (surviving r s) (released s)))) (serials (accounting inv)))
      where
      -- Only the matching lifetime loses the retired contribution.
      sums : ∀ k → value (requestedBytes o k) ≡ chargesOf k (surviving r s)
      sums k with l ≟ᵖ k
      ... | yes refl = trans (debit ref)
        (trans (cong (_∸ charge r) (live-charge inv own member))
          (ℕₚ.m+n∸m≡n (charge r) (chargesOf l (surviving r s))))
      ... | no ne = trans (cong value (others ref k ne))
        (trans (charges (accounting inv) k)
          (trans (charges-permute k (live-partition inv member)) harmless))
        where
        -- The retiring request has a different owner from this key.
        harmless : contribution k r + chargesOf k (surviving r s) ≡ chargesOf k (surviving r s)
        harmless with k ≟ᵖ owner r
        ... | yes eq = ⊥-elim (ne (trans own (sym eq)))
        ... | no _ = refl
    retire-book {s} {l} {r} {rs} {o} inv (own , _ , inj₂ (unreg , done)) ref
      with id-missing r (live s) (released-id-missing inv done)
    ... | no-match , no-deletion , _ rewrite no-match | no-deletion =
      book sums (refund-absent inv ref) (refund-capped inv ref) (serials (accounting inv))
      where
      -- Cancellation already removed the late token's whole balance.
      missing : requestedBytes (out s) l ≡ nothing
      missing = absent (accounting inv) l unreg

      -- The late reply leaves the charge sums unchanged.
      sums : ∀ k → value (requestedBytes o k) ≡ chargesOf k (live s)
      sums k with l ≟ᵖ k
      ... | yes refl = trans (cong value (preserve-absent ref missing))
        (trans (sym (cong value missing)) (charges (accounting inv) l))
      ... | no ne = trans (cong value (others ref k ne)) (charges (accounting inv) k)

    -- Retirement preserves the accounting book and the correspondence of surviving tokens.
    retire-preserves : ∀ {s l r rs o} → Invariant s →
      (lookup′ l (arrived s) ≡ r ∷ rs) →
      Refund l (charge r) (requestedBytes (out s)) (requestedBytes o) →
      Invariant (retire l r rs o s)
    retire-preserves {s} {l} {r} {rs} {o} inv he ref =
      advance-waiting inv (retire-book {l = l} {r = r} {rs = rs} {o = o} inv (reply-token inv he) ref)
        (seen-registry inv) (λ p → p) (retire-waiting-sub s l r rs o he) still-token
      where
      -- An old released token remains released whether this reply added a new one or not.
      release-inclusion : ∀ {q} → q ∈ released s → q ∈ released (retire l r rs o s)
      release-inclusion mem with any (same-id r) (live s)
      ... | true = there mem
      ... | false = mem

      -- A surviving active token has a different ID from the removed head.
      still-token : ∀ k {q} → q ∈ waiting k (retire l r rs o s) → Token s k q → Token (retire l r rs o s) k q
      still-token k {q} mem tkn@(own , shape , inj₁ active) = own , shape , inj₁
        (filter-in (not ∘ same-id r) active (keep-id {r = r} {q = q} (retire-different {l = l} {o = o} inv he k mem tkn)))
      still-token k mem (own , shape , inj₂ (unreg , done)) = own , shape , inj₂ (unreg , release-inclusion done)

    -- A size mismatch only marks failure after body processing.
    finish-preserves : ∀ {s l r} → Invariant s → Invariant (finishBody l r s)
    finish-preserves {s} {l} {r} inv with bodySize (pt r) ≡ᵇ charge r
    ... | true = inv
    ... | false = unchanged inv refl refl refl refl refl refl (λ _ → refl)

    -- Accepting or rejecting a body after the refund preserves the invariant.
    disposition-preserves : ∀ {s l r ok} → Invariant s → Invariant (bodyDisposition l r ok s)
    disposition-preserves {s} {l} {r} {false} inv =
      unchanged inv refl refl refl refl refl refl (λ _ → refl)
    disposition-preserves {s} {l} {r} {true} inv with PointMap.lookup (pt r) (ebState (out s))
    ... | just noBody = unchanged inv refl refl refl refl refl refl (λ _ → refl)
    ... | just (bodyAcquired _) = finish-preserves {l = l} {r = r} inv
    ... | nothing = finish-preserves {l = l} {r = r} inv

    -- A body processing step checks the token before retiring its declared charge.
    body-preserves : ∀ {s t l p ok} → Invariant s →
      step s (processBody l p ok) ≡ just t → Invariant t
    body-preserves {s} {t} {l} {p} {ok} inv eq with lookup′ l (arrived s) in he
    ... | [] = ⊥-elim (absent≢present eq)
    ... | r ∷ rs with kind r in shape
    ...   | txs _ _ = ⊥-elim (absent≢present eq)
    ...   | Req₀.body q size bound =
      subst Invariant (enabled
        (does (p ≟ᴾ q) ∧ wellFormed q ∧ (if ok then bodySize q ≤ᵇ bound else not (bodySize q ≤ᵇ bound))) eq)
        (disposition-preserves {l = l} {r = r} {ok = ok}
          (retire-preserves {l = l} {o = refundEbRequest l q size (out s)} inv he
          (subst (λ n → Refund l n (requestedBytes (out s)) (requestedBytes (refundEbRequest l q size (out s))))
            (sym (trans (proj₁ (proj₂ (reply-token inv he))) (cong amount shape)))
            (body-refund l q size (out s)))))

    -- A transaction reply retires the recorded charge before handling the write or failure.
    txs-preserves : ∀ {s t l p ok} → Invariant s →
      step s (processTxs l p ok) ≡ just t → Invariant t
    txs-preserves {s} {t} {l} {p} {ok} inv eq with lookup′ l (arrived s) in he
    ... | [] = ⊥-elim (absent≢present eq)
    ... | r ∷ rs with kind r
    ...   | Req₀.body _ _ _ = ⊥-elim (absent≢present eq)
    ...   | txs q jobs = subst Invariant (enabled
        (does (p ≟ᴾ q) ∧ (ok ∨ hasPendingJob q jobs (refundTxRequest l (charge r) (out s)))) eq)
        (choose-invariant ok
          (unchanged retired refl refl refl refl refl refl (λ _ → refl))
          (unchanged retired refl refl refl refl refl refl (λ _ → refl)))
      where
      -- Both accepted writes and commitment failures have already refunded.
      retired : Invariant (retire l r rs (refundTxRequest l (charge r) (out s)) s)
      retired = retire-preserves inv he (tx-refund l (charge r) (out s))

    -- The bracket exit leaves the client marker and its three local FIFO tables alone.
    exit-client-fields : ∀ l s →
      (clientUp (exitBracket l s) ≡ clientUp s) ×
      (arrived (exitBracket l s) ≡ arrived s) ×
      (inflight (exitBracket l s) ≡ inflight s) ×
      (held (exitBracket l s) ≡ held s)
    exit-client-fields l s with holderCount l s
    ... | 0 = refl , refl , refl , refl
    ... | suc n with registered l s
    ...   | false = refl , refl , refl , refl
    ...   | true = refl , refl , refl , refl

    -- Failure leaves the exit's ledger in place and discards its local FIFO stages.
    fail-preserves : ∀ l {s} → Invariant s → Invariant
      (record (exitBracket l s)
        { clientUp = PeerMap.insert l false (clientUp s)
        ; held = PeerMap.delete l (held s)
        ; inflight = PeerMap.delete l (inflight s)
        ; arrived = PeerMap.delete l (arrived s)
        ; writing = PeerMap.delete l (writing s)
        ; written = PeerMap.delete l (written s)
        ; failing = PeerMap.delete l (failing s)
        })
    fail-preserves l {s} inv with exit-client-fields l s
    ... | clients , receive , flight , held-eq
      rewrite sym clients | sym receive | sym flight | sym held-eq =
      fifo-frame (exit-preserves l inv) refl refl refl refl refl
        (λ {k} → seen-insert {s = exitBracket l s} {l = k} l false) (λ k → fail-waiting (exitBracket l s) l k)

    -- The decision fold only iterates over existing registrations.
    assignAll-preserves : ∀ fc pick order peers {s} → (∀ {l} → l ∈ peers → l ∈ registry s) →
      Invariant s → Invariant (assignAll fc pick order peers s)

    -- Invert the successful action and prove preservation at its lock boundary.
    step-preserves-invariant : ∀ {s a t} →
      Invariant s → step s a ≡ just t → Invariant t
    step-preserves-invariant {s} {register l} inv eq with registered l s
    ... | true = subst Invariant (Maybeₚ.just-injective eq)
      (unchanged inv refl refl refl refl refl refl (λ _ → refl))
    ... | false with clientUp s l in client-eq
    ...   | just _ = ⊥-elim (absent≢present eq)
    ...   | nothing = subst Invariant (Maybeₚ.just-injective eq)
      (unchanged (register-new l inv client-eq) refl refl refl refl refl refl (λ _ → refl))
    step-preserves-invariant {s} {release l} inv eq =
      subst Invariant (enabled (registered l s ∧ (0 <ᵇ holderCount l s)) eq) (exit-preserves l inv)
    step-preserves-invariant {s} {exitLater l} inv eq =
      subst Invariant (enabled (not (registered l s) ∧ (0 <ᵇ holderCount l s)) eq) (exit-preserves l inv)
    step-preserves-invariant {s} {stopClient l} inv eq =
      subst Invariant (enabled (running l s ∧ not (nonEmpty (lookup′ l (held s))) ∧ not (mustFail l s)) eq)
        (fifo-frame inv refl refl refl refl refl (λ {k} → seen-insert {s = s} {l = k} l false) (stop-waiting s l))
    step-preserves-invariant {s} {offer l p b o} inv eq =
      subst Invariant (enabled (PeerMap.member l (clientUp s)) eq)
        (unchanged inv refl refl refl refl refl refl (λ _ → refl))
    step-preserves-invariant {s} {focus p} inv eq with slotOf p <ᵇ prunedSlot (out s)
    ... | false = subst Invariant (Maybeₚ.just-injective eq)
      (unchanged inv refl refl refl refl refl refl (λ _ → refl))
    ... | true = subst Invariant (Maybeₚ.just-injective eq)
      (unchanged inv refl refl refl refl refl refl (λ _ → refl))
    step-preserves-invariant {s} {unfocus p} inv eq =
      subst Invariant (Maybeₚ.just-injective eq) (unchanged inv refl refl refl refl refl refl (λ _ → refl))
    step-preserves-invariant {s} {prune n} inv eq with pendingSweep s
    ... | nothing = subst Invariant (Maybeₚ.just-injective eq)
      (unchanged inv refl refl refl refl refl refl (λ _ → refl))
    ... | just _ = ⊥-elim (absent≢present eq)
    step-preserves-invariant {s} {sweepOffers} inv eq with pendingSweep s
    ... | nothing = ⊥-elim (absent≢present eq)
    ... | just n = subst Invariant (Maybeₚ.just-injective eq)
      (unchanged inv refl refl refl refl refl refl (λ _ → refl))
    step-preserves-invariant {s} {wake} inv eq =
      subst Invariant (enabled (ready s ∧ not (deciding s) ∧ not (nonEmpty (toPublish s)) ∧ not (nonEmpty (dropsToPublish s))) eq)
        (unchanged inv refl refl refl refl refl refl (λ _ → refl))
    step-preserves-invariant {s} {decide fc pick order} inv eq =
      subst Invariant (enabled (deciding s) eq)
        (assignAll-preserves fc pick order (registry s) (λ m → m)
          (unchanged inv refl refl refl refl refl refl (λ _ → refl)))
    step-preserves-invariant {s} {publish} inv eq =
      subst Invariant (enabled (nonEmpty (toPublish s) ∨ nonEmpty (dropsToPublish s)) eq)
        (unchanged inv refl refl refl refl refl refl (λ k → sym (publish-waiting s k)))
    step-preserves-invariant {s} {pop l} inv eq with running l s ∧ not (mustFail l s)
      | lookup′ l (held s) in held-eq | lookup′ l (queue s) in queue-eq
    ... | false | _ | _ = ⊥-elim (absent≢present eq)
    ... | true | _ ∷ _ | _ = ⊥-elim (absent≢present eq)
    ... | true | [] | [] = ⊥-elim (absent≢present eq)
    ... | true | [] | r ∷ rs = subst Invariant (Maybeₚ.just-injective eq)
      (unchanged inv refl refl refl refl refl refl (λ k → sym (pop-waiting s l r rs held-eq queue-eq k)))
    step-preserves-invariant {s} {send l} inv eq
      with running l s ∧ not (mustFail l s) ∧ (pipeUsage l s <ᵇ (1 ⊔ depth)) | lookup′ l (held s) in held-eq
    ... | false | _ = ⊥-elim (absent≢present eq)
    ... | true | [] = ⊥-elim (absent≢present eq)
    ... | true | _ ∷ _ ∷ _ = ⊥-elim (absent≢present eq)
    ... | true | r ∷ [] = subst Invariant (Maybeₚ.just-injective eq)
      (unchanged inv refl refl refl refl refl refl (λ k → sym (send-waiting s l r held-eq k)))
    step-preserves-invariant {s} {reply l} inv eq
      with running l s ∧ not (mustFail l s) ∧ not (busy l s) | lookup′ l (inflight s) in flight-eq
    ... | false | _ = ⊥-elim (absent≢present eq)
    ... | true | [] = ⊥-elim (absent≢present eq)
    ... | true | r ∷ rs = subst Invariant (Maybeₚ.just-injective eq)
      (unchanged inv refl refl refl refl refl refl (λ k → sym (reply-waiting s l r rs flight-eq k)))
    step-preserves-invariant {s} {processBody l p ok} inv eq = body-preserves {l = l} {p} {ok} inv eq
    step-preserves-invariant {s} {processTxs l p ok} inv eq = txs-preserves {l = l} {p} {ok} inv eq
    step-preserves-invariant {s} {fail l} inv eq =
      subst Invariant (enabled (running l s ∨ busy l s ∨ mustFail l s) eq)
        (fail-preserves l inv)
    step-preserves-invariant {s} {writeDone l p} inv eq with lookup′ l (writing s)
    ... | [] = ⊥-elim (absent≢present eq)
    ... | r ∷ _ = subst Invariant (enabled (does (p ≟ᴾ pt r)) eq)
      (unchanged inv refl refl refl refl refl refl (λ _ → refl))
    step-preserves-invariant {s} {writeDoneWithJobs l p jobs} inv eq with lookup′ l (writing s)
    ... | [] = ⊥-elim (absent≢present eq)
    ... | r ∷ _ = subst Invariant (enabled (isBodyAt p r ∧ nonEmpty jobs ∧ validPool jobs) eq)
      (unchanged inv refl refl refl refl refl refl (λ _ → refl))
    step-preserves-invariant {s} {settleBody l p} inv eq with PeerMap.lookup l (written s)
    ... | nothing = ⊥-elim (absent≢present eq)
    ... | just (r , jobs) = subst Invariant (enabled (isBodyAt p r ∧ needsBody p s) eq)
      (finish-preserves {l = l} {r = r} (unchanged inv refl refl refl refl refl refl (λ _ → refl)))
    step-preserves-invariant {s} {settleExtra l p} inv eq with PeerMap.lookup l (written s)
    ... | nothing = ⊥-elim (absent≢present eq)
    ... | just (r , jobs) = subst Invariant (enabled (isBodyAt p r ∧ not (needsBody p s)) eq)
      (finish-preserves {l = l} {r = r} (unchanged inv refl refl refl refl refl refl (λ _ → refl)))
    step-preserves-invariant {s} {settleTxs l p} inv eq with Maybe.map (λ entry → kind (proj₁ entry)) (PeerMap.lookup l (written s))
    ... | nothing = ⊥-elim (absent≢present eq)
    ... | just (Req₀.body _ _ _) = ⊥-elim (absent≢present eq)
    ... | just (txs q jobs) = subst Invariant (enabled (does (p ≟ᴾ q)) eq)
      (unchanged inv refl refl refl refl refl refl (λ _ → refl))

    -- Describe a decision's byte increase and preserve its budget at the selected key.
    record Assignment (l : Peer) (before after : PeerMap.Map Peer ℕ) (rs : List Req₀) : Set where
      constructor assignment
      field
        increased : value (after l) ≡ sum (map amount rs) + value (before l)
        fits : value (before l) ≤ cap l → value (after l) ≤ cap l
        other-balances : ∀ k → l ≢ k → after k ≡ before k
    open Assignment

    -- Skips and empty walks leave the balances unchanged.
    skip-assignment : ∀ {l m} → Assignment l m m []
    skip-assignment = assignment refl (λ le → le) (λ _ _ → refl)

    -- A successful insertion increases the optional balance by its exact charge.
    insert-charge : ∀ l n m → value (PeerMap.insertWith _+_ l n m l) ≡ n + value (m l)
    insert-charge l n m rewrite PeerMap.lookup-insertWith-same _+_ l n m with m l
    ... | nothing = sym (ℕₚ.+-identityʳ n)
    ... | just _ = refl

    -- A fitted request charges its declared amount at one key.
    single-assignment : ∀ l r o → balance l o + amount r ≤ cap l →
      Assignment l (requestedBytes o) (PeerMap.insertWith _+_ l (amount r) (requestedBytes o)) (r ∷ [])
    single-assignment l r o lim = assignment
      (trans insert-eq (cong (_+ value (requestedBytes o l)) (sym (ℕₚ.+-identityʳ (amount r)))))
      (λ _ → subst (_≤ cap l) (sym insert-eq)
        (subst (_≤ cap l) (trans (cong (_+ amount r) (balance-value l o)) (ℕₚ.+-comm (value (requestedBytes o l)) (amount r))) lim))
      (λ k ne → PeerMap.lookup-insertWith-other _+_ l k (amount r) (requestedBytes o) ne)
      where
      -- Compare directly with the old optional balance.
      insert-eq : value (PeerMap.insertWith _+_ l (amount r) (requestedBytes o) l) ≡
        amount r + value (requestedBytes o l)
      insert-eq = insert-charge l (amount r) (requestedBytes o)

    -- A negative strict comparison gives the precise permitted cap inequality.
    within-cap : ∀ max total → (max <ᵇ total) ≡ false → total ≤ max
    within-cap max total eq = ℕₚ.≮⇒≥ (λ lt → subst T eq (ℕₚ.<⇒<ᵇ lt))

    -- The fitting prefix stays within the remaining budget.
    fitting-bound : ∀ max old jobs → old ≤ max →
      old + sum (map (bytes ∘ proj₂) (proj₁ (pickFitting max old jobs))) ≤ max
    fitting-bound max old [] le rewrite ℕₚ.+-identityʳ old = le
    fitting-bound max old (j ∷ js) le with max <ᵇ (old + bytes (proj₂ j)) in cmp
    ... | true rewrite ℕₚ.+-identityʳ old = le
    ... | false with pickFitting max (old + bytes (proj₂ j)) js in picked
    ...   | selected , why = subst (_≤ max) (ℕₚ.+-assoc old (bytes (proj₂ j)) _)
        (subst (λ pool → (old + bytes (proj₂ j)) + sum (map (bytes ∘ proj₂) (proj₁ pool)) ≤ max)
          picked (fitting-bound max (old + bytes (proj₂ j)) js
            (within-cap max (old + bytes (proj₂ j)) cmp)))

    -- Summing declared job bytes is invariant under reversing the batch accumulator.
    reverse-job-bytes : ∀ jobs →
      sum (map (bytes ∘ proj₂) (Data.List.reverse jobs)) ≡ sum (map (bytes ∘ proj₂) jobs)
    reverse-job-bytes [] = refl
    reverse-job-bytes (j ∷ js)
      rewrite Listₚ.reverse-++ (j ∷ []) js
        | Listₚ.map-++ (bytes ∘ proj₂) (Data.List.reverse js) (j ∷ [])
        | Data.Nat.ListAction.Properties.sum-++ (map (bytes ∘ proj₂) (Data.List.reverse js)) (bytes (proj₂ j) ∷ [])
        | reverse-job-bytes js | ℕₚ.+-identityʳ (bytes (proj₂ j)) =
      ℕₚ.+-comm (sum (map (bytes ∘ proj₂) js)) (bytes (proj₂ j))

    -- Extending or flushing a batch accounts for every picked byte exactly once.
    batch-bytes : ∀ limit p seed acc cur rest →
      sum (map amount (batchTxsFrom limit p seed acc cur rest)) ≡
      (bytes (proj₂ seed) + sum (map (bytes ∘ proj₂) acc)) + sum (map (bytes ∘ proj₂) rest)
    batch-bytes limit p seed acc cur [] rewrite reverse-job-bytes acc = refl
    batch-bytes limit p seed acc cur (j ∷ js) with limit <ᵇ (cur + bytes (proj₂ j))
    ... | true rewrite reverse-job-bytes acc | batch-bytes limit p j [] (bytes (proj₂ j)) js
      | ℕₚ.+-identityʳ (bytes (proj₂ j)) = refl
    ... | false = trans (batch-bytes limit p seed (j ∷ acc) (cur + c) js)
      (trans (cong (_+ d) (cong (a +_) (ℕₚ.+-comm c b)))
        (trans (cong (_+ d) (sym (ℕₚ.+-assoc a b c))) (ℕₚ.+-assoc (a + b) c d)))
      where
      -- Individual seed bytes.
      a = bytes (proj₂ seed)
      -- Bytes already buffered after the seed.
      b = sum (map (bytes ∘ proj₂) acc)
      -- Bytes of the next picked job.
      c = bytes (proj₂ j)
      -- Bytes of the remaining pick.
      d = sum (map (bytes ∘ proj₂) js)

    -- The emitted batch charges sum to the original fitting pick.
    request-bytes : ∀ limit p jobs →
      sum (map amount (requestTxs limit p jobs)) ≡ sum (map (bytes ∘ proj₂) jobs)
    request-bytes limit p [] = refl
    request-bytes limit p (j ∷ js) = trans (batch-bytes limit p j [] (bytes (proj₂ j)) js)
      (cong (_+ sum (map (bytes ∘ proj₂) js)) (ℕₚ.+-identityʳ (bytes (proj₂ j))))

    -- The closure primitive makes exactly the charge of the emitted batches.
    closure-assignment : ∀ l p jobs o →
      (balance l o ≤ cap l → balance l o + sum (map (bytes ∘ proj₂) jobs) ≤ cap l) →
      Assignment l (requestedBytes o) (requestedBytes (assignClosure l p jobs o))
        (requestTxs maxRequestBytes p jobs)
    closure-assignment l p [] o lim = skip-assignment
    closure-assignment l p jobs@(j ∷ js) o lim = assignment
      (trans (insert-charge l _ _) (cong (_+ value (requestedBytes o l)) (sym (request-bytes maxRequestBytes p jobs))))
      (λ le → fits (single-assignment l (txs p jobs) o (lim
        (subst (_≤ cap l) (sym (balance-value l o)) le))) le)
      (λ k ne → PeerMap.lookup-insertWith-other _+_ l k _ _ ne)

    -- Sequential charging composes exact gains and preserves the cap at both steps.
    combine-assignment : ∀ {l a b c rs ss} → Assignment l a b rs → Assignment l b c ss →
      Assignment l a c (rs ++ ss)
    combine-assignment {l} {a} {b} {c} {rs} {ss} p q = assignment
      balance-increase (fits q ∘ fits p) (λ k ne → trans (other-balances q k ne) (other-balances p k ne))
      where
      -- Addition commutes with the order in which the two request lists were charged.
      balance-increase : value (c l) ≡ sum (map amount (rs ++ ss)) + value (a l)
      balance-increase rewrite Listₚ.map-++ amount rs ss
        | Data.Nat.ListAction.Properties.sum-++ (map amount rs) (map amount ss) =
        trans (increased q)
          (trans (cong (sum (map amount ss) +_) (increased p))
            (trans (sym (ℕₚ.+-assoc (sum (map amount ss)) (sum (map amount rs)) _))
              (cong (_+ value (a l)) (ℕₚ.+-comm (sum (map amount ss)) (sum (map amount rs))))))

    -- Eligibility resolves choice arguments against the currently pending job pool.
    eligible-jobs : Peer → Point → JobPool → Outstanding → JobPool
    eligible-jobs l p jobs o = filterᵇ
      (λ entry → not (any (λ i → does (proj₁ entry Nat.≟ i)) heldIds)) jobs
      where
      -- Previously picked jobs for this lifetime and point are ineligible.
      heldIds = maybe′ (PointMap.findWithDefault [] p) [] (PeerMap.lookup l (requestedJobsPerPeer o))

    -- The fitting input resolves user ordering against the current eligible pool.
    ordered-jobs : (Point → JobPool → JobPool) → Peer → Point → JobPool → Outstanding → JobPool
    ordered-jobs pick l p jobs o = orderJobs (pick p eligible ++ eligible) eligible
      where
      -- Keep precisely the jobs that this lifetime can still request.
      eligible = eligible-jobs l p jobs o

    -- A classified offer is either a skip, a fitting body or a fitting closure prefix.
    classify-assignment : ∀ l os fc pick initial₀ entry rest o →
      let c = classify l os fc pick initial₀ entry rest o
      in Assignment l (requestedBytes o) (requestedBytes (offer-state c)) (offer-request c)
    classify-assignment l os fc pick initial₀ (p , bound , offered) rest o
      with focused o p
    ... | false = skip-assignment
    ... | true with PointMap.lookup p (ebState o) | offered
    ...   | nothing | _ = skip-assignment
    ...   | just noBody | closure = skip-assignment
    ...   | just (bodyAcquired jobs) | Offered.body size = skip-assignment
    classify-assignment l os fc pick initial₀ (p , bound , offered) rest o
      | true | just noBody | Offered.body size with
      any (λ k → does (l ≟ᵖ k)) (PointMap.findWithDefault [] p (requestedEbPeers o))
    ...   | true = skip-assignment
    ...   | false with bound
    ...     | just n with cap l <ᵇ (balance l o + size) in cmp
    ...       | true = skip-assignment
    ...       | false = single-assignment l (Req₀.body p size n) o
          (within-cap (cap l) (balance l o + size) cmp)
    classify-assignment l os fc pick initial₀ (p , bound , offered) rest o
      | true | just noBody | Offered.body size | false | nothing with fc p
    ...       | nothing = skip-assignment
    ...       | just n with cap l <ᵇ (balance l o + size) in cmp
    ...         | true = skip-assignment
    ...         | false = single-assignment l (Req₀.body p size n) o
          (within-cap (cap l) (balance l o + size) cmp)
    classify-assignment l os fc pick initial₀ (p , bound , offered) rest o
      | true | just noBody | bodyAndClosure size with
      any (λ k → does (l ≟ᵖ k)) (PointMap.findWithDefault [] p (requestedEbPeers o))
    ...   | true = skip-assignment
    ...   | false with bound
    ...     | just n with cap l <ᵇ (balance l o + size) in cmp
    ...       | true = skip-assignment
    ...       | false = single-assignment l (Req₀.body p size n) o
          (within-cap (cap l) (balance l o + size) cmp)
    classify-assignment l os fc pick initial₀ (p , bound , offered) rest o
      | true | just noBody | bodyAndClosure size | false | nothing with fc p
    ...       | nothing = skip-assignment
    ...       | just n with cap l <ᵇ (balance l o + size) in cmp
    ...         | true = skip-assignment
    ...         | false = single-assignment l (Req₀.body p size n) o
          (within-cap (cap l) (balance l o + size) cmp)
    classify-assignment l os fc pick initial₀ (p , bound , offered) rest o
      | true | just (bodyAcquired jobs) | closure with
      pickFitting (cap l) (balance l o) (ordered-jobs pick l p jobs o) in picked
    ...   | selected , why with pick-stop-cases why | selected
    ...     | inj₁ refl | [] = skip-assignment
    ...     | inj₁ refl | j ∷ js = closure-assignment l p (j ∷ js) o
        (λ le → subst (λ result → balance l o + sum (map (bytes ∘ proj₂) (proj₁ result)) ≤ cap l)
          picked (fitting-bound (cap l) (balance l o) (ordered-jobs pick l p jobs o) le))
    ...     | inj₂ refl | [] = skip-assignment
    ...     | inj₂ refl | j ∷ js = closure-assignment l p (j ∷ js) o
        (λ le → subst (λ result → balance l o + sum (map (bytes ∘ proj₂) (proj₁ result)) ≤ cap l)
          picked (fitting-bound (cap l) (balance l o) (ordered-jobs pick l p jobs o) le))
    classify-assignment l os fc pick initial₀ (p , bound , offered) rest o
      | true | just (bodyAcquired jobs) | bodyAndClosure size with
      pickFitting (cap l) (balance l o) (ordered-jobs pick l p jobs o) in picked
    ...   | selected , why with pick-stop-cases why | selected
    ...     | inj₁ refl | [] = skip-assignment
    ...     | inj₁ refl | j ∷ js = closure-assignment l p (j ∷ js) o
        (λ le → subst (λ result → balance l o + sum (map (bytes ∘ proj₂) (proj₁ result)) ≤ cap l)
          picked (fitting-bound (cap l) (balance l o) (ordered-jobs pick l p jobs o) le))
    ...     | inj₂ refl | [] = skip-assignment
    ...     | inj₂ refl | j ∷ js = closure-assignment l p (j ∷ js) o
        (λ le → subst (λ result → balance l o + sum (map (bytes ∘ proj₂) (proj₁ result)) ≤ cap l)
          picked (fitting-bound (cap l) (balance l o) (ordered-jobs pick l p jobs o) le))

    -- A classifier record is determined by its four record projections.
    offer-step-eta : ∀ x →
      offer-step (offer-state x) (offer-request x) (offer-drop x) (offer-stopped x) ≡ x
    offer-step-eta x = refl

    -- The offer walk preserves the cap and charges exactly the emitted request list.
    walk-assignment : ∀ l os fc pick initial₀ es o →
      Assignment l (requestedBytes o)
        (requestedBytes (proj₁ (walk l os fc pick initial₀ es o)))
        (proj₁ (proj₂ (walk l os fc pick initial₀ es o)))
    -- Apply the walk continuation to a classified record whose fields are exposed.
    walk-classified-assignment : ∀ l os fc pick initial₀ entry rest o next requested drop stopped →
      Assignment l (requestedBytes o) (requestedBytes next) requested →
      let result = walk-classified l os fc pick initial₀ entry rest o
            (offer-step next requested drop stopped)
      in Assignment l (requestedBytes o) (requestedBytes (proj₁ result)) (proj₁ (proj₂ result))
    walk-classified-assignment l os fc pick initial₀ entry rest o next requested drop true head-effect = head-effect
    walk-classified-assignment l os fc pick initial₀ entry rest o next requested drop false head-effect
      with walk l os fc pick initial₀ rest next | walk-assignment l os fc pick initial₀ rest next
    ... | final , reqs , drops | tail-effect =
      combine-assignment head-effect tail-effect

    walk-assignment l os fc pick initial₀ [] o = skip-assignment
    walk-assignment l os fc pick initial₀ (entry ∷ rest) o =
      subst (λ c → let result = walk-classified l os fc pick initial₀ entry rest o c in
        Assignment l (requestedBytes o) (requestedBytes (proj₁ result)) (proj₁ (proj₂ result)))
        (offer-step-eta current)
        (walk-classified-assignment l os fc pick initial₀ entry rest o
          (offer-state current) (offer-request current) (offer-drop current) (offer-stopped current)
          (classify-assignment l os fc pick initial₀ entry rest o))
      where
      -- This is the exact record input chosen by the machine before the continuation.
      current = classify l os fc pick initial₀ entry rest o

    -- A peer assignment has the composed effect of its actual offer walk.
    assign-peer-effect : ∀ l os fc pick o →
      Assignment l (requestedBytes o) (requestedBytes (proj₁ (assignPeer l os fc pick o)))
        (proj₁ (proj₂ (assignPeer l os fc pick o)))
    assign-peer-effect l os fc pick o = walk-assignment l os fc pick o os o

    -- Extend a prefix's ledger by fresh IDs, keeping all previously minted entries.
    resulting-ids : ∀ {s} l rs → Invariant s →
      Ids (nextId s + length rs) ((mint l (nextId s) rs ++ live s) ++ released s)
    resulting-ids {s} l rs inv =
      subst (Ids (nextId s + length rs)) (sym (Listₚ.++-assoc (mint l (nextId s) rs) (live s) (released s)))
        (mint-ids l (nextId s) rs (live s ++ released s) (serials (accounting inv)))

    -- Charging a registered lifetime creates the exact matching live entries.
    book-assignment : ∀ {s l next rs} → Invariant s → l ∈ registry s →
      Assignment l (requestedBytes (out s)) (requestedBytes next) rs →
      Book (requestedBytes next) (registry s) (mint l (nextId s) rs ++ live s) (released s) (nextId s + length rs)
    book-assignment {s} {l} {next} {rs} inv registered-l change =
      book charged no-stray still-capped (resulting-ids l rs inv)
      where
      -- The live list receives precisely the newly charged batch.
      fresh = mint l (nextId s) rs

      -- At l we add its mint's amount, while other keys keep their old sum.
      charged : ∀ k → value (requestedBytes next k) ≡ chargesOf k (fresh ++ live s)
      charged k rewrite charges-++ k fresh (live s) with l ≟ᵖ k
      ... | yes refl = trans (increased change)
        (cong₂ _+_ (sym (mint-charges l (nextId s) rs)) (charges (accounting inv) l))
      ... | no ne = trans (cong value (other-balances change k ne))
        (trans (charges (accounting inv) k) (sym (cong (_+ chargesOf k (live s)) (mint-charges-other l k (nextId s) rs ne))))

      -- An unregistered key cannot be the newly charged lifetime.
      no-stray : ∀ k → k ∉ registry s → requestedBytes next k ≡ nothing
      no-stray k unreg with l ≟ᵖ k
      ... | yes refl = ⊥-elim (unreg registered-l)
      ... | no ne = trans (other-balances change k ne) (absent (accounting inv) k unreg)

      -- The selected budget stays fitting and all other balances stay capped.
      still-capped : ∀ k → value (requestedBytes next k) ≤ cap k
      still-capped k with l ≟ᵖ k
      ... | yes refl = fits change (capped (accounting inv) l)
      ... | no ne = subst (_≤ cap k) (sym (cong value (other-balances change k ne))) (capped (accounting inv) k)

    -- A waiting token's ID is already below the next fresh ID.
    waiting-upper : ∀ {s k i} → Invariant s → i ∈ map rid (waiting k s) → i < nextId s
    waiting-upper {s} {k} inv mem with Mem.∈-map⁻ rid mem
    ... | r , waiting-mem , eq =
      below (serials (accounting inv)) (subst (_∈ map rid (live s ++ released s)) (sym eq)
        (Mem.∈-map⁺ rid (token-ledger {s = s} {k = k} (All.lookup (tokens inv k) waiting-mem))))

    -- Every mint ID is at or above the first fresh ID.
    mint-lower : ∀ l n rs {i} → i ∈ map rid (mint l n rs) → n ≤ i
    mint-lower l n [] ()
    mint-lower l n (r ∷ rs) mem rewrite mint-cons l n r rs with mem
    ... | here eq = ℕₚ.≤-reflexive (sym (trans eq (ghost-id l n r)))
    ... | there later = ℕₚ.≤-trans (ℕₚ.n≤1+n n) (mint-lower l (suc n) rs later)

    -- The disclosed state update mints and stages exactly the assignment's output.
    mint-state : St → Peer → Outstanding → List Req₀ → List (Point × Drop) → St
    mint-state s l next rs drops = record s
      { out = next
      ; toPublish = toPublish s ++ mint l (nextId s) rs
      ; dropsToPublish = dropsToPublish s ++ map (l ,_) drops
      ; live = mint l (nextId s) rs ++ live s
      ; nextId = nextId s + length rs
      }

    -- A mint appends a fresh, disjoint suffix to each affected waiting list.
    mint-preserves : ∀ {s l next rs} drops → Invariant s → l ∈ registry s →
      Assignment l (requestedBytes (out s)) (requestedBytes next) rs →
      Invariant (mint-state s l next rs drops)
    mint-preserves {s} {l} {next} {rs} drops inv reg effect = invariant
      (book-assignment {next = next} inv reg effect) (seen-registry inv) seen scheduled valid-ids
      where
      -- These requests belong to the single lifetime being charged.
      fresh = mint l (nextId s) rs

      -- The staged tokens will be visible at publication time.
      target = mint-state s l next rs drops

      -- Each waiting list extends by the filtered fresh suffix for its lifetime.
      waiting-growth : ∀ k → waiting k target ≡ waiting k s ++ filterᵇ (owned k) fresh
      waiting-growth k = waiting-append k s fresh

      -- Prove a filter implies the selected key is the actual owner.
      observed-owner : ∀ {k r} → T (owned k r) → k ≡ owner r
      observed-owner {k} {r} yes-owned with k ≟ᵖ owner r
      ... | yes eq = eq
      ... | no _ = ⊥-elim yes-owned

      -- A waiting list either retained a known token or received a known mint.
      seen : ∀ k → waiting k target ≢ [] → Seen target k
      seen k nonempty with waiting k s in wait-eq
      ... | r ∷ kept = seen-waiting inv k (λ eq → absent-list (trans (sym wait-eq) eq))
        where
        -- A cons stage is not empty.
        absent-list : r ∷ kept ≢ []
        absent-list ()
      ... | [] with filterᵇ (owned k) fresh in suffix
      ...   | [] = ⊥-elim (nonempty (trans (waiting-growth k) (trans (cong (_++ filterᵇ (owned k) fresh) wait-eq) suffix)))
      ...   | r ∷ more with filter-out (owned k) (subst (r ∈_) (sym suffix) (here refl))
      ...     | fresh-mem , is-owner =
        seen-registry inv (subst (_∈ registry s)
          (trans (proj₁ (All.lookup (mint-shape l (nextId s) rs) fresh-mem)) (sym (observed-owner {k} {r} is-owner))) reg)

      -- Old active tokens keep their request and old cancelled tokens stay cancelled.
      former : ∀ k {r} → Token s k r → Token target k r
      former k (own , shape , inj₁ old) = own , shape , inj₁ (Mem.∈-++⁺ʳ fresh old)
      former k (own , shape , inj₂ done) = own , shape , inj₂ done

      -- New tokens are live and use the declared sizes.
      new-token : ∀ k {r} → r ∈ filterᵇ (owned k) fresh → Token target k r
      new-token k {r} m with filter-out (owned k) m
      ... | orig , owned-r = observed-owner {k} {r} owned-r ,
        proj₂ (All.lookup (mint-shape l (nextId s) rs) orig) , inj₁ (Mem.∈-++⁺ˡ orig)

      -- Each retained scheduler token agrees with the new ledger.
      scheduled : ∀ k → All (Token target k) (waiting k target)
      scheduled k rewrite waiting-growth k =
        All.tabulate (λ m → case-member k (Mem.∈-++⁻ (waiting k s) m))
        where
        -- Decide whether to transport an old token or read one from the mint.
        case-member : ∀ k {r} → (r ∈ waiting k s) ⊎ (r ∈ filterᵇ (owned k) fresh) → Token target k r
        case-member k (inj₁ m) = former k (All.lookup (tokens inv k) m)
        case-member k (inj₂ m) = new-token k m

      -- Old waiting IDs cannot overlap the fresh suffix.
      disjoint-waiting : ∀ k i → i ∈ map rid (waiting k s) →
        i ∈ map rid (filterᵇ (owned k) fresh) → ⊥
      disjoint-waiting k i old newer with Mem.∈-map⁻ rid newer
      ... | r , loc , eq = ℕₚ.<⇒≱ (waiting-upper {k = k} inv old)
        (mint-lower l (nextId s) rs (subst (_∈ map rid fresh) (sym eq)
          (Mem.∈-map⁺ rid (proj₁ (filter-out (owned k) loc)))))

      -- The new part of a waiting list inherits uniqueness from the new ledger.
      mint-selected : ∀ k → filterᵇ (owned k) fresh Sub.⊆ fresh
      mint-selected k = filter-sub (owned k) fresh
        where
        -- Filtering retains a subsequence of the minted list.
        filter-sub : ∀ (f : Req → Bool) xs → filterᵇ f xs Sub.⊆ xs
        filter-sub f [] = Sub.[]
        filter-sub f (r ∷ xs) with f r
        ... | true = Sub._∷_ refl (filter-sub f xs)
        ... | false = Sub._∷ʳ_ r (filter-sub f xs)

      -- Concatenation preserves uniqueness across the two disjoint ID ranges.
      valid-ids : ∀ k → Unique (map rid (waiting k target))
      valid-ids k rewrite waiting-growth k | Listₚ.map-++ rid (waiting k s) (filterᵇ (owned k) fresh) =
        Unique.++⁺ (waiting-ids inv k)
          (unique-sub (Subₚ.map⁺ rid (mint-selected k))
            (unique-prefix (map rid fresh) (map rid (live s ++ released s))
              (subst Unique (Listₚ.map-++ rid fresh (live s ++ released s))
                (distinct (mint-ids l (nextId s) rs (live s ++ released s) (serials (accounting inv)))))))
          (λ {i} (old , new) → disjoint-waiting k i old new)

    assignAll-preserves fc pick order [] include inv = inv
    assignAll-preserves fc pick order (l ∷ ls) {s} include inv
      with assignPeer l (orderOffers (order l) (lookup′ l (offers s))) fc pick (out s)
      | assign-peer-effect l (orderOffers (order l) (lookup′ l (offers s))) fc pick (out s)
    ... | next , rs , drops | effect = assignAll-preserves fc pick order ls
      (include ∘ there) (mint-preserves drops inv (include (here refl)) effect)

    -- Read the strengthened invariant at the endpoint of any finite source run.
    run-invariant : ∀ {s w t} → Invariant s → Run s w t → Invariant t
    run-invariant inv stop = inv
    run-invariant inv (internal () _)
    run-invariant inv (visibleStep {a = a} eq tail) =
      run-invariant (step-preserves-invariant {a = a} inv eq) tail

    -- Reachable states inherit the invariant from the empty state.
    reachable : ∀ {w t} → Run s₀ w t → Invariant t
    reachable = run-invariant initial

  -- Every reachable lock boundary conserves the bytes for charged requests.
  conserved : ∀ {w t} → Run s₀ w t → Conserved t
  conserved {t = t} run =
    (λ l → trans (balance-value l (out t)) (charges (accounting (reachable run)) l)) ,
    absent (accounting (reachable run))

  -- A process trace reconstructs a conserving source run.
  conserved-trace : ∀ {w P} → Sys s₀ Traces.⟹∖√⟨ map event w ⟩ P →
    Σ[ t ∈ St ] (Run s₀ w t × Conserved t)
  conserved-trace {w} trace with run-elim {es = w} trace
  ... | t , run , _ = t , run , conserved run

  -- Each reachable balance stays within the lifetime's byte cap.
  bounded : ∀ {w t} → Run s₀ w t → ∀ l → balance l (out t) ≤ cap l
  bounded {t = t} run l = subst (_≤ cap l) (sym (balance-value l (out t)))
    (capped (accounting (reachable run)) l)

  -- A cap below the Word32 boundary bounds every reachable balance strictly below it.
  word32 : ∀ {w t} → (∀ l → cap l < 2 ^ 32) → Run s₀ w t → ∀ l → balance l (out t) < 2 ^ 32
  word32 small run l = ℕₚ.≤-<-trans (bounded run l) (small l)

  -- An issued ID appears exactly once in the live or released ledger.
  exactlyOnce : ∀ {w t} → Run s₀ w t →
    Unique (map rid (live t ++ released t)) ×
    (∀ i → i < nextId t → i ∈ map rid (live t ++ released t))
  exactlyOnce run = distinct (serials (accounting (reachable run))) ,
                    allocated (serials (accounting (reachable run)))

  -- Processing a late body reply leaves the whole balance map pointwise unchanged.
  late-reply-free : ∀ {w t t′ l P ok} → Run s₀ w t → l ∉ registry t →
    step t (processBody l P ok) ≡ just t′ →
    ∀ k → PeerMap.lookup k (requestedBytes (out t′)) ≡ PeerMap.lookup k (requestedBytes (out t))
  late-reply-free {t = t} {t′} {l} {P} {ok} run =
    late-reply-from-invariant {t} {t′} {l} {P} {ok} (conserved run)

  private
    -- Invert a successful transaction reply before either write or commitment failure.
    txs-refund-view : ∀ {s t l p ok} →
      step s (processTxs l p ok) ≡ just t →
      Σ[ r ∈ Req ] Σ[ rs ∈ List Req ]
        ((lookup′ l (arrived s) ≡ r ∷ rs) ×
         (requestedBytes (out t) ≡ requestedBytes (refundTxRequest l (charge r) (out s))) ×
         ReplyLedgers s t r)
    txs-refund-view {s} {t} {l} {p} {ok} eq with lookup′ l (arrived s)
    ... | [] = ⊥-elim (absent≢present eq)
    ... | r ∷ rs with kind r
    ...   | Req₀.body _ _ _ = ⊥-elim (absent≢present eq)
    ...   | txs q jobs =
      r , rs , refl , account-fields ok (enabled (does (p ≟ᴾ q) ∧ (ok ∨ hasPendingJob q jobs refunded-out)) eq)
      where
      -- Both outcomes apply the same refund before examining the disposition.
      refunded-out = refundTxRequest l (charge r) (out s)

      -- The accepted write and the failure mark leave all accounting fields alone.
      account-fields : ∀ b →
        (if b then record (retire l r rs refunded-out s)
                     { writing = enqueue l r (writing s) }
              else record (retire l r rs refunded-out s)
                     { failing = PeerMap.insert l true (failing s) }) ≡ t →
        (requestedBytes (out t) ≡ requestedBytes refunded-out) × ReplyLedgers s t r
      account-fields true refl = refl , refl , refl
      account-fields false refl = refl , refl , refl

  -- Processing a late transaction reply leaves the entire byte balance map unchanged.
  late-txs-reply-free : ∀ {w t t′ l P ok} → Run s₀ w t → l ∉ registry t →
    step t (processTxs l P ok) ≡ just t′ →
    ∀ k → PeerMap.lookup k (requestedBytes (out t′)) ≡ PeerMap.lookup k (requestedBytes (out t))
  late-txs-reply-free {t = t} {t′} {l} {P} {ok} run unreg success
    with txs-refund-view {t} {t′} {l} {P} {ok} success
  ... | r , _ , _ , bytes-eq , _ =
    λ k → cong (PeerMap.lookup k) (trans bytes-eq (cong requestedBytes absent-refund))
    where
    -- Refunding an absent key leaves outstanding accounting unchanged.
    absent-refund : refundTxRequest l (charge r) (out t) ≡ out t
    absent-refund rewrite proj₂ (conserved run) l unreg = refl

  private
    -- An absent optional entry cannot pass the membership test.
    member-present : ∀ l o → PeerMap.member l (requestedBytes o) ≡ true →
      requestedBytes o l ≢ nothing
    member-present l o proof eq rewrite eq = no-true proof
      where
      -- Boolean false cannot equal true.
      no-true : false ≢ true
      no-true ()

    -- An arrived head with a present balance must still be live.
    reply-live : ∀ {s l r} → Conserved s → Token s l r →
      PeerMap.member l (requestedBytes (out s)) ≡ true → r ∈ live s
    reply-live _ (_ , _ , inj₁ loc) _ = loc
    reply-live {s} {l} con (_ , _ , inj₂ (unreg , _)) present =
      ⊥-elim (member-present l (out s) present (proj₂ con l unreg))

    -- A present balance and a matching live contribution give the exact debit.
    reply-debit : ∀ {s t l r rest} → Invariant s →
      lookup′ l (arrived s) ≡ r ∷ rest → r ∈ live s →
      value (requestedBytes (out t) l) ≡ value (requestedBytes (out s) l) ∸ charge r →
      balance l (out t) + charge r ≡ balance l (out s)
    reply-debit {s} {t} {l} {r} inv head-eq active debit-eq =
      trans (cong (_+ charge r) (trans (balance-value l (out t)) debit-eq))
        (trans (ℕₚ.m∸n+n≡m lower) (sym (balance-value l (out s))))
      where
      -- The selected live charge is part of the current balance.
      lower : charge r ≤ value (requestedBytes (out s) l)
      lower = subst (charge r ≤_) (sym (live-charge inv (proj₁ (reply-token inv head-eq)) active))
        (ℕₚ.m≤m+n (charge r) (chargesOf l (surviving r s)))

  -- Refunding a charged body head subtracts exactly its minted charge, with no underflow.
  refund-exact : ∀ {w t t′ l P ok r rest} → Run s₀ w t →
    lookup′ l (arrived t) ≡ r ∷ rest → pt r ≡ P →
    PeerMap.member l (requestedBytes (out t)) ≡ true →
    step t (processBody l P ok) ≡ just t′ →
    balance l (out t′) + charge r ≡ balance l (out t)
  refund-exact {t = t} {t′} {l} {P} {ok} {r} run head-eq _ present success
    with body-refund-view {t} {t′} {l} {P} {ok} success
  ... | head-r , rest , q , size , bound , observed , body-kind , refunded-bytes , _
    with Listₚ.∷-injectiveˡ (trans (sym head-eq) observed)
  ...   | refl =
    reply-debit {s = t} {t = t′} {l = l} (reachable run) head-eq
      (reply-live {s = t} {l = l} {r = r} (conserved run) (reply-token (reachable run) head-eq) present)
      (trans (cong (λ m → value (m l)) refunded-bytes)
        (trans (debit (body-refund l q size (out t)))
          (cong (value (requestedBytes (out t) l) ∸_) (sym charge-eq))))
    where
    -- The actual body request's declared size is the amount minted by the decision.
    charge-eq : charge r ≡ size
    charge-eq = trans (proj₁ (proj₂ (reply-token (reachable run) head-eq))) (cong amount body-kind)

  -- A transaction reply with a present balance subtracts precisely its arrived head's charge.
  txs-refund-exact : ∀ {w t t′ l P ok r rest} → Run s₀ w t →
    lookup′ l (arrived t) ≡ r ∷ rest →
    PeerMap.member l (requestedBytes (out t)) ≡ true →
    step t (processTxs l P ok) ≡ just t′ →
    balance l (out t′) + charge r ≡ balance l (out t)
  txs-refund-exact {t = t} {t′} {l} {P} {ok} {r} run head-eq present success
    with txs-refund-view {t} {t′} {l} {P} {ok} success
  ... | head-r , _ , observed , refunded-bytes , _
    with Listₚ.∷-injectiveˡ (trans (sym head-eq) observed)
  ...   | refl =
    reply-debit {s = t} {t = t′} {l = l} (reachable run) head-eq
      (reply-live {s = t} {l = l} {r = r} (conserved run) (reply-token (reachable run) head-eq) present)
      (trans (cong (λ m → value (m l)) refunded-bytes) (debit (tx-refund l (charge r) (out t))))

  -- Reply processing retires a live head once and leaves a cancelled head's ledgers alone.
  ReplyRelease : St → St → Req → Set
  ReplyRelease s t r =
    (r ∈ live s → released t ≡ r ∷ released s) ×
    (r ∈ released s → live t ≡ live s × released t ≡ released s)

  private
    -- Distinguish the live and cancelled cases using uniqueness of issued IDs.
    reply-release : ∀ {s t r} → Invariant s → ReplyLedgers s t r → ReplyRelease s t r
    reply-release {s} {t} {r} inv (live-eq , released-eq) = active , cancelled
      where
      -- A live request is the unique match in the retiring filter.
      active : r ∈ live s → released t ≡ r ∷ released s
      active mem = trans released-eq
        (cong (λ b → if b then r ∷ released s else released s)
          (proj₁ (id-found (unique-prefix (map rid (live s)) (map rid (released s))
            (subst Unique (Listₚ.map-++ rid (live s) (released s)) (distinct (serials (accounting inv))))) mem)))

      -- A cancelled request cannot match any live request.
      cancelled : r ∈ released s → live t ≡ live s × released t ≡ released s
      cancelled mem with id-missing r (live s) (released-id-missing inv mem)
      ... | none , unchanged-live , _ = trans live-eq unchanged-live ,
        trans released-eq (cong (λ b → if b then r ∷ released s else released s) none)

  -- An arrived body head follows the live or cancelled retirement rule on a successful step.
  body-release-effect : ∀ {w s t l P ok r rest} → Run s₀ w s →
    lookup′ l (arrived s) ≡ r ∷ rest → step s (processBody l P ok) ≡ just t → ReplyRelease s t r
  body-release-effect {s = s} {t} {l} {P} {ok} run head-eq success
    with body-refund-view {s} {t} {l} {P} {ok} success
  ... | _ , _ , _ , _ , _ , observed , _ , _ , ledgers
    with Listₚ.∷-injectiveˡ (trans (sym head-eq) observed)
  ...   | refl = reply-release {s} {t} (reachable run) ledgers

  -- An arrived transaction head follows the same rule on either successful machine disposition.
  txs-release-effect : ∀ {w s t l P ok r rest} → Run s₀ w s →
    lookup′ l (arrived s) ≡ r ∷ rest → step s (processTxs l P ok) ≡ just t → ReplyRelease s t r
  txs-release-effect {s = s} {t} {l} {P} {ok} run head-eq success
    with txs-refund-view {s} {t} {l} {P} {ok} success
  ... | _ , _ , observed , _ , ledgers
    with Listₚ.∷-injectiveˡ (trans (sym head-eq) observed)
  ...   | refl = reply-release {s} {t} (reachable run) ledgers

  -- The first bracket exit moves exactly its owner's live requests and deletes its balance.
  Cancelled : Peer → St → St → Set
  Cancelled l s t =
    (live t ≡ filterᵇ (not ∘ owned l) (live s)) ×
    (released t ≡ filterᵇ (owned l) (live s) ++ released s) ×
    (PeerMap.lookup l (requestedBytes (out t)) ≡ nothing)

  private
    -- A registered holder's exit takes the cancellation branch.
    exit-cancels : ∀ l s → registered l s ≡ true → (0 <ᵇ holderCount l s) ≡ true →
      Cancelled l s (exitBracket l s)
    exit-cancels l s reg positive with holderCount l s
    ... | 0 = ⊥-elim (false≢true positive)
      where
      -- Zero holders cannot pass the positive-count guard.
      false≢true : false ≢ true
      false≢true ()
    ... | suc n rewrite reg = refl , refl , PeerMap.lookup-delete-same l (requestedBytes (out s))

    -- A key in the registry passes the dispatcher's registration test.
    in-registry : ∀ l s → l ∈ registry s → registered l s ≡ true
    in-registry l s = found (registry s)
      where
      -- Search down the registry to the given member.
      found : ∀ ls → l ∈ ls → any (λ k → does (l ≟ᵖ k)) ls ≡ true
      found [] ()
      found (k ∷ ls) mem with l ≟ᵖ k
      ... | yes _ = refl
      ... | no ne with mem
      ...   | here eq = ⊥-elim (ne eq)
      ...   | there later = found ls later

  -- A successful release performs the exact cancellation updates.
  release-cancels : ∀ {s t l} → step s (release l) ≡ just t → Cancelled l s t
  release-cancels {s} {t} {l} success
    with registered l s in reg | 0 <ᵇ holderCount l s in positive
  ... | false | _ = ⊥-elim (absent≢present success)
  ... | true | false = ⊥-elim (absent≢present success)
  ... | true | true =
    subst (Cancelled l s) (Maybeₚ.just-injective success) (exit-cancels l s reg positive)

  -- Failure cancels when the lifetime is still registered and has a bracket holder.
  fail-cancels : ∀ {s t l} → l ∈ registry s →
    (0 <ᵇ PeerMap.findWithDefault 0 l (holders s)) ≡ true →
    step s (fail l) ≡ just t → Cancelled l s t
  fail-cancels {s} {t} {l} reg positive success
    with running l s ∨ busy l s ∨ mustFail l s
  ... | false = ⊥-elim (absent≢present success)
  ... | true with Maybeₚ.just-injective success
  ...   | refl = exit-cancels l s (in-registry l s reg) positive

  private
    -- Transfer a released member along an equality between successor states.
    keep-released : ∀ {s t r} → s ≡ t → r ∈ released s → r ∈ released t
    keep-released eq = subst (_∈_ _ ∘ released) eq

    -- Every reply retains the previous released list as a suffix.
    reply-keeps-released : ∀ {s t r q} → ReplyLedgers s t r → q ∈ released s → q ∈ released t
    reply-keeps-released {s} {r = r} (_ , ledger) mem
      with any (same-id r) (live s)
    ... | false = subst (_∈_ _) (sym ledger) mem
    ... | true = subst (_∈_ _) (sym ledger) (there mem)

    -- A bracket exit can prepend new releases but always preserves the old ones.
    exit-keeps-released : ∀ l s {r} → r ∈ released s → r ∈ released (exitBracket l s)
    exit-keeps-released l s mem with holderCount l s
    ... | 0 = mem
    ... | suc n with registered l s
    ...   | false = mem
    ...   | true = Mem.∈-++⁺ʳ (filterᵇ (owned l) (live s)) mem

    -- Minting never touches the released ledger.
    decision-keeps-released : ∀ fc pick order peers s →
      released (assignAll fc pick order peers s) ≡ released s
    decision-keeps-released fc pick order [] s = refl
    decision-keeps-released fc pick order (l ∷ ls) s
      with assignPeer l (orderOffers (order l) (lookup′ l (offers s))) fc pick (out s)
    ... | next , reqs , drops = decision-keeps-released fc pick order ls (mint-state s l next reqs drops)

    -- All enabled operations retain every previously released request.
    step-keeps-released : ∀ {s a t r} → step s a ≡ just t → r ∈ released s → r ∈ released t
    step-keeps-released {s} {register l} eq mem with registered l s
    ... | true = keep-released (Maybeₚ.just-injective eq) mem
    ... | false with clientUp s l
    ...   | nothing = keep-released (Maybeₚ.just-injective eq) mem
    ...   | just _ = ⊥-elim (absent≢present eq)
    step-keeps-released {s} {release l} eq mem =
      keep-released (enabled (registered l s ∧ (0 <ᵇ holderCount l s)) eq) (exit-keeps-released l s mem)
    step-keeps-released {s} {exitLater l} eq mem =
      keep-released (enabled (not (registered l s) ∧ (0 <ᵇ holderCount l s)) eq) (exit-keeps-released l s mem)
    step-keeps-released {s} {stopClient l} eq mem =
      keep-released (enabled (running l s ∧ not (nonEmpty (lookup′ l (held s))) ∧ not (mustFail l s)) eq) mem
    step-keeps-released {s} {offer l _ _ _} eq mem =
      keep-released (enabled (PeerMap.member l (clientUp s)) eq) mem
    step-keeps-released {_} {focus _} eq mem = keep-released (Maybeₚ.just-injective eq) mem
    step-keeps-released {_} {unfocus _} eq mem = keep-released (Maybeₚ.just-injective eq) mem
    step-keeps-released {s} {prune _} eq mem with pendingSweep s
    ... | nothing = keep-released (Maybeₚ.just-injective eq) mem
    ... | just _ = ⊥-elim (absent≢present eq)
    step-keeps-released {s} {sweepOffers} eq mem with pendingSweep s
    ... | nothing = ⊥-elim (absent≢present eq)
    ... | just _ = keep-released (Maybeₚ.just-injective eq) mem
    step-keeps-released {s} {wake} eq mem =
      keep-released (enabled (ready s ∧ not (deciding s) ∧ not (nonEmpty (toPublish s)) ∧ not (nonEmpty (dropsToPublish s))) eq) mem
    step-keeps-released {s} {decide fc pick order} eq mem =
      keep-released (enabled (deciding s) eq)
        (subst (_∈_ _) (sym (decision-keeps-released fc pick order (registry s) (record s { deciding = false }))) mem)
    step-keeps-released {s} {publish} eq mem =
      keep-released (enabled (nonEmpty (toPublish s) ∨ nonEmpty (dropsToPublish s)) eq) mem
    step-keeps-released {s} {pop l} eq mem with running l s ∧ not (mustFail l s)
      | lookup′ l (held s) | lookup′ l (queue s)
    ... | true | [] | _ ∷ _ = keep-released (Maybeₚ.just-injective eq) mem
    ... | true | [] | [] = ⊥-elim (absent≢present eq)
    ... | true | _ ∷ _ | _ = ⊥-elim (absent≢present eq)
    ... | false | _ | _ = ⊥-elim (absent≢present eq)
    step-keeps-released {s} {send l} eq mem
      with running l s ∧ not (mustFail l s) ∧ (pipeUsage l s <ᵇ (1 ⊔ depth)) | lookup′ l (held s)
    ... | true | _ ∷ [] = keep-released (Maybeₚ.just-injective eq) mem
    ... | true | _ ∷ _ ∷ _ = ⊥-elim (absent≢present eq)
    ... | true | [] = ⊥-elim (absent≢present eq)
    ... | false | _ = ⊥-elim (absent≢present eq)
    step-keeps-released {s} {reply l} eq mem
      with running l s ∧ not (mustFail l s) ∧ not (busy l s) | lookup′ l (inflight s)
    ... | true | _ ∷ _ = keep-released (Maybeₚ.just-injective eq) mem
    ... | true | [] = ⊥-elim (absent≢present eq)
    ... | false | _ = ⊥-elim (absent≢present eq)
    step-keeps-released {s} {processBody l p ok} {t} eq mem with body-refund-view {s} {t} {l} {p} {ok} eq
    ... | r , _ , _ , _ , _ , _ , _ , _ , ledger = reply-keeps-released {s} {t} {r} ledger mem
    step-keeps-released {s} {processTxs l p ok} {t} eq mem with txs-refund-view {s} {t} {l} {p} {ok} eq
    ... | r , _ , _ , _ , ledger = reply-keeps-released {s} {t} {r} ledger mem
    step-keeps-released {s} {fail l} eq mem =
      keep-released (enabled (running l s ∨ busy l s ∨ mustFail l s) eq) (exit-keeps-released l s mem)
    step-keeps-released {s} {writeDone l p} eq mem with lookup′ l (writing s)
    ... | [] = ⊥-elim (absent≢present eq)
    ... | r ∷ _ = keep-released (enabled (does (p ≟ᴾ pt r)) eq) mem
    step-keeps-released {s} {writeDoneWithJobs l p jobs} eq mem with lookup′ l (writing s)
    ... | [] = ⊥-elim (absent≢present eq)
    ... | r ∷ _ = keep-released (enabled (isBodyAt p r ∧ nonEmpty jobs ∧ validPool jobs) eq) mem
    step-keeps-released {s} {settleBody l p} eq mem with PeerMap.lookup l (written s)
    ... | nothing = ⊥-elim (absent≢present eq)
    ... | just (r , jobs) = keep-released (enabled (isBodyAt p r ∧ needsBody p s) eq)
      (subst (_∈_ _) (sym (proj₂ (finish-ledgers l r
        (record s { written = PeerMap.delete l (written s) ; ready = true
                  ; out = acquireEbBody p jobs (out s) })))) mem)
    step-keeps-released {s} {settleExtra l p} eq mem with PeerMap.lookup l (written s)
    ... | nothing = ⊥-elim (absent≢present eq)
    ... | just (r , _) = keep-released (enabled (isBodyAt p r ∧ not (needsBody p s)) eq)
      (subst (_∈_ _) (sym (proj₂ (finish-ledgers l r
        (record s { written = PeerMap.delete l (written s) ; ready = true })))) mem)
    step-keeps-released {s} {settleTxs l p} eq mem
      with Maybe.map (λ entry → kind (proj₁ entry)) (PeerMap.lookup l (written s))
    ... | nothing = ⊥-elim (absent≢present eq)
    ... | just (Req₀.body _ _ _) = ⊥-elim (absent≢present eq)
    ... | just (txs q _) = keep-released (enabled (does (p ≟ᴾ q)) eq) mem

  -- Every finite continuation retains a previously released request.
  released-persists : ∀ {s w t r} → Run s w t → r ∈ released s → r ∈ released t
  released-persists stop mem = mem
  released-persists (internal () _)
  released-persists (visibleStep {a = a} eq tail) mem =
    released-persists tail (step-keeps-released {a = a} eq mem)

  -- A released ID cannot become live again at any later reachable boundary.
  released-never-live : ∀ {w s ws t r} → Run s₀ w s → r ∈ released s →
    Run s ws t → rid r ∉ map rid (live t)
  released-never-live run mem suffix =
    released-id-missing (run-invariant (reachable run) suffix) (released-persists suffix mem)

private
  -- MODEL-LEVEL: Instantiate the theorem on the machine's synthetic three-byte charged run.
  module NonVacuity where
    -- Use the shipped concrete parameters and its three-byte request.
    module Concrete = Guarantees ℕ ℕ Nat._≟_ Nat._≟_ (λ n → n) (λ _ → 5) 1 (λ _ → true) (λ _ → 3)
    open Concrete

    -- The theorem accounts for the actual three-byte charge in the concrete live ledger.
    three-byte-charge : 3 ≡ chargesOf 0 (live tc)
    three-byte-charge = trans (sym charge-balance) (proj₁ (conserved charge-run) 0)
