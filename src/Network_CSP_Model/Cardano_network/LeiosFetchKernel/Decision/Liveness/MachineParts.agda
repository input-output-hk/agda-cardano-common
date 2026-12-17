{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.MachineParts where

open import Data.Bool using (Bool; true; false; _∧_)
open import Data.Bool.ListAction using (any)
open import Data.Char using (Char) renaming (_≟_ to _≟ᶜ_)
open import Data.List using (List; []; _∷_; _++_; filterᵇ; concatMap; take)
open import Data.Nat using (ℕ; suc)
open import Data.String using (String; toList; fromList) renaming (_≟_ to _≟ˢ_)
open import Data.Unit using (⊤)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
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

  -- Follow named dependencies in an existing checked proof.
  find-through : List String → Name → TC Name
  find-through [] root = pure root
  find-through (wanted ∷ rest) root =
    references root >>= λ refs → findHelper 1000 wanted refs [] >>= find-through rest

  -- Conservation uses the first copy of the machine parameter list.
  use-conservation : List String → Name → Term → Term → TC ⊤
  use-conservation path root (R.def _ params) goal =
    find-through path root >>= λ q → R.unify goal (R.def q (take 9 params))
  use-conservation _ _ _ _ =
    R.typeError (R.strErr "Expected the decision state carrier" ∷ [])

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

macro
  -- Reuse a checked Conservation lemma without extending its public interface.
  conservation-lemma : List String → Name → Term → Term → TC ⊤
  conservation-lemma path root carrier goal =
    R.reduce carrier >>= λ actual → use-conservation path root actual goal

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

  open import Cardano_network.LeiosFetchKernel.Decision.Liveness.Conditions
    Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize public
  open import Data.Maybe using (Maybe)
  open import Data.Product using (_×_)

  -- Name the registry test used by the dispatcher.
  registered : Peer → St → Bool
  registered = helper "registered" machineStep St

  -- Name the bracket's holder count.
  holderCount : Peer → St → ℕ
  holderCount = helper "holderCount" machineStep St

  -- Name the client running flag.
  running : Peer → St → Bool
  running = helper "running" machineStep St

  -- Name the failed-callback flag.
  mustFail : Peer → St → Bool
  mustFail = helper "mustFail" machineStep St

  -- Name the receiver's busy test.
  busy : Peer → St → Bool
  busy = helper "busy" machineStep St

  -- Name the count of in-flight requests.
  pipeUsage : Peer → St → ℕ
  pipeUsage = helper "pipeUsage" machineStep St

  -- Name the list-empty test, instantiated by each caller.
  nonEmpty : ∀ {A : Set} → List A → Bool
  nonEmpty = helper "nonEmpty" machineStep St

  -- Name the FIFO's tail insertion.
  enqueue : ∀ {A : Set} → Peer → A → PeerMap.Map Peer (List A) → PeerMap.Map Peer (List A)
  enqueue = helper "enqueue" machineStep St

  -- Name the locked cancellation update.
  unregister : Peer → St → St
  unregister = helper "unregister" machineStep St

  -- Name the bracket exit update.
  exitBracket : Peer → St → St
  exitBracket = helper "exitBracket" machineStep St

  -- Name the common reply retirement update.
  retire : Peer → Req → List Req → Outstanding → St → St
  retire = helper "retire" machineStep St

  -- Name the body acceptance or rejection update.
  bodyDisposition : Peer → Req → Bool → St → St
  bodyDisposition = helper "bodyDisposition" machineStep St

  -- Name the post-body size check.
  finishBody : Peer → Req → St → St
  finishBody = helper "finishBody" machineStep St

  -- Name the check on a transaction reply's refunded snapshot.
  hasPendingJob : Point → JobPool → Outstanding → Bool
  hasPendingJob = helper "hasPendingJob" machineStep St

  -- Name the test for a completed body request.
  isBodyAt : Point → Req → Bool
  isBodyAt = helper "isBodyAt" machineStep St

  -- Name the test for a first body settlement.
  needsBody : Point → St → Bool
  needsBody = helper "needsBody" machineStep St

  -- Name the validity check for a written job pool.
  validPool : JobPool → Bool
  validPool = helper "validPool" machineStep St

  -- Name the decision fold used by the checked dispatcher.
  assignAll : (Point → Maybe ℕ) → (Point → JobPool → JobPool) →
    (Peer → List Offer) → List Peer → St → St
  assignAll = helper "assignAll" machineStep St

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

  -- Name the merge of a repeated offer for the same point.
  mergeOffer : Offer → List Offer → List Offer
  mergeOffer = helper "mergeOffer" machineStep St

  -- Name the merge of two announced offer halves.
  mergeHalves : Offered → Offered → Offered
  mergeHalves = helper "mergeHalves" machineStep St

  -- Name the application of one staged offer drop at publication.
  applyDrop : PeerMap.Map Peer (List Offer) → Peer × (Point × Drop) → PeerMap.Map Peer (List Offer)
  applyDrop = helper "applyDrop" machineStep St

  -- Name the removal of one peer from a body request set.
  dropEbPeer : Peer → PointMap.Map Point (List Peer) → Point → PointMap.Map Point (List Peer)
  dropEbPeer = helper "dropEbPeer" removePeerFromOutstanding Outstanding

  -- Name the set union used when a body request is charged.
  union : ∀ {A : Set} → DecidableEquality A → List A → List A → List A
  union = helper "union" assignPeer Outstanding
