/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bas Spitters
-/

module

public import VCVio.OracleComp.Coercions.Add.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import VCVio.OracleComp.SimSemantics.QueryImpl.Relabel

/-!
# Transporting oracle computations along polynomial lenses

A lens `l : PFunctor.Lens spec.toPFunctor spec'.toPFunctor` sends each `spec`-query `t` to the
`spec'`-query `l.toFunA t` and translates each answer back by `l.toFunB t`. This file defines
the computation `OracleComp.mapLens l oa`, which runs `oa` with each query translated along
`l`, and shows that it behaves like `oa` under simulation and under query bounds. Lifting along
an inclusion `h : spec ⊂ₒ superSpec` is the case `l = h.toLens`, and the results apply to
`OracleComp.liftComp` through `OracleComp.liftComp_eq_mapLens`.

## Main definitions

* `OracleComp.mapLens l oa`: `oa` with each query translated along `l`. It is PolyFun's
  `PFunctor.FreeM.mapLens`.
* `QueryImpl.comapLens impl l`: the handler for `spec` that answers `t` with
  `impl (l.toFunA t)`, mapped back by `l.toFunB t`.
* `OracleSpec.liftLens spec superSpec`: the lens of a query-level lift, for whichever
  `MonadLiftT` instance chain typeclass search built.

## Main statements

* `OracleComp.mapLens_pure`, `OracleComp.mapLens_bind`, `OracleComp.mapLens_map`,
  `OracleComp.mapLens_id`, `OracleComp.mapLens_mapLens`: `mapLens l` is a monad morphism, and
  translating along two lenses in turn is translating along their composite.
  `OracleComp.mapLens_liftM_query` gives its action on a single query.
* `OracleComp.simulateQ_mapLens`: simulating `oa.mapLens l` with `impl` is simulating `oa` with
  `impl.comapLens l`. `OracleComp.mapLens_eq_simulateQ` writes `mapLens` itself as a
  simulation.
* `OracleComp.simulateQ_ofHandler_ofLens` and `QueryImpl.simulateQ_relabel`: simulating with the
  one-operation handler of a lens, in particular `QueryImpl.relabel e`, is `mapLens`.
* `OracleComp.liftComp_eq_mapLens`: the lift along an inclusion `h : spec ⊂ₒ superSpec` is
  `mapLens h.toLens`. `OracleComp.liftComp_add_left_eq_mapLens` and
  `OracleComp.liftComp_add_right_eq_mapLens` are the inclusions into `spec₁ + spec₂`.
* `OracleComp.liftComp_eq_mapLens_liftLens` and `OracleComp.liftM_eq_mapLens_liftLens`: any
  lift is `mapLens` of its `OracleSpec.liftLens`.
  `OracleComp.simulateQ_liftComp_eq_comapLens_liftLens` moves the lens into the handler,
  `OracleComp.liftComp_congr_liftLens` compares two lifts by their lenses, and
  `OracleComp.liftComp_liftComp_eq_mapLens` composes the lenses of a two-step lift.
* `OracleComp.IsQueryBound.mapLens`, `OracleComp.IsTotalQueryBound.mapLens`,
  `OracleComp.IsQueryBoundP.mapLens`, `OracleComp.AllQueriesSatisfy.mapLens`: a query bound on
  `oa`, read through the lens, holds for `oa.mapLens l`. These are PolyFun's
  `IsRollBound.mapLens` and `IsChargeBound.mapLens` for VCVio's bounds. When every answer map
  `l.toFunB t` is surjective, the two bounds are equivalent
  (`OracleComp.isQueryBound_mapLens_iff` and the other `_mapLens_iff` lemmas).
* `OracleComp.isPerIndexQueryBound_iff_forall_isQueryBoundP`: a per-index bound is a bound at
  each index separately (PolyFun's `isChargeBound_pi_iff`). It gives
  `OracleComp.IsPerIndexQueryBound.mapLens` and, along a lens injective on queries,
  `OracleComp.IsPerIndexQueryBound.mapLens_of_injective`.

## Lift equalities in lens form

Write programs with `liftM` and let typeclass search choose the lift. Which instance chain it
chooses for a multi-step lift depends on instance priorities and on how the specs are packaged,
so a proof that unfolds one chain and closes the result with `rfl` breaks when the choice
changes. State and prove lift equalities through lenses instead:

1. Rewrite each lift to `mapLens` of its lens with `liftComp_eq_mapLens_liftLens` or
   `liftM_eq_mapLens_liftLens`. A lift that passes through an intermediate `OracleComp` first
   peels with `liftM_eq_liftComp_liftM` and then uses `liftComp_liftComp_eq_mapLens`. Under a
   handler, `simulateQ_liftComp_eq_comapLens_liftLens` and
   `simulateQ_liftM_eq_comapLens_liftLens` pull the handler back along the lens instead.
2. Reduce to an equality of lenses (`congr 1`, `liftComp_congr_liftLens`) or of pulled-back
   handlers (`congr 1` then `ext t : 1`).
3. Prove that equality query by query. `liftLens_eq_liftLens` and `liftLens_eq_of_liftM_query`
   compare lenses through the lifted queries. A concrete lifted query computes, so `rfl` after a
   case split on the query closes such a goal for any instance chain;
   `simp [liftLens_toFunA, liftLens_toFunB]` uses the query lemmas of the `SubSpec` instances
   instead.

Each step depends only on the lens of the lift, not on the instances that produced it.
-/

public section

universe u u' u'' v w

open OracleSpec PFunctor

open scoped PFunctor

namespace OracleComp

section mapLens

variable {ι : Type u} {ι' : Type u'} {ι'' : Type u''}
  {spec : OracleSpec.{u, v} ι} {spec' : OracleSpec.{u', v} ι'}
  {spec'' : OracleSpec.{u'', v} ι''} {α β : Type w}

/-- Transport an oracle computation along a polynomial lens: each query `t` to `spec` is
replaced by the query `l.toFunA t` to `spec'`, whose answer is translated back by
`l.toFunB t`. -/
@[expose]
def mapLens (l : Lens spec.toPFunctor spec'.toPFunctor) (oa : OracleComp spec α) :
    OracleComp spec' α :=
  FreeM.mapLens l oa

/-- Transport along a lens fixes `pure`. -/
@[simp]
lemma mapLens_pure (l : Lens spec.toPFunctor spec'.toPFunctor) (x : α) :
    (pure x : OracleComp spec α).mapLens l = pure x :=
  FreeM.mapLens_pure l x

/-- Transport along a lens on a query node: the query is relabelled forward and each answer of
the new query is translated back before entering the continuation. -/
lemma mapLens_queryBind (l : Lens spec.toPFunctor spec'.toPFunctor) (t : spec.Domain)
    (k : spec.Range t → OracleComp spec α) :
    (queryBind t k).mapLens l = queryBind (l.toFunA t) fun d => (k (l.toFunB t d)).mapLens l :=
  FreeM.mapLens_liftBind l t k

/-- Transport along a lens commutes with `bind`. -/
@[simp]
lemma mapLens_bind (l : Lens spec.toPFunctor spec'.toPFunctor) (oa : OracleComp spec α)
    (f : α → OracleComp spec β) :
    (oa >>= f).mapLens l = oa.mapLens l >>= fun a => (f a).mapLens l :=
  FreeM.mapLens_bind' l oa f

/-- Transport along a lens commutes with `map`. -/
@[simp]
lemma mapLens_map (l : Lens spec.toPFunctor spec'.toPFunctor) (f : α → β)
    (oa : OracleComp spec α) :
    (f <$> oa).mapLens l = f <$> oa.mapLens l :=
  FreeM.mapLens_map l f oa

/-- Transport along the identity lens is the identity. -/
@[simp]
lemma mapLens_id (oa : OracleComp spec α) :
    oa.mapLens (Lens.id spec.toPFunctor) = oa :=
  FreeM.mapLens_id oa

/-- Transport along two lenses in turn is transport along their composite. -/
@[simp]
lemma mapLens_mapLens (l₂ : Lens spec'.toPFunctor spec''.toPFunctor)
    (l₁ : Lens spec.toPFunctor spec'.toPFunctor) (oa : OracleComp spec α) :
    (oa.mapLens l₁).mapLens l₂ = oa.mapLens (l₂ ∘ₗ l₁) :=
  FreeM.mapLens_mapLens l₂ l₁ oa

/-- A single query `t` is transported to the query `l.toFunA t`, its answer mapped back by
`l.toFunB t`. -/
@[simp]
lemma mapLens_liftM_query {spec : OracleSpec.{u, w} ι} {spec' : OracleSpec.{u', w} ι'}
    (l : Lens spec.toPFunctor spec'.toPFunctor) (t : spec.Domain) :
    (liftM (spec.query t) : OracleComp spec (spec.Range t)).mapLens l =
      l.toFunB t <$> (liftM (spec'.query (l.toFunA t)) : OracleComp spec' _) :=
  rfl

end mapLens

end OracleComp

namespace QueryImpl

variable {ι : Type u} {ι' : Type u'} {spec : OracleSpec.{u, v} ι}
  {spec' : OracleSpec.{u', v} ι'} {m : Type v → Type w}

/-- Pull a handler for `spec'` back along a lens into `spec'`: a `spec`-query `t` is answered by
`impl (l.toFunA t)`, mapped by `l.toFunB t`. Running `oa` with this handler is running
`oa.mapLens l` with `impl` (`OracleComp.simulateQ_mapLens`). -/
@[expose]
def comapLens [Functor m] (impl : QueryImpl spec' m) (l : Lens spec.toPFunctor spec'.toPFunctor) :
    QueryImpl spec m where
  toFun t := l.toFunB t <$> impl (l.toFunA t)

/-- The pulled-back handler at a query `t`. -/
@[simp]
lemma comapLens_apply [Functor m] (impl : QueryImpl spec' m)
    (l : Lens spec.toPFunctor spec'.toPFunctor) (t : spec.Domain) :
    impl.comapLens l t = l.toFunB t <$> impl (l.toFunA t) := rfl

/-- Pulling a handler back along the identity lens returns the handler. -/
@[simp]
lemma comapLens_id [Functor m] [LawfulFunctor m] (impl : QueryImpl spec m) :
    impl.comapLens (Lens.id spec.toPFunctor) = impl := by
  ext t : 1
  exact id_map (impl t)

/-- Pulling a handler back along a composite lens pulls it back along each lens in turn. -/
lemma comapLens_comp [Functor m] [LawfulFunctor m] {ι'' : Type*} {spec'' : OracleSpec.{_, v} ι''}
    (impl : QueryImpl spec'' m) (l₂ : Lens spec'.toPFunctor spec''.toPFunctor)
    (l₁ : Lens spec.toPFunctor spec'.toPFunctor) :
    impl.comapLens (l₂ ∘ₗ l₁) = (impl.comapLens l₂).comapLens l₁ := by
  ext t : 1
  exact comp_map (l₂.toFunB (l₁.toFunA t)) (l₁.toFunB t) (impl (l₂.toFunA (l₁.toFunA t)))

end QueryImpl

namespace OracleSpec

variable {ι : Type u} {τ : Type u'} {κ : Type u''}

/-- The lens of a query-level lift: a query `t` goes to the input of the lifted query
`liftM (spec.query t)`, and an answer comes back through its continuation. It is defined for any
`MonadLiftT` instance, so it is the lens of whichever instance chain typeclass search built. -/
@[expose]
def liftLens (spec : OracleSpec.{u, w} ι) (superSpec : OracleSpec.{u', w} τ)
    [MonadLiftT (OracleQuery spec) (OracleQuery superSpec)] :
    Lens spec.toPFunctor superSpec.toPFunctor where
  toFunA t := (liftM (spec.query t) : OracleQuery superSpec (spec.Range t)).input
  toFunB t := (liftM (spec.query t) : OracleQuery superSpec (spec.Range t)).cont

variable {spec : OracleSpec.{u, w} ι} {superSpec : OracleSpec.{u', w} τ}
  {spec₃ : OracleSpec.{u'', w} κ}

/-- The forward map of `liftLens` reads the input of the lifted query. -/
lemma liftLens_toFunA [MonadLiftT (OracleQuery spec) (OracleQuery superSpec)]
    (t : spec.Domain) :
    (liftLens spec superSpec).toFunA t =
      (liftM (spec.query t) : OracleQuery superSpec (spec.Range t)).input := rfl

/-- The backward map of `liftLens` is the continuation of the lifted query. -/
lemma liftLens_toFunB [MonadLiftT (OracleQuery spec) (OracleQuery superSpec)]
    (t : spec.Domain) :
    (liftLens spec superSpec).toFunB t =
      (liftM (spec.query t) : OracleQuery superSpec (spec.Range t)).cont := rfl

/-- A lifted query is the query of `liftLens` at its input, answered through its backward map. -/
lemma liftM_query_eq_liftLens [MonadLiftT (OracleQuery spec) (OracleQuery superSpec)]
    (t : spec.Domain) :
    (liftM (spec.query t) : OracleQuery superSpec (spec.Range t)) =
      OracleQuery.mk ((liftLens spec superSpec).toFunA t) ((liftLens spec superSpec).toFunB t) :=
  rfl

/-- `liftLens` is the lens `l` when every lifted query is the query of `l`. -/
lemma liftLens_eq_of_liftM_query [MonadLiftT (OracleQuery spec) (OracleQuery superSpec)]
    (l : Lens spec.toPFunctor superSpec.toPFunctor)
    (h : ∀ t, (liftM (spec.query t) : OracleQuery superSpec (spec.Range t)) =
      OracleQuery.mk (l.toFunA t) (l.toFunB t)) :
    liftLens spec superSpec = l :=
  Lens.ext_mapObj _ _ h

/-- Two query-level lifts have the same lens when they lift every query alike. -/
lemma liftLens_eq_liftLens {i₁ i₂ : MonadLiftT (OracleQuery spec) (OracleQuery superSpec)}
    (h : ∀ t, (@liftM _ _ i₁ _ (spec.query t) : OracleQuery superSpec (spec.Range t)) =
      @liftM _ _ i₂ _ (spec.query t)) :
    @liftLens _ _ spec superSpec i₁ = @liftLens _ _ spec superSpec i₂ :=
  @liftLens_eq_of_liftM_query _ _ _ _ i₁ _ h

/-- The lens of the reflexive lift is the identity lens. -/
lemma liftLens_refl : liftLens spec spec = Lens.id spec.toPFunctor := rfl

/-- The lens of the lift given by a `SubSpec` instance is its `toLens`. -/
lemma SubSpec.liftLens_eq_toLens [h : spec ⊂ₒ superSpec] :
    liftLens spec superSpec = h.toLens :=
  liftLens_eq_of_liftM_query _ fun t => h.liftM_eq_lift (spec.query t)

/-- The lens of a lift chain that ends in a `SubSpec` step is the composite of that step's lens
with the lens of the rest of the chain. -/
lemma liftLens_trans [h : superSpec ⊂ₒ spec₃]
    [MonadLiftT (OracleQuery spec) (OracleQuery superSpec)] :
    liftLens spec spec₃ = h.toLens ∘ₗ liftLens spec superSpec :=
  liftLens_eq_of_liftM_query _ fun t =>
    h.liftM_eq_lift (liftM (spec.query t) : OracleQuery superSpec (spec.Range t))

end OracleSpec

namespace OracleComp

section simulateQ

variable {ι : Type u} {ι' : Type u'} {spec : OracleSpec.{u, v} ι}
  {spec' : OracleSpec.{u', v} ι'} {m : Type v → Type w} [Monad m] [LawfulMonad m] {α : Type v}

/-- Simulating a transported computation with `impl` is simulating the original computation
with the handler pulled back along the lens. -/
theorem simulateQ_mapLens (impl : QueryImpl spec' m) (l : Lens spec.toPFunctor spec'.toPFunctor)
    (oa : OracleComp spec α) :
    simulateQ impl (oa.mapLens l) = simulateQ (impl.comapLens l) oa :=
  FreeM.liftM_mapLens l impl oa

/-- Transport along a lens is the simulation that answers each query `t` by the query
`l.toFunA t`, mapped back by `l.toFunB t`. -/
theorem mapLens_eq_simulateQ (l : Lens spec.toPFunctor spec'.toPFunctor)
    (oa : OracleComp spec α) :
    oa.mapLens l = simulateQ ((QueryImpl.id' spec').comapLens l) oa := by
  rw [← simulateQ_mapLens, simulateQ_id']

end simulateQ

section liftComp

variable {ι : Type u} {τ : Type u'} {spec : OracleSpec.{u, w} ι} {superSpec : OracleSpec.{u', w} τ}
  {α : Type w}

/-- Lifting a computation along a sub-spec inclusion is transport along the inclusion's lens. -/
theorem liftComp_eq_mapLens [h : spec ⊂ₒ superSpec] (mx : OracleComp spec α) :
    liftComp mx superSpec = mx.mapLens h.toLens := by
  rw [mapLens_eq_simulateQ, liftComp_def]
  congr 1
  ext t : 1
  have e : (liftM (spec.query t) : OracleQuery superSpec _) =
      ⟨h.onQuery t, h.onResponse t⟩ :=
    SubSpec.liftM_eq_lift (self := h) _
  rw [QueryImpl.mk_apply, liftM_eq_liftM_liftM (superSpec := superSpec), e]
  rfl

variable {ι₁ : Type u} {ι₂ : Type u'} {spec₁ : OracleSpec.{u, w} ι₁}
  {spec₂ : OracleSpec.{u', w} ι₂}

/-- Lifting a computation into the left summand of `spec₁ + spec₂` is transport along the
inclusion lens `Sum.inl`. -/
theorem liftComp_add_left_eq_mapLens (mx : OracleComp spec₁ α) :
    liftComp mx (spec₁ + spec₂) = mx.mapLens (Sum.inl ⇆ fun _ => id) :=
  liftComp_eq_mapLens mx

/-- Lifting a computation into the right summand of `spec₁ + spec₂` is transport along the
inclusion lens `Sum.inr`. -/
theorem liftComp_add_right_eq_mapLens (mx : OracleComp spec₂ α) :
    liftComp mx (spec₁ + spec₂) = mx.mapLens (Sum.inr ⇆ fun _ => id) :=
  liftComp_eq_mapLens mx

end liftComp

section liftLens

variable {ι : Type u} {τ : Type u'} {κ : Type u''}
  {spec : OracleSpec.{u, w} ι} {superSpec : OracleSpec.{u', w} τ}
  {spec₃ : OracleSpec.{u'', w} κ} {α : Type w}

/-- Lifting a computation along any query-level lift is transport along the lens of that lift,
whatever instance chain typeclass search built for it. -/
theorem liftComp_eq_mapLens_liftLens [MonadLiftT (OracleQuery spec) (OracleQuery superSpec)]
    (mx : OracleComp spec α) :
    liftComp mx superSpec = mx.mapLens (liftLens spec superSpec) := by
  rw [mapLens_eq_simulateQ, liftComp_def]
  rfl

/-- The one-step `liftM` of a computation along a query-level lift is transport along the lens of
that lift. -/
theorem liftM_eq_mapLens_liftLens [MonadLift (OracleQuery spec) (OracleQuery superSpec)]
    (mx : OracleComp spec α) :
    (liftM mx : OracleComp superSpec α) = mx.mapLens (liftLens spec superSpec) :=
  liftComp_eq_mapLens_liftLens mx

/-- Two lifts of a computation agree when the lenses of their query-level lifts agree. The
instances are implicit arguments, so this applies to whichever chains appear in the goal. -/
theorem liftComp_congr_liftLens {i₁ i₂ : MonadLiftT (OracleQuery spec) (OracleQuery superSpec)}
    (h : @liftLens _ _ spec superSpec i₁ = @liftLens _ _ spec superSpec i₂)
    (mx : OracleComp spec α) :
    liftComp mx superSpec (h := i₁) = liftComp mx superSpec (h := i₂) := by
  rw [@liftComp_eq_mapLens_liftLens _ _ _ _ _ i₁, @liftComp_eq_mapLens_liftLens _ _ _ _ _ i₂, h]

/-- Lifting in two steps is transport along the composite of the two lenses. -/
theorem liftComp_liftComp_eq_mapLens
    [MonadLiftT (OracleQuery spec) (OracleQuery superSpec)]
    [MonadLiftT (OracleQuery superSpec) (OracleQuery spec₃)] (mx : OracleComp spec α) :
    liftComp (liftComp mx superSpec) spec₃ =
      mx.mapLens (liftLens superSpec spec₃ ∘ₗ liftLens spec superSpec) := by
  rw [liftComp_eq_mapLens_liftLens, liftComp_eq_mapLens_liftLens, mapLens_mapLens]

end liftLens

section simulateQ_lift

variable {ι : Type u} {τ : Type u'}
  {spec : OracleSpec.{u, w} ι} {superSpec : OracleSpec.{u', w} τ}
  {m : Type w → Type v} [Monad m] [LawfulMonad m] {α : Type w}

/-- Simulating a lifted computation is simulating the original with the handler pulled back along
the lens of the lift. -/
theorem simulateQ_liftComp_eq_comapLens_liftLens
    [MonadLiftT (OracleQuery spec) (OracleQuery superSpec)]
    (impl : QueryImpl superSpec m) (mx : OracleComp spec α) :
    simulateQ impl (liftComp mx superSpec) =
      simulateQ (impl.comapLens (liftLens spec superSpec)) mx := by
  rw [liftComp_eq_mapLens_liftLens, simulateQ_mapLens]

/-- `simulateQ_liftComp_eq_comapLens_liftLens` for the one-step `liftM`. -/
theorem simulateQ_liftM_eq_comapLens_liftLens
    [MonadLift (OracleQuery spec) (OracleQuery superSpec)]
    (impl : QueryImpl superSpec m) (mx : OracleComp spec α) :
    simulateQ impl (liftM mx : OracleComp superSpec α) =
      simulateQ (impl.comapLens (liftLens spec superSpec)) mx :=
  simulateQ_liftComp_eq_comapLens_liftLens impl mx

/-- Simulating a computation lifted along `h : spec ⊂ₒ superSpec` is simulating the original
with the handler pulled back along `h.toLens`. -/
theorem simulateQ_liftComp_eq_comapLens [h : spec ⊂ₒ superSpec]
    (impl : QueryImpl superSpec m) (mx : OracleComp spec α) :
    simulateQ impl (liftComp mx superSpec) = simulateQ (impl.comapLens h.toLens) mx := by
  rw [liftComp_eq_mapLens, simulateQ_mapLens]

/-- `simulateQ_liftComp_eq_comapLens` for the one-step `liftM`. -/
theorem simulateQ_liftM_eq_comapLens [h : spec ⊂ₒ superSpec]
    (impl : QueryImpl superSpec m) (mx : OracleComp spec α) :
    simulateQ impl (liftM mx : OracleComp superSpec α) =
      simulateQ (impl.comapLens h.toLens) mx :=
  simulateQ_liftComp_eq_comapLens impl mx

end simulateQ_lift

section ofLens

variable {ι : Type u} {ι' : Type u'} {spec : OracleSpec.{u, v} ι}
  {spec' : OracleSpec.{u', v} ι'} {α : Type v}

/-- Simulating with the one-operation handler of a lens is transport along the lens. -/
theorem simulateQ_ofHandler_ofLens (l : Lens spec.toPFunctor spec'.toPFunctor)
    (oa : OracleComp spec α) :
    simulateQ (QueryImpl.ofHandler (Handler.ofLens l)) oa = oa.mapLens l := by
  rw [simulateQ_ofHandler]
  exact Handler.liftM_ofLens l oa

end ofLens

section queryBound

variable {ι : Type u} {ι' : Type u'} {spec : OracleSpec.{u, v} ι} {spec' : OracleSpec.{u', v} ι'}
  {α : Type v} {B : Type*}

/-- A query bound on `oa`, with validity check and cost read through the lens, bounds
`oa.mapLens l`. This is PolyFun's `IsRollBound.mapLens`. -/
theorem IsQueryBound.mapLens (l : Lens spec.toPFunctor spec'.toPFunctor)
    {canQuery : ι' → B → Prop} {cost : ι' → B → B} {oa : OracleComp spec α} {b : B}
    (h : oa.IsQueryBound b (fun t => canQuery (l.toFunA t)) (fun t => cost (l.toFunA t))) :
    (oa.mapLens l).IsQueryBound b canQuery cost :=
  PFunctor.FreeM.IsRollBound.mapLens l h

/-- When each answer map `l.toFunB t` is surjective, the query bound on `oa.mapLens l` is
equivalent to the query bound on `oa` read through the lens. This is PolyFun's
`isRollBound_mapLens_iff`. -/
theorem isQueryBound_mapLens_iff (l : Lens spec.toPFunctor spec'.toPFunctor)
    (hl : ∀ t, Function.Surjective (l.toFunB t)) {canQuery : ι' → B → Prop}
    {cost : ι' → B → B} {oa : OracleComp spec α} {b : B} :
    (oa.mapLens l).IsQueryBound b canQuery cost ↔
      oa.IsQueryBound b (fun t => canQuery (l.toFunA t)) (fun t => cost (l.toFunA t)) :=
  PFunctor.FreeM.isRollBound_mapLens_iff l hl

/-- Transport along a lens preserves a total query bound. This is PolyFun's
`IsChargeBound.mapLens` for a constant unit charge. -/
theorem IsTotalQueryBound.mapLens (l : Lens spec.toPFunctor spec'.toPFunctor)
    {oa : OracleComp spec α} {n : ℕ} (h : oa.IsTotalQueryBound n) :
    (oa.mapLens l).IsTotalQueryBound n := by
  rw [isTotalQueryBound_iff_isChargeBound] at h ⊢
  exact PFunctor.FreeM.IsChargeBound.mapLens l h

/-- When each answer map `l.toFunB t` is surjective, the total query bounds of `oa` and
`oa.mapLens l` agree. -/
theorem isTotalQueryBound_mapLens_iff (l : Lens spec.toPFunctor spec'.toPFunctor)
    (hl : ∀ t, Function.Surjective (l.toFunB t)) {oa : OracleComp spec α} {n : ℕ} :
    (oa.mapLens l).IsTotalQueryBound n ↔ oa.IsTotalQueryBound n := by
  rw [isTotalQueryBound_iff_isChargeBound, isTotalQueryBound_iff_isChargeBound]
  exact PFunctor.FreeM.isChargeBound_mapLens_iff l hl

/-- A bound on the queries satisfying `p ∘ l.toFunA` bounds the queries of the transported
computation satisfying `p`. This is PolyFun's `IsChargeBound.mapLens` at the charge that counts
the queries satisfying `p`. -/
theorem IsQueryBoundP.mapLens (l : Lens spec.toPFunctor spec'.toPFunctor) {p : ι' → Prop}
    [DecidablePred p] {oa : OracleComp spec α} {n : ℕ}
    (h : oa.IsQueryBoundP (fun t => p (l.toFunA t)) n) :
    (oa.mapLens l).IsQueryBoundP p n :=
  (isQueryBoundP_iff_isChargeBound p _ n).2 <|
    PFunctor.FreeM.IsChargeBound.mapLens l <| (isQueryBoundP_iff_isChargeBound _ oa n).1 h

/-- When each answer map `l.toFunB t` is surjective, the bound on the queries of `oa.mapLens l`
satisfying `p` is equivalent to the bound on the queries of `oa` satisfying `p ∘ l.toFunA`. -/
theorem isQueryBoundP_mapLens_iff (l : Lens spec.toPFunctor spec'.toPFunctor)
    (hl : ∀ t, Function.Surjective (l.toFunB t)) {p : ι' → Prop} [DecidablePred p]
    {oa : OracleComp spec α} {n : ℕ} :
    (oa.mapLens l).IsQueryBoundP p n ↔ oa.IsQueryBoundP (fun t => p (l.toFunA t)) n :=
  (isQueryBoundP_iff_isChargeBound p _ n).trans <|
    (PFunctor.FreeM.isChargeBound_mapLens_iff l hl).trans
      (isQueryBoundP_iff_isChargeBound _ oa n).symm

/-- A predicate-only bound on `oa` at `P ∘ l.toFunA` is a predicate-only bound at `P` on the
transported computation. -/
theorem AllQueriesSatisfy.mapLens (l : Lens spec.toPFunctor spec'.toPFunctor) {P : ι' → Prop}
    {oa : OracleComp spec α} (h : oa.AllQueriesSatisfy fun t => P (l.toFunA t)) :
    (oa.mapLens l).AllQueriesSatisfy P := by
  classical
  exact (allQueriesSatisfy_iff_isChargeBound _ P).2 <|
    PFunctor.FreeM.IsChargeBound.mapLens l <| (allQueriesSatisfy_iff_isChargeBound oa _).1 h

/-- When each answer map `l.toFunB t` is surjective, `oa.mapLens l` satisfies `P` at every query
exactly when `oa` satisfies `P ∘ l.toFunA`. -/
theorem allQueriesSatisfy_mapLens_iff (l : Lens spec.toPFunctor spec'.toPFunctor)
    (hl : ∀ t, Function.Surjective (l.toFunB t)) {P : ι' → Prop} {oa : OracleComp spec α} :
    (oa.mapLens l).AllQueriesSatisfy P ↔ oa.AllQueriesSatisfy fun t => P (l.toFunA t) := by
  rw [allQueriesSatisfy_def, allQueriesSatisfy_def]
  exact isQueryBound_mapLens_iff l hl

/-- A per-index bound is a bound at each index separately. With the per-index charges
`fun t => Pi.single t 1`, this is PolyFun's `isChargeBound_pi_iff`. -/
theorem isPerIndexQueryBound_iff_forall_isQueryBoundP [DecidableEq ι] (oa : OracleComp spec α)
    (qb : ι → ℕ) :
    oa.IsPerIndexQueryBound qb ↔ ∀ t, oa.IsQueryBoundP (· = t) (qb t) := by
  rw [isPerIndexQueryBound_iff_isChargeBound, PFunctor.FreeM.isChargeBound_pi_iff]
  refine forall_congr' fun t => ?_
  rw [isQueryBoundP_iff_isChargeBound]
  simp only [Pi.single_apply, Pi.zero_apply, @eq_comm _ t]

/-- A per-index bound on the transported computation follows from a bound, at each index `t'`,
on the queries of `oa` that the lens sends to `t'`. -/
theorem IsPerIndexQueryBound.mapLens [DecidableEq ι'] (l : Lens spec.toPFunctor spec'.toPFunctor)
    {oa : OracleComp spec α} {qb : ι' → ℕ}
    (h : ∀ t', oa.IsQueryBoundP (fun t => l.toFunA t = t') (qb t')) :
    (oa.mapLens l).IsPerIndexQueryBound qb :=
  (isPerIndexQueryBound_iff_forall_isQueryBoundP _ qb).2 fun t' => IsQueryBoundP.mapLens l (h t')

/-- Along a lens injective on queries, a per-index bound at `qb ∘ l.toFunA` is a per-index bound
at `qb` on the transported computation. -/
theorem IsPerIndexQueryBound.mapLens_of_injective [DecidableEq ι] [DecidableEq ι']
    (l : Lens spec.toPFunctor spec'.toPFunctor) (hl : Function.Injective l.toFunA)
    {oa : OracleComp spec α} {qb : ι' → ℕ} (h : oa.IsPerIndexQueryBound (qb ∘ l.toFunA)) :
    (oa.mapLens l).IsPerIndexQueryBound qb := by
  refine IsPerIndexQueryBound.mapLens l fun t' => ?_
  rw [isPerIndexQueryBound_iff_forall_isQueryBoundP] at h
  by_cases ht : ∃ s, l.toFunA s = t'
  · obtain ⟨s, rfl⟩ := ht
    exact (h s).of_imp fun t hts => hl hts
  · exact (((isQueryBoundP_zero_iff oa fun t => l.toFunA t ≠ t').2
      (allQueriesSatisfy_of_forall (fun t htt => ht ⟨t, htt⟩) oa)).of_imp
        fun t htt => not_not.2 htt).mono (Nat.zero_le _)

end queryBound

end OracleComp

namespace QueryImpl

variable {ι : Type u} {R S : OracleSpec.{u, v} ι} {α : Type v}

/-- Simulating with `relabel e` is transport along `answerLens e`. -/
theorem simulateQ_relabel (e : ∀ input, R input ≃ S input) (program : OracleComp R α) :
    simulateQ (relabel e) program = program.mapLens (answerLens e) :=
  OracleComp.simulateQ_ofHandler_ofLens _ program

end QueryImpl

/-! Regression examples for the lens form of lift equalities. Each proof names only lens lemmas,
so it does not depend on which instance chain typeclass search builds for the lift. -/

section tests

open OracleComp

variable {ι₁ ι₂ ι₃ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
  {spec₃ : OracleSpec ι₃} {α : Type} {m : Type → Type} [Monad m] [LawfulMonad m]

-- Two routes into a nested sum agree because their lenses agree.
example (oa : OracleComp spec₂ α) :
    liftComp (liftComp oa (spec₁ + (spec₂ + spec₃))) (spec₁ + spec₂ + spec₃) =
      liftComp oa (spec₁ + spec₂ + spec₃) := by
  rw [liftComp_liftComp_eq_mapLens, liftComp_eq_mapLens_liftLens]
  congr 1

-- A handler of the ambient sum, pulled back along the lens of a two-step lift.
example (h₁ : QueryImpl spec₁ m) (h₂ : QueryImpl spec₂ m) (h₃ : QueryImpl spec₃ m)
    (oa : OracleComp spec₂ α) :
    simulateQ (h₁ + h₂ + h₃) (liftM oa : OracleComp (spec₁ + spec₂ + spec₃) α) =
      simulateQ h₂ oa := by
  rw [liftM_eq_liftComp_liftM, ← liftComp_eq_liftM, liftComp_liftComp_eq_mapLens,
    OracleComp.simulateQ_mapLens, QueryImpl.comapLens_comp]
  congr 1
  ext t : 1
  simp [liftLens_toFunA, liftLens_toFunB]

end tests
