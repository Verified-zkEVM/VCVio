/-
Copyright (c) 2025 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import VCVio.OracleComp.OracleComp
public import PolyFun.PFunctor.Handler.Instrumentation
public meta import VCVio.Lint.HandlerApply

/-!
# Implementing Oracle Queries in Other Monads

This file defines a type `QueryImpl spec m` to represent implementations
of queries to `spec` in terms of the monad `m`.
It also provides the bridge between explicit `QueryImpl`s and the lightweight
`HasQuery` capability from `VCVio.OracleComp.HasQuery.Basic`.
-/

@[expose] public section

open OracleSpec OracleComp

universe u v w

open scoped OracleSpec.PrimitiveQuery

/-- A monadic handler for the polynomial interface induced by `spec`.

It maps every oracle input `x` to a computation returning an answer of type
`spec.Range x`, and applies like that function: `impl x`. It is a structure, so
`+` on implementations is the sum over the sum specification, and ordinary
functions keep their own operations. The answer type is stated at `spec.Range x`,
the form in which `simp` sees the types of oracle computations;
`QueryImpl.toHandler` is the same data as a `PFunctor.Handler`.

It extends first to `OracleQuery spec` by applying the continuation, then to
`OracleComp spec` by preserving `pure` and `bind`; see `QueryImpl.mapQuery` and
`simulateQ`. -/
structure QueryImpl {ι : Type w} (spec : OracleSpec.{w, u} ι) (m : Type u → Type v) :
    Type (max w v) where
  /-- The computation answering each query. Write `impl x` for `impl.toFun x`. -/
  toFun : (x : spec.Domain) → m (spec.Range x)

namespace QueryImpl

section coercion

universe w'

variable {ι : Type w'} {spec : OracleSpec.{w', u} ι} {m : Type u → Type v}

/-- An implementation applies like the function of its answers. The coercion is the projection
itself, so `impl x` is indexed by the specification alone. -/
instance instCoeFun :
    CoeFun (QueryImpl spec m) (fun _ => (x : spec.Domain) → m (spec.Range x)) where
  coe := toFun

run_meta Lean.Meta.registerCoercion ``toFun (some { numArgs := 4, coercee := 3, type := .coeFun })

initialize_simps_projections QueryImpl (toFun → apply)

/-- Two query implementations are the same if they are the same on all query inputs. -/
@[ext] protected lemma ext {so so' : QueryImpl spec m}
    (h : ∀ x : spec.Domain, so x = so' x) : so = so' := by
  cases so
  cases so'
  exact congrArg mk (funext h)

@[simp] lemma mk_apply (f : (x : spec.Domain) → m (spec.Range x)) (x : spec.Domain) :
    (mk f : QueryImpl spec m) x = f x := rfl

lemma coe_injective : Function.Injective (toFun : QueryImpl spec m → _) :=
  fun _ _ h => QueryImpl.ext (congrFun h)

@[simp] lemma coe_inj {so so' : QueryImpl spec m} : ⇑so = ⇑so' ↔ so = so' :=
  coe_injective.eq_iff

protected lemma congr_fun {so so' : QueryImpl spec m} (h : so = so') (x : spec.Domain) :
    so x = so' x := h ▸ rfl

/-- An implementation as PolyFun's generic handler for the interface of `spec`. -/
def toHandler (so : QueryImpl spec m) : PFunctor.Handler m spec.toPFunctor where
  toFun x := so x

/-- A handler for the interface of `spec` as an implementation of `spec`. -/
def ofHandler (h : PFunctor.Handler m spec.toPFunctor) : QueryImpl spec m where
  toFun x := h x

@[simp] lemma toHandler_apply (so : QueryImpl spec m) (x : spec.Domain) :
    so.toHandler x = so x := rfl

@[simp] lemma ofHandler_apply (h : PFunctor.Handler m spec.toPFunctor) (x : spec.Domain) :
    ofHandler h x = h x := rfl

@[simp] lemma ofHandler_toHandler (so : QueryImpl spec m) : ofHandler so.toHandler = so := rfl

@[simp] lemma toHandler_ofHandler (h : PFunctor.Handler m spec.toPFunctor) :
    (ofHandler h).toHandler = h := rfl

/-- Implementations of `spec` are PolyFun's handlers for the interface of `spec`. -/
def equivHandler : QueryImpl spec m ≃ PFunctor.Handler m spec.toPFunctor where
  toFun := toHandler
  invFun := ofHandler
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma equivHandler_apply (so : QueryImpl spec m) : equivHandler so = so.toHandler := rfl

@[simp] lemma equivHandler_symm_apply (h : PFunctor.Handler m spec.toPFunctor) :
    equivHandler.symm h = ofHandler h := rfl

end coercion

variable {ι} {spec : OracleSpec ι} {m : Type u → Type v} {n : Type u → Type w}

/-- Restrict an implementation of a sum specification to its left component. -/
def restrictLeft {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    (impl : QueryImpl (spec₁ + spec₂) m) : QueryImpl spec₁ m where
  toFun t := impl (Sum.inl t)

/-- Restrict an implementation of a sum specification to its right component. -/
def restrictRight {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    (impl : QueryImpl (spec₁ + spec₂) m) : QueryImpl spec₂ m where
  toFun t := impl (Sum.inr t)

/-- Applying a left restriction is the original implementation on a left input. -/
lemma restrictLeft_apply {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    (impl : QueryImpl (spec₁ + spec₂) m) (t : spec₁.Domain) :
    impl.restrictLeft t = impl (Sum.inl t) := rfl

/-- Applying a right restriction is the original implementation on a right input. -/
lemma restrictRight_apply {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    (impl : QueryImpl (spec₁ + spec₂) m) (t : spec₂.Domain) :
    impl.restrictRight t = impl (Sum.inr t) := rfl

/-- View a concrete query implementation as query capability in the same monad. This is useful
when instantiating a generic `HasQuery` construction directly inside an analysis monad such as
`StateT σ ProbComp` or `WriterT ω (OracleComp spec)`. -/
abbrev toHasQuery (impl : QueryImpl spec m) : HasQuery spec m :=
  ⟨fun t => impl t⟩

@[simp]
lemma toHasQuery_query (impl : QueryImpl spec m) (t : spec.Domain) :
    HasQuery.query (spec := spec) (m := m) (self := toHasQuery impl) t = impl t := rfl

/-- Embed an oracle query into a new functor by applying the implementation to the input value
before applying the continuation of the element. -/
def mapQuery {α} [Functor m] (impl : QueryImpl spec m)
    (q : OracleQuery spec α) : m α := q.cont <$> impl q.input

@[simp] lemma mapQuery_query [Functor m] [LawfulFunctor m] (impl : QueryImpl spec m)
    (t : spec.Domain) : impl.mapQuery (query t) = impl t := by
  simp [mapQuery]

/-- Reduce `mapQuery` on an explicit constructor-form query. Companion to `mapQuery_query`
for queries that arise from `SubSpec`-lift normalization (which produces
`OracleQuery.mk`/anonymous-constructor forms rather than `OracleSpec.query`). -/
@[simp] lemma mapQuery_mk {α} [Functor m] (impl : QueryImpl spec m)
    (t : spec.Domain) (f : spec.Range t → α) :
    impl.mapQuery (OracleQuery.mk t f) = f <$> impl t := rfl

section liftTarget

/-- Lift every answer of an implementation into another monad. This is
`PFunctor.Handler.liftTarget` on the underlying handler (`toHandler_liftTarget`). -/
def liftTarget (n : Type u → Type*) [MonadLiftT m n]
    (impl : QueryImpl spec m) : QueryImpl spec n where
  toFun t := liftM (impl t)

@[simp] lemma liftTarget_apply (n : Type u → Type*) [MonadLiftT m n]
    (impl : QueryImpl spec m) (t : spec.Domain) : impl.liftTarget n t = liftM (impl t) := rfl

lemma toHandler_liftTarget (n : Type u → Type*) [MonadLiftT m n] (impl : QueryImpl spec m) :
    (impl.liftTarget n).toHandler = impl.toHandler.liftTarget n := rfl

/-- Lifting an implementation to the original monad has no effect. -/
@[simp] lemma liftTarget_self (impl : QueryImpl spec m) :
    impl.liftTarget m = impl := rfl

@[simp] lemma mapQuery_liftTarget {α} (n : Type u → Type w)
    [Monad m] [LawfulMonad m] [Monad n] [LawfulMonad n] [MonadLiftT m n]
    [LawfulMonadLiftT m n] (impl : QueryImpl spec m) (q : OracleQuery spec α) :
    (impl.liftTarget n).mapQuery q = liftM (impl.mapQuery q) := by
  simp [mapQuery]

end liftTarget

section id

/-- Identity implementation for queries, sending `q : OracleQuery spec α` to itself. -/
protected def id (spec : OracleSpec ι) :
    QueryImpl spec (OracleQuery spec) := ⟨query⟩

@[simp] lemma id_apply {spec : OracleSpec ι} (t : spec.Domain) :
    QueryImpl.id spec t = query t := rfl

@[simp] lemma mapQuery_id {α} {spec : OracleSpec ι} (q : OracleQuery spec α) :
    (QueryImpl.id spec).mapQuery q = q := rfl

/-- Version of `QueryImpl.id` that automatically lifts into `OracleComp spec` rather than
just implementing queries in the lower level `OracleQuery spec` monad -/
protected def id' {ι} (spec : OracleSpec ι) :
    QueryImpl spec (OracleComp spec) := QueryImpl.liftTarget _ (QueryImpl.id spec)

@[simp] lemma id'_apply {spec : OracleSpec ι} (t : spec.Domain) :
    QueryImpl.id' spec t = liftM (query t) := by
  simp [QueryImpl.id']

@[simp] lemma mapQuery_id' {α} {spec : OracleSpec ι} (q : OracleQuery spec α) :
    (QueryImpl.id' spec).mapQuery q = q := by
  simp only [mapQuery, id'_apply]
  rw [← OracleComp.liftM_map]
  exact congrArg OracleComp.lift (mapQuery_id q)

end id

section ofLift

/-- Given that queries in `spec` lift to the monad `m` we get an implementation via lifting.
For `m = OracleComp spec` this is `QueryImpl.id' spec` (`ofLift_eq_id'`), which is the spelling to
use there. -/
def ofLift (spec : OracleSpec ι) (m : Type u → Type v)
    [MonadLiftT (OracleQuery spec) m] : QueryImpl spec m where
  toFun (t : spec.Domain) := liftM (query t)

@[simp] lemma ofLift_apply (spec : OracleSpec ι) (m : Type u → Type v)
    [MonadLiftT (OracleQuery spec) m] (t : spec.Domain) : ofLift spec m t = liftM (query t) := rfl

@[simp] lemma mapQuery_ofLift {α} (spec : OracleSpec ι) (m : Type u → Type v)
    [Functor m] [MonadLiftT (OracleQuery spec) m] (q : OracleQuery spec α) :
    (ofLift spec m).mapQuery q = q.cont <$> liftM (query q.input) := by
  simp [mapQuery]

@[simp] lemma ofLift_eq_id : ofLift spec (OracleQuery spec) = QueryImpl.id spec := rfl

@[simp] lemma ofLift_eq_id' : ofLift spec (OracleComp spec) = QueryImpl.id' spec := by
  ext t : 1
  simp

end ofLift

section ofFn

/-- View a function from oracle inputs to outputs as an implementation in the `Id` monad.
Can be used to run a computation to get a specific value. -/
def ofFn (f : (t : spec.Domain) → spec.Range t) :
    QueryImpl spec Id := ⟨f⟩

@[simp] lemma ofFn_apply (f : (t : spec.Domain) → spec.Range t)
    (t : spec.Domain) : ofFn f t = f t := rfl

@[simp] lemma mapQuery_ofFn {α} (f : (t : spec.Domain) → spec.Range t)
    (q : OracleQuery spec α) : (ofFn f).mapQuery q = q.cont (f q.input) := rfl

end ofFn

section ofFn?

/-- Version of `ofFn` that allows queries to fail to return a value. -/
def ofFn? (f : (t : spec.Domain) → Option (spec.Range t)) :
    QueryImpl spec Option := ⟨f⟩

@[simp] lemma ofFn?_apply (f : (t : spec.Domain) → Option (spec.Range t))
    (t : spec.Domain) : ofFn? f t = f t := rfl

@[simp] lemma mapQuery_ofFn? {α} (f : (t : spec.Domain) → Option (spec.Range t))
    (q : OracleQuery spec α) : (ofFn? f).mapQuery q = (f q.input).map q.cont := rfl

end ofFn?

/-- The implementation of `[]ₒ` in any monad. The specification has no queries, so there is
nothing to answer. -/
protected def empty {m : Type u → Type v} : QueryImpl emptySpec.{w, u} m := ⟨fun t => PEmpty.elim t⟩

@[simp] lemma empty_apply {m : Type u → Type v} (t : emptySpec.{w, u}.Domain) :
    (QueryImpl.empty : QueryImpl emptySpec.{w, u} m) t = PEmpty.elim t := rfl

/-- Implement a single oracle as evaluation of a `Polynomial`. -/
@[reducible] def ofPolynomial {R} [Semiring R] (p : Polynomial R) :
    QueryImpl (R →ₒ R) Id :=
  .ofFn fun t : R => p.eval t

/-- Implement a single oracle as the evaluation of an `MvPolynomial. -/
@[reducible] noncomputable def ofMvPolynomial {R σ} [CommSemiring R] (p : MvPolynomial σ R) :
    QueryImpl ((σ → R) →ₒ R) Id :=
  .ofFn fun t : σ → R => p.eval t

/-- Implement a single oracle as indexing into a `Vector`. -/
@[reducible] def ofVector {α n} (v : Vector α n) :
    QueryImpl (Fin n →ₒ α) Id :=
  .ofFn fun t : Fin n => v[t]

/-- Oracle context for ability to query elements of a vector `v`. -/
@[reducible] def ofListVector {α n} (v : List.Vector α n) :
    QueryImpl (Fin n →ₒ α) Id :=
  .ofFn fun t : Fin n => v[t]

end QueryImpl

namespace HasQuery

variable {ι} {spec : OracleSpec ι} {m : Type u → Type v}

/-- Repackage `HasQuery` as a `QueryImpl`, for APIs that still consume explicit oracle
implementations. -/
def toQueryImpl [HasQuery spec m] : QueryImpl spec m where
  toFun t := HasQuery.query t

@[simp]
lemma toQueryImpl_apply [HasQuery spec m] (t : spec.Domain) :
    toQueryImpl (spec := spec) (m := m) t = HasQuery.query (spec := spec) (m := m) t := rfl

/-- On `OracleComp spec`, `HasQuery.toQueryImpl` is the identity handler `QueryImpl.id'`.

Not `@[simp]`: in definitions where `toQueryImpl.liftTarget` appears inside a simplifying
unfold, the rewrite `toQueryImpl → id' = liftTarget _ (id _)`
nests `liftTarget`s and triggers unbounded depth. Use via explicit `rw` instead. -/
lemma toQueryImpl_eq_id' :
    (toQueryImpl : QueryImpl spec (OracleComp spec)) = QueryImpl.id' spec := by
  ext t : 1
  simp

end HasQuery
