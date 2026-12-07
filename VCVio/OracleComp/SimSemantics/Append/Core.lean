/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.OracleComp.SimSemantics.QueryImpl.Basic
public import VCVio.OracleComp.SimSemantics.SimulateQ
public import VCVio.OracleComp.SimSemantics.QueryImpl.Constructions.Core
public import VCVio.OracleComp.Coercions.Add.Basic

/-!
# Sums of Query Handlers

This file defines the sum `impl₁ + impl₂ : QueryImpl (spec₁ + spec₂) m` of two handlers with the
same target monad. It answers a query `.inl t` with `impl₁ t` and a query `.inr t` with
`impl₂ t`. Use it to give a computation several oracles, each with its own handler: a
computation over `spec₁ + spec₂` run under `impl₁ + impl₂` sends each query to the handler of its
summand. `QueryImpl.addLift` adds two handlers whose target monads differ, after lifting both into
a common monad. `spec.passthrough + impl` answers the `spec` queries by making the same queries
to the ambient oracles and answers the other queries with `impl`.

The routing lemmas reduce `simulateQ (impl₁ + impl₂)` on a computation lifted from one summand to
the simulation by that summand's handler alone.

## Main definitions

* `impl₁ + impl₂` (`QueryImpl.add`): the handler of `spec₁ + spec₂` that answers left queries with
  `impl₁` and right queries with `impl₂`.
* `QueryImpl.addLift impl₁ impl₂`: `impl₁.liftTarget r + impl₂.liftTarget r`, the sum of two
  handlers in different monads `m` and `n` that both lift into `r`.
* `OracleSpec.passthrough spec`, of type `QueryImpl.Passthrough spec`: passes the `spec` queries
  through unchanged. `spec.passthrough + impl` is `(QueryImpl.id' spec).liftTarget m + impl`.

## Main statements

* `QueryImpl.add_apply_inl`, `QueryImpl.add_apply_inr`: the sum on a left and on a right query.
* `QueryImpl.passthrough_add`: `spec.passthrough + impl` in terms of `QueryImpl.id'`.
* `QueryImpl.simulateQ_add_liftComp_left`, `QueryImpl.simulateQ_add_liftM_left`: a computation
  over `spec₁` lifted into `spec₁ + spec₂` is simulated by `impl₁ + impl₂` as by `impl₁`; the
  `_right` versions do the same for `spec₂`.
* `QueryImpl.simulateQ_addLift_liftM_left`: the same for `QueryImpl.addLift`, with the result
  lifted into the common monad.
* `QueryImpl.simulateQ_liftComp_left_eq_of_apply`: the same for any handler of the sum that agrees
  with `impl₁` on left queries.
* `QueryImpl.simulateQ_liftM_eq_of_query`: a lifted computation is simulated by `impl` as by
  `impl₁` when the two agree on each lifted query.

## Implementation notes

`simp` normalizes `liftComp` to `liftM` (`OracleComp.liftComp_eq_liftM`). The `liftComp`-keyed
routing lemmas therefore do not fire inside `simp`. Their `liftM`-keyed forms
`simulateQ_add_liftM_left` and `simulateQ_add_liftM_right` are not `@[simp]` and must be passed
to `simp` explicitly. The routing lemmas `simulateQ_add_add_liftM_*` for the right-nested layout
`spec + (spec₁ + spec₂)` are `@[simp]`.
-/

public section

universe u v w

namespace QueryImpl

variable {ι₁ ι₂} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂} {m n r : Type u → Type*}

/-- The sum of two handlers in the same monad: it answers a query `.inl t` with `impl₁ t` and a
query `.inr t` with `impl₂ t`. The notation `impl₁ + impl₂` is this definition
(`QueryImpl.add_eq_hAdd`). `QueryImpl.addLift` lifts two handlers in different monads into a
common monad before adding them. -/
@[expose] protected def add (impl₁ : QueryImpl spec₁ m) (impl₂ : QueryImpl spec₂ m) :
    QueryImpl (spec₁ + spec₂) m where
  toFun
  | .inl t => impl₁ t
  | .inr t => impl₂ t

/-- Add two `QueryImpl` to get an implementation on the sum of the two `OracleSpec`. -/
instance instHAdd :
    HAdd (QueryImpl spec₁ m) (QueryImpl spec₂ m) (QueryImpl (spec₁ + spec₂) m) where
  hAdd := QueryImpl.add

/-- The `HAdd` notation for handlers is `QueryImpl.add`. Proofs in other modules rewrite with this
lemma instead of unfolding the instance, which would need stronger reducibility. -/
lemma add_eq_hAdd (impl₁ : QueryImpl spec₁ m) (impl₂ : QueryImpl spec₂ m) :
    QueryImpl.add impl₁ impl₂ = impl₁ + impl₂ := rfl

/-- Applied to a query, the explicit sum is the `+` sum, whose lemmas then apply. -/
lemma add_apply_eq (impl₁ : QueryImpl spec₁ m) (impl₂ : QueryImpl spec₂ m)
    (t : OracleSpec.Domain (spec₁ + spec₂)) : QueryImpl.add impl₁ impl₂ t = (impl₁ + impl₂) t :=
  rfl

lemma add_apply (impl₁ : QueryImpl spec₁ m) (impl₂ : QueryImpl spec₂ m)
    (t : OracleSpec.Domain (spec₁ + spec₂)) : (impl₁ + impl₂) t =
      match t with | .inl t => impl₁ t | .inr t => impl₂ t := rfl

@[simp, grind =] lemma add_apply_inl (impl₁ : QueryImpl spec₁ m) (impl₂ : QueryImpl spec₂ m)
    (t : spec₁.Domain) : (impl₁ + impl₂) (.inl t) = impl₁ t := rfl

@[simp, grind =] lemma add_apply_inr (impl₁ : QueryImpl spec₁ m) (impl₂ : QueryImpl spec₂ m)
    (t : spec₂.Domain) : (impl₁ + impl₂) (.inr t) = impl₂ t := rfl

/-- The sum of two handlers in different monads `m` and `n`: both are lifted into the common
monad `r` with `QueryImpl.liftTarget` and then added. -/
@[expose] def addLift {ι₁ ι₂} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    {m n r : Type u → Type*} [MonadLiftT m r] [MonadLiftT n r]
    (impl₁ : QueryImpl spec₁ m) (impl₂ : QueryImpl spec₂ n) : QueryImpl (spec₁ + spec₂) r :=
  (impl₁.liftTarget r) + (impl₂.liftTarget r)

@[simp, grind =] lemma addLift_def {ι₁ ι₂} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    {m n r : Type u → Type*} [MonadLiftT m r] [MonadLiftT n r]
    (impl₁ : QueryImpl spec₁ m) (impl₂ : QueryImpl spec₂ n) :
    (impl₁.addLift impl₂ : QueryImpl (spec₁ + spec₂) r) =
      (impl₁.liftTarget r) + (impl₂.liftTarget r) := rfl

/-! ## Passing queries through unchanged -/

/-- The handler that answers each query in `spec` by making the same query to the ambient
oracles, written `spec.passthrough`. It carries no data: in `spec.passthrough + impl` the target
monad is read off `impl`, and on its own it coerces to `(QueryImpl.id' spec).liftTarget m` for
whichever `m` the context expects.

Definitions of games and experiments use this spelling. Proofs work with the `QueryImpl.id'` form
that `QueryImpl.passthrough_add` rewrites it to. -/
structure Passthrough {ι : Type*} (spec : OracleSpec.{_, u} ι) : Type where
  mk ::

/-- Extend `impl` to `spec₁ + spec₂` by passing the `spec₁` queries through unchanged. The
target monad comes from `impl`, so it never has to be written out. -/
instance {ι₁ ι₂ : Type*} {spec₁ : OracleSpec.{_, u} ι₁} {spec₂ : OracleSpec.{_, u} ι₂}
    {m : Type u → Type v} [MonadLiftT (OracleComp spec₁) m] :
    HAdd (Passthrough spec₁) (QueryImpl spec₂ m) (QueryImpl (spec₁ + spec₂) m) where
  hAdd _ impl := (QueryImpl.id' spec₁).liftTarget m + impl

instance {ι : Type*} {spec : OracleSpec.{_, u} ι} {m : Type u → Type v}
    [MonadLiftT (OracleComp spec) m] : CoeTail (Passthrough spec) (QueryImpl spec m) where
  coe _ := (QueryImpl.id' spec).liftTarget m

/-- `spec.passthrough + impl` is the sum of `impl` with the identity handler lifted to the target
monad, so the lemmas about `+`, `liftTarget` and `QueryImpl.id'` apply to it. -/
@[simp] lemma passthrough_add {ι₁ ι₂ : Type*} {spec₁ : OracleSpec.{_, u} ι₁}
    {spec₂ : OracleSpec.{_, u} ι₂} {m : Type u → Type v} [MonadLiftT (OracleComp spec₁) m]
    (p : Passthrough spec₁) (impl : QueryImpl spec₂ m) :
    p + impl = (QueryImpl.id' spec₁).liftTarget m + impl := rfl

section simulateQ_add_liftComp

variable {ι₁' ι₂'}
  {spec₁' : OracleSpec ι₁'} {spec₂' : OracleSpec ι₂'}
  {α : Type u} {m' : Type u → Type v} [Monad m'] [LawfulMonad m']
  (impl₁' : QueryImpl spec₁' m') (impl₂' : QueryImpl spec₂' m')

/-- Simulating a query-level lift from the left summand routes it to the left
implementation. -/
lemma simulateQ_add_liftM_query_left (t : spec₁'.Domain) :
    simulateQ (impl₁' + impl₂')
      (liftM (spec₁'.query t) : OracleComp (spec₁' + spec₂') _) =
    impl₁' t := by
  rw [OracleComp.liftM_eq_liftM_liftM, OracleQuery.liftM_add_left_query,
    simulateQ_spec_query, QueryImpl.add_apply_inl]

/-- Simulating a query-level lift from the right summand routes it to the right
implementation. -/
lemma simulateQ_add_liftM_query_right (t : spec₂'.Domain) :
    simulateQ (impl₁' + impl₂')
      (liftM (spec₂'.query t) : OracleComp (spec₁' + spec₂') _) =
    impl₂' t := by
  rw [OracleComp.liftM_eq_liftM_liftM, OracleQuery.liftM_add_right_query,
    simulateQ_spec_query, QueryImpl.add_apply_inr]

/-- A query formed directly against the sum specification routes to its left handler. -/
@[grind =]
lemma simulateQ_add_query_left (t : spec₁'.Domain) :
    simulateQ (impl₁' + impl₂')
        (liftM ((spec₁' + spec₂').query (Sum.inl t))) =
      impl₁' t := by
  rw [simulateQ_spec_query, QueryImpl.add_apply_inl]

/-- A query formed directly against the sum specification routes to its right handler. -/
@[grind =]
lemma simulateQ_add_query_right (t : spec₂'.Domain) :
    simulateQ (impl₁' + impl₂')
        (liftM ((spec₁' + spec₂').query (Sum.inr t))) =
      impl₂' t := by
  rw [simulateQ_spec_query, QueryImpl.add_apply_inr]

/-- A query to the left component of a sum handler routes to that component before its
continuation is simulated. -/
lemma simulateQ_add_query_bind_left (t : spec₁'.Domain)
    (k : (spec₁' + spec₂').Range (Sum.inl t) → OracleComp (spec₁' + spec₂') α) :
    simulateQ (impl₁' + impl₂')
        (liftM ((spec₁' + spec₂').query (Sum.inl t)) >>= k) =
      impl₁' t >>= fun u => simulateQ (impl₁' + impl₂') (k u) := by
  rw [simulateQ_bind, simulateQ_add_query_left]
  congr 1

/-- A query to the right component of a sum handler routes to that component before its
continuation is simulated. -/
lemma simulateQ_add_query_bind_right (t : spec₂'.Domain)
    (k : (spec₁' + spec₂').Range (Sum.inr t) → OracleComp (spec₁' + spec₂') α) :
    simulateQ (impl₁' + impl₂')
        (liftM ((spec₁' + spec₂').query (Sum.inr t)) >>= k) =
      impl₂' t >>= fun u => simulateQ (impl₁' + impl₂') (k u) := by
  rw [simulateQ_bind, simulateQ_add_query_right]
  congr 1

/-- A computation over the left summand, lifted into the sum with `liftComp`, is simulated by
`impl₁' + impl₂'` as by `impl₁'` alone.

Also `@[grind =]`: without it, bare `grind` on a routed `simulateQ (impl₁ + impl₂)` goal over a
lifted computation saturates (times out) instead of failing fast; with it, the shape closes. -/
@[grind =]
lemma simulateQ_add_liftComp_left (oa : OracleComp spec₁' α) :
    simulateQ (impl₁' + impl₂') (OracleComp.liftComp oa (spec₁' + spec₂')) =
      simulateQ impl₁' oa := by
  rw [OracleComp.liftComp_def, ← simulateQ_compose]
  congr 1 with t
  exact simulateQ_add_liftM_query_left impl₁' impl₂' t

/-- A computation over the right summand, lifted into the sum with `liftComp`, is simulated by
`impl₁' + impl₂'` as by `impl₂'` alone. -/
@[grind =]
lemma simulateQ_add_liftComp_right (ob : OracleComp spec₂' α) :
    simulateQ (impl₁' + impl₂') (OracleComp.liftComp ob (spec₁' + spec₂')) =
      simulateQ impl₂' ob := by
  rw [OracleComp.liftComp_def, ← simulateQ_compose]
  congr 1 with t
  exact simulateQ_add_liftM_query_right impl₁' impl₂' t

/-- `HasQuery.toQueryImpl`-keyed form of `simulateQ_add_liftComp_left`: a computation over the
left summand, embedded in the sum through its query capability, is simulated by the left handler
alone. -/
lemma simulateQ_add_simulateQ_toQueryImpl_left (oa : OracleComp spec₁' α) :
    simulateQ (impl₁' + impl₂') (simulateQ
      (HasQuery.toQueryImpl (spec := spec₁') (m := OracleComp (spec₁' + spec₂'))) oa) =
    simulateQ impl₁' oa :=
  simulateQ_add_liftComp_left impl₁' impl₂' oa

/-- `liftM`-normal-form companion of `simulateQ_add_liftComp_left`. Because `liftComp_eq_liftM`
normalizes `liftComp → liftM` under `simp`, the `liftComp`-keyed lemma never fires inside `simp`;
this `liftM`-keyed form is what `simp` actually needs.

Deliberately **not** `@[simp]`: as a global rule it shifts the normal form of `simulateQ` over an
added handler applied to a lifted-in computation, which pre-empts and breaks proofs that manage
that reduction themselves. Pass it explicitly, e.g.
`simp [myHandler, simulateQ_add_liftM_left, simulateQ_toQueryImpl]`. -/
lemma simulateQ_add_liftM_left (oa : OracleComp spec₁' α) :
    simulateQ (impl₁' + impl₂') (liftM oa : OracleComp (spec₁' + spec₂') α) =
      simulateQ impl₁' oa := by
  rw [← OracleComp.liftComp_eq_liftM]
  exact simulateQ_add_liftComp_left impl₁' impl₂' oa

/-- `liftM`-normal-form companion of `simulateQ_add_liftComp_right`; opt-in, see
`simulateQ_add_liftM_left`. -/
lemma simulateQ_add_liftM_right (ob : OracleComp spec₂' α) :
    simulateQ (impl₁' + impl₂') (liftM ob : OracleComp (spec₁' + spec₂') α) =
      simulateQ impl₂' ob := by
  rw [← OracleComp.liftComp_eq_liftM]
  exact simulateQ_add_liftComp_right impl₁' impl₂' ob

/-- If a handler `impl` of the sum answers every left query `.inl t` as `impl₁` answers `t`, then a
computation over the left summand, lifted into the sum, is simulated by `impl` as by `impl₁`. -/
lemma simulateQ_liftComp_left_eq_of_apply
    (impl : QueryImpl (spec₁' + spec₂') m') (impl₁ : QueryImpl spec₁' m')
    (h : ∀ t, impl (Sum.inl t) = impl₁ t) (oa : OracleComp spec₁' α) :
    simulateQ impl (OracleComp.liftComp oa (spec₁' + spec₂')) =
      simulateQ impl₁ oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t k ih =>
      rw [OracleComp.liftComp_bind, simulateQ_bind, simulateQ_bind]
      have hq :
          simulateQ impl
            (OracleComp.liftComp
              (liftM (spec₁'.query t) : OracleComp spec₁' (spec₁'.Range t))
              (spec₁' + spec₂')) = impl₁ t := by
        rw [OracleComp.liftComp_query]
        simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
        rw [OracleComp.liftM_eq_liftM_liftM, OracleQuery.liftM_add_left_query,
          simulateQ_spec_query, h]
      rw [hq, simulateQ_spec_query]
      exact bind_congr ih

/-- If a handler `impl` of the sum answers every right query `.inr t` as `impl₂` answers `t`, then
a computation over the right summand, lifted into the sum, is simulated by `impl` as by
`impl₂`. -/
lemma simulateQ_liftComp_right_eq_of_apply
    (impl : QueryImpl (spec₁' + spec₂') m') (impl₂ : QueryImpl spec₂' m')
    (h : ∀ t, impl (Sum.inr t) = impl₂ t) (oa : OracleComp spec₂' α) :
    simulateQ impl (OracleComp.liftComp oa (spec₁' + spec₂')) =
      simulateQ impl₂ oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t k ih =>
      rw [OracleComp.liftComp_bind, simulateQ_bind, simulateQ_bind]
      have hq :
          simulateQ impl
            (OracleComp.liftComp
              (liftM (spec₂'.query t) : OracleComp spec₂' (spec₂'.Range t))
              (spec₁' + spec₂')) = impl₂ t := by
        rw [OracleComp.liftComp_query]
        simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
        rw [OracleComp.liftM_eq_liftM_liftM, OracleQuery.liftM_add_right_query,
          simulateQ_spec_query, h]
      rw [hq, simulateQ_spec_query]
      exact bind_congr ih

end simulateQ_add_liftComp

/-- Simulating the trivial `HasQuery.toQueryImpl` handler back into `OracleComp spec` is the
identity (the composite of `HasQuery.toQueryImpl_eq_id'` and `simulateQ_id'`).

Like `toQueryImpl_eq_id'`, this is deliberately **not** `@[simp]`: globally it lets `simulateQ`
of a `toQueryImpl.liftTarget` handler fully reduce, which can re-enable a backward
induction-hypothesis rewrite and diverge. Pass it explicitly to `simp` (alongside the
opaque handler definition) to discharge a lifted-in computation, e.g.
`simp [myHandler, simulateQ_toQueryImpl]`. Of the lemmas such a reduction also needs,
`simulateQ_liftTarget` is `@[simp]` and fires on its own, while `simulateQ_add_liftM_left` and
`simulateQ_add_liftM_right` are not `@[simp]`. -/
lemma simulateQ_toQueryImpl {ι : Type*} {spec : OracleSpec ι} {α : Type u}
    (mx : OracleComp spec α) :
    simulateQ (HasQuery.toQueryImpl : QueryImpl spec (OracleComp spec)) mx = mx := by
  rw [HasQuery.toQueryImpl_eq_id', simulateQ_id']

section simulateQ_liftM

variable {ι₁' ι₂'}
  {spec₁' : OracleSpec ι₁'} {spec₂' : OracleSpec ι₂'}
  {α : Type u} {m' : Type u → Type v} [Monad m'] [LawfulMonad m']
  [MonadLiftT (OracleComp spec₁') (OracleComp spec₂')]
  [LawfulMonadLiftT (OracleComp spec₁') (OracleComp spec₂')]

/-- Let `oa` be a computation over `spec₁'`, lifted into `OracleComp spec₂'` by any lawful lift.
If simulating each lifted query `t` with `impl` gives `impl₁ t`, then simulating the lifted `oa`
with `impl` is simulating `oa` with `impl₁`. -/
lemma simulateQ_liftM_eq_of_query
    (impl : QueryImpl spec₂' m') (impl₁ : QueryImpl spec₁' m')
    (h : ∀ t, simulateQ impl
      (liftM (liftM (spec₁'.query t) :
        OracleComp spec₁' (spec₁'.Range t)) :
        OracleComp spec₂' (spec₁'.Range t)) = impl₁ t)
    (oa : OracleComp spec₁' α) :
    simulateQ impl (liftM oa : OracleComp spec₂' α) =
      simulateQ impl₁ oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t k ih =>
      rw [liftM_bind, simulateQ_bind, simulateQ_bind, h t, simulateQ_spec_query]
      exact bind_congr ih

end simulateQ_liftM

section simulateQ_add_add_liftM

/-! ### Query routing through a right-nested sum implementation

Routing lemmas for the `spec + (spec₁ + spec₂)` layout used by stateless protocol
simulation oracles, for example a base spec plus a pair of message and statement oracle
families. A single query lifted from one component resolves under `simulateQ` to the handler at
the routed index. The query may be lifted at the *query* level (`OracleQuery`) or be embedded
first in its own *computation* monad (`OracleComp`, the shape that reusable query helpers
produce).

Each left-hand side spells the canonical `MonadLiftT` chain that typeclass resolution
synthesizes for that lift (through the intermediate `spec + spec₂` etc.), which is what
lets these fire by `simp` on goals produced by elaborated protocol definitions. All six
reduce through `simulateQ_spec_query` after the component lift is re-expressed as the
canonical embedded query at its routed index. -/

variable {ι' ι₁' ι₂'} {spec : OracleSpec ι'} {spec₁ : OracleSpec ι₁'}
  {spec₂ : OracleSpec ι₂'} {m' : Type u → Type v} [Monad m'] [LawfulMonad m']
  (implA : QueryImpl spec m') (implB : QueryImpl (spec₁ + spec₂) m')

@[simp]
lemma simulateQ_add_add_liftM_query_base (t : spec.Domain) :
    simulateQ (implA + implB)
      (liftM (spec.query t) : OracleComp (spec + (spec₁ + spec₂)) (spec.Range t)) =
      implA t := by
  exact simulateQ_add_liftM_query_left implA implB t

@[simp]
lemma simulateQ_add_add_liftM_query_left (t : spec₁.Domain) :
    simulateQ (implA + implB)
      (liftM (spec₁.query t) : OracleComp (spec + (spec₁ + spec₂)) (spec₁.Range t)) =
      implB (Sum.inl t) := by
  rw [OracleComp.liftM_eq_liftM_liftM,
    OracleQuery.liftM_eq_liftM_liftM (spec₂ := spec₁ + spec₂),
    OracleQuery.liftM_add_left_query, OracleQuery.liftM_add_right_query,
    simulateQ_spec_query, QueryImpl.add_apply_inr]

@[simp]
lemma simulateQ_add_add_liftM_query_right (t : spec₂.Domain) :
    simulateQ (implA + implB)
      (liftM (spec₂.query t) : OracleComp (spec + (spec₁ + spec₂)) (spec₂.Range t)) =
      implB (Sum.inr t) := by
  rw [OracleComp.liftM_eq_liftM_liftM,
    OracleQuery.liftM_eq_liftM_liftM (spec₂ := spec₁ + spec₂),
    OracleQuery.liftM_add_right_query, OracleQuery.liftM_add_right_query,
    simulateQ_spec_query, QueryImpl.add_apply_inr]

@[simp]
lemma simulateQ_add_add_liftM_comp_base (t : spec.Domain) :
    simulateQ (implA + implB)
      (liftM (liftM (spec.query t) : OracleComp spec (spec.Range t)) :
        OracleComp (spec + (spec₁ + spec₂)) (spec.Range t)) =
      implA t := by
  rw [← OracleComp.liftComp_eq_liftM, simulateQ_add_liftComp_left,
    simulateQ_spec_query]

@[simp]
lemma simulateQ_add_add_liftM_comp_left (t : spec₁.Domain) :
    simulateQ (implA + implB)
      (liftM (liftM (spec₁.query t) : OracleComp spec₁ (spec₁.Range t)) :
        OracleComp (spec + (spec₁ + spec₂)) (spec₁.Range t)) =
      implB (Sum.inl t) := by
  rw [OracleComp.liftM_eq_liftComp_liftM (superSpec := spec₁ + spec₂),
    simulateQ_add_liftComp_right, ← OracleComp.liftComp_eq_liftM,
    OracleComp.liftComp_query]
  simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
  rw [OracleComp.liftM_eq_liftM_liftM, OracleQuery.liftM_add_left_query,
    simulateQ_spec_query]

@[simp]
lemma simulateQ_add_add_liftM_comp_right (t : spec₂.Domain) :
    simulateQ (implA + implB)
      (liftM (liftM (spec₂.query t) : OracleComp spec₂ (spec₂.Range t)) :
        OracleComp (spec + (spec₁ + spec₂)) (spec₂.Range t)) =
      implB (Sum.inr t) := by
  rw [OracleComp.liftM_eq_liftComp_liftM (superSpec := spec₁ + spec₂),
    simulateQ_add_liftComp_right, ← OracleComp.liftComp_eq_liftM,
    OracleComp.liftComp_query]
  simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
  rw [OracleComp.liftM_eq_liftM_liftM, OracleQuery.liftM_add_right_query,
    simulateQ_spec_query]

end simulateQ_add_add_liftM

section simulateQ_liftM_query_tests

/-! Unit tests: a query lifted from a component of a sum spec routes through a sum
handler by `simp` alone, via the `simulateQ_add_add_liftM_*` routing lemmas.
The shape `spec + (spec₁ + spec₂)` with an `addLift`ed pair is the layout of oracle-reduction
verifiers. -/

variable {ι} {spec : OracleSpec ι} [Monad m] [LawfulMonad m]

example (impl : QueryImpl spec m) (impl₁ : QueryImpl spec₁ m) (impl₂ : QueryImpl spec₂ m)
    (t : spec₁.Domain) :
    simulateQ (impl + (impl₁ + impl₂))
      (liftM (spec₁.query t) : OracleComp (spec + (spec₁ + spec₂)) (spec₁.Range t)) =
      impl₁ t := by
  simp

example (impl : QueryImpl spec m) (impl₁ : QueryImpl spec₁ m) (impl₂ : QueryImpl spec₂ m)
    (t : spec₂.Domain) :
    simulateQ (impl + (impl₁ + impl₂))
      (liftM (spec₂.query t) : OracleComp (spec + (spec₁ + spec₂)) (spec₂.Range t)) =
      impl₂ t := by
  simp

example {src₀ src : Type u → Type*} [Monad src₀] [Monad src] [MonadLiftT src₀ m]
    [MonadLiftT src m]
    (impl : QueryImpl spec src₀) (impl₁ : QueryImpl spec₁ src) (impl₂ : QueryImpl spec₂ src)
    (t : spec₂.Domain) :
    simulateQ (impl.addLift (impl₁.add impl₂) : QueryImpl (spec + (spec₁ + spec₂)) m)
      (liftM (spec₂.query t) : OracleComp (spec + (spec₁ + spec₂)) (spec₂.Range t)) =
      liftM (impl₂ t) := by
  simp [QueryImpl.add]

-- computation-level lifts (query helpers defined in their own `OracleComp` monad)
example (impl : QueryImpl spec m) (impl₁ : QueryImpl spec₁ m) (impl₂ : QueryImpl spec₂ m)
    (t : spec₂.Domain) :
    simulateQ (impl + (impl₁ + impl₂))
      (liftM (liftM (spec₂.query t) : OracleComp spec₂ (spec₂.Range t)) :
        OracleComp (spec + (spec₁ + spec₂)) (spec₂.Range t)) =
      impl₂ t := by
  simp

example {src₀ src : Type u → Type*} [Monad src₀] [Monad src] [MonadLiftT src₀ m]
    [MonadLiftT src m]
    (impl : QueryImpl spec src₀) (impl₁ : QueryImpl spec₁ src) (impl₂ : QueryImpl spec₂ src)
    (t : spec₁.Domain) :
    simulateQ (impl.addLift (impl₁.add impl₂) : QueryImpl (spec + (spec₁ + spec₂)) m)
      (liftM (liftM (spec₁.query t) : OracleComp spec₁ (spec₁.Range t)) :
        OracleComp (spec + (spec₁ + spec₂)) (spec₁.Range t)) =
      liftM (impl₁ t) := by
  simp [QueryImpl.add]

end simulateQ_liftM_query_tests

section simulateQ_addLift_liftM

/-! ### Routing through a two-way `addLift` whose components live in different monads

`addLift` lifts each component handler into a shared target, so a computation lifted from one
summand resolves to that component's simulation, re-lifted into the target. Stated with the two
sources in *distinct* monads `source₁` / `source₂`: that is the shape oracle-reduction verifiers
produce, where a base-spec handler and a message-oracle handler are combined into one target. -/

variable {target : Type u → Type*} [Monad target] [LawfulMonad target]
  {source₁ source₂ : Type u → Type*}

/-- A computation lifted from the left summand routes to the left component of an `addLift`,
leaving its simulation lifted into the target. -/
lemma simulateQ_addLift_liftM_left [Monad source₁] [LawfulMonad source₁]
    [MonadLiftT source₁ target] [LawfulMonadLiftT source₁ target] [MonadLiftT source₂ target]
    (impl₁ : QueryImpl spec₁ source₁) (impl₂ : QueryImpl spec₂ source₂)
    {α : Type u} (x : OracleComp spec₁ α) :
    simulateQ (QueryImpl.addLift impl₁ impl₂ : QueryImpl (spec₁ + spec₂) target)
        (liftM x : OracleComp (spec₁ + spec₂) α) =
      (liftM (simulateQ impl₁ x) : target α) := by
  rw [QueryImpl.addLift_def, simulateQ_add_liftM_left, simulateQ_liftTarget]

/-- A computation lifted from the right summand routes to the right component of an `addLift`,
leaving its simulation lifted into the target. -/
lemma simulateQ_addLift_liftM_right [Monad source₂] [LawfulMonad source₂]
    [MonadLiftT source₁ target] [MonadLiftT source₂ target] [LawfulMonadLiftT source₂ target]
    (impl₁ : QueryImpl spec₁ source₁) (impl₂ : QueryImpl spec₂ source₂)
    {α : Type u} (x : OracleComp spec₂ α) :
    simulateQ (QueryImpl.addLift impl₁ impl₂ : QueryImpl (spec₁ + spec₂) target)
        (liftM x : OracleComp (spec₁ + spec₂) α) =
      (liftM (simulateQ impl₂ x) : target α) := by
  rw [QueryImpl.addLift_def, simulateQ_add_liftM_right, simulateQ_liftTarget]

end simulateQ_addLift_liftM

section simulateQ_addLift_add_liftM

open OracleSpec

variable {ι} {spec : OracleSpec ι}
  {target : Type u → Type*} [Monad target] [LawfulMonad target]
  {source₀ : Type u → Type*} [MonadLiftT source₀ target]
  {source : Type u → Type*} [Monad source] [LawfulMonad source]
  [MonadLiftT source target] [LawfulMonadLiftT source target]

/-- Resolve a `simulateQ` over a three-way `addLift impl (impl₁ + impl₂)` applied to a
computation `x : OracleComp spec₁ α` that has been lifted twice with `liftM`, first into the
inner sum `spec₁ + spec₂` and then into the outer sum `spec + (spec₁ + spec₂)`. The query routes
to the *left* inner handler `impl₁`, leaving `liftM (simulateQ impl₁ x)`.

This is the computation-level sibling of `QueryImpl.simulateQ_add_add_liftM_comp_left`: it
peels the outer `addLift` (`simulateQ_add_liftComp_right`), commutes the inner `simulateQ`
past the target lift (`simulateQ_liftTarget`), then peels the inner sum
(`simulateQ_add_liftComp_left`). It is stated for an outer handler in a monad `source₀` and an
inner pair in a monad `source`, both lifted into the target monad `target`. -/
lemma simulateQ_addLift_add_liftM_left
    (impl : QueryImpl spec source₀) (impl₁ : QueryImpl spec₁ source)
    (impl₂ : QueryImpl spec₂ source)
    {α : Type u} (x : OracleComp spec₁ α) :
    simulateQ (QueryImpl.addLift impl (QueryImpl.add impl₁ impl₂)
        : QueryImpl (spec + (spec₁ + spec₂)) target)
      (liftM (liftM x : OracleComp (spec₁ + spec₂) α) :
        OracleComp (spec + (spec₁ + spec₂)) α)
      = (liftM (simulateQ impl₁ x) : target α) := by
  rw [QueryImpl.add_eq_hAdd,
    ← OracleComp.liftComp_eq_liftM, ← OracleComp.liftComp_eq_liftM,
    QueryImpl.addLift_def, QueryImpl.simulateQ_add_liftComp_right,
    simulateQ_liftTarget, QueryImpl.simulateQ_add_liftComp_left]

/-- Resolve a `simulateQ` over a three-way `addLift impl (impl₁ + impl₂)` applied to a
computation `x : OracleComp spec₂ α` that has been lifted twice with `liftM`, first into the
inner sum `spec₁ + spec₂` and then into the outer sum `spec + (spec₁ + spec₂)`. The query routes
to the *right* inner handler `impl₂`, leaving `liftM (simulateQ impl₂ x)`.

The `right` companion of `simulateQ_addLift_add_liftM_left`. -/
lemma simulateQ_addLift_add_liftM_right
    (impl : QueryImpl spec source₀) (impl₁ : QueryImpl spec₁ source)
    (impl₂ : QueryImpl spec₂ source)
    {α : Type u} (x : OracleComp spec₂ α) :
    simulateQ (QueryImpl.addLift impl (QueryImpl.add impl₁ impl₂)
        : QueryImpl (spec + (spec₁ + spec₂)) target)
      (liftM (liftM x : OracleComp (spec₁ + spec₂) α) :
        OracleComp (spec + (spec₁ + spec₂)) α)
      = (liftM (simulateQ impl₂ x) : target α) := by
  rw [QueryImpl.add_eq_hAdd,
    ← OracleComp.liftComp_eq_liftM, ← OracleComp.liftComp_eq_liftM,
    QueryImpl.addLift_def, QueryImpl.simulateQ_add_liftComp_right,
    simulateQ_liftTarget, QueryImpl.simulateQ_add_liftComp_right]

end simulateQ_addLift_add_liftM

section simulateQ_optionT_liftM_run

open OracleSpec

/-- `OptionT` companion to `QueryImpl.simulateQ_liftM_eq_of_query`: simulating an
`OracleComp`-computation `oa` lifted into `OptionT (OracleComp spec₂')` (the shape produced by
an `OptionT`-monadic verifier's `let _ ← liftM (queryHelper)` binds) agrees, at the run
(`Option`) level, with `some`-mapping the simulation of `oa` through a per-query-bridged
handler `impl₁`.

The key step is the `OptionT.run_lift` law, which collapses the `OptionT` lift chain to a
plain `OracleComp` lift; the chain-agnostic `QueryImpl.simulateQ_liftM_eq_of_query` then
resolves it. -/
lemma simulateQ_optionT_liftM_run_eq_of_query
    {ι₁' ι₂'} {spec₁' : OracleSpec ι₁'} {spec₂' : OracleSpec ι₂'}
    {α : Type u} {m' : Type u → Type*} [Monad m'] [LawfulMonad m']
    [MonadLiftT (OracleComp spec₁') (OracleComp spec₂')]
    [LawfulMonadLiftT (OracleComp spec₁') (OracleComp spec₂')]
    (impl : QueryImpl spec₂' m') (impl₁ : QueryImpl spec₁' m')
    (h : ∀ t, simulateQ impl
      (liftM (liftM (spec₁'.query t) : OracleComp spec₁' (spec₁'.Range t)) :
        OracleComp spec₂' (spec₁'.Range t)) = impl₁ t)
    (oa : OracleComp spec₁' α) :
    simulateQ impl ((liftM oa : OptionT (OracleComp spec₂') α) :
        OracleComp spec₂' (Option α))
      = (some <$> simulateQ impl₁ oa : m' (Option α)) := by
  have hrun : ((liftM oa : OptionT (OracleComp spec₂') α) : OracleComp spec₂' (Option α))
      = some <$> (liftM oa : OracleComp spec₂' α) :=
    OptionT.run_monadLift oa
  rw [hrun, simulateQ_map, QueryImpl.simulateQ_liftM_eq_of_query impl impl₁ h oa]

end simulateQ_optionT_liftM_run

end QueryImpl

namespace OracleSpec

/-- The oracles of `spec`, answered by passing each query through to the ambient oracles
unchanged. Write `spec.passthrough + impl` to give a computation over `spec + spec'` its
original `spec` oracles alongside the handler `impl` for `spec'`. -/
abbrev passthrough {ι : Type*} (spec : OracleSpec.{_, u} ι) : QueryImpl.Passthrough spec := ⟨⟩

end OracleSpec

namespace QueryImpl

section passthrough_add_compose

variable {ι κ ν : Type*} {I : OracleSpec.{_, u} ι} {a : OracleSpec.{_, u} κ}
  {b : OracleSpec.{_, u} ν}

/-- The handler `(QueryImpl.id' I).addLift routing` keeps the `I` queries and rewrites the other
queries by `routing`. Composing `I.passthrough + impl` with it gives
`I.passthrough + (impl ∘ₛ routing)`. -/
lemma passthrough_add_compose_addLift {m : Type u → Type v} [Monad m] [LawfulMonad m]
    [MonadLiftT (OracleComp I) m] [LawfulMonadLiftT (OracleComp I) m]
    (impl : QueryImpl b m) (routing : QueryImpl a (OracleComp b)) :
    (I.passthrough + impl) ∘ₛ (QueryImpl.id' I).addLift routing =
      I.passthrough + (impl ∘ₛ routing) := by
  ext (q | q) : 1
  · simp only [apply_compose, addLift_def, passthrough_add, add_apply_inl,
      liftTarget_apply, id'_apply]
    rw [← OracleComp.liftComp_eq_liftM, simulateQ_add_liftComp_left, simulateQ_liftTarget,
      simulateQ_id']
  · simp only [apply_compose, addLift_def, passthrough_add, add_apply_inr,
      liftTarget_apply]
    rw [← OracleComp.liftComp_eq_liftM, simulateQ_add_liftComp_right]

end passthrough_add_compose

end QueryImpl

namespace OracleComp

variable {ι κ ν α : Type} {a : OracleSpec ι} {b : OracleSpec κ} {c : OracleSpec ν}
  {m : Type → Type} [Monad m] [LawfulMonad m]

/-- Discard an unused right-hand handler when the source interface is itself a sum: a computation
over `a + b`, lifted into `(a + b) + c` with `liftComp`, is simulated by `hab + hc` as by `hab`
alone. -/
theorem simulateQ_add_liftComp_sum_left
    (hab : QueryImpl (a + b) m) (hc : QueryImpl c m) (p : OracleComp (a + b) α) :
    simulateQ (hab + hc) (liftComp p ((a + b) + c)) = simulateQ hab p := by
  rw [liftComp_def]
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro q
  cases q <;> change simulateQ _ (liftM (((a + b) + c).query _)) = _
  all_goals rw [simulateQ_spec_query]; rfl

/-- A computation over `a + b` lifts to `(a + b) + c` the same way through `liftComp` and through
`liftM`. This holds by `rfl` because the direct embedding wins over reassociation. -/
theorem liftComp_eq_liftM_add_add (p : OracleComp (a + b) α) :
    liftComp p ((a + b) + c) = (liftM p : OracleComp ((a + b) + c) α) := rfl

/-- Discard an unused right-hand handler for a computation over a sum lifted by `liftM`. -/
theorem simulateQ_add_liftM_sum_left
    (hab : QueryImpl (a + b) m) (hc : QueryImpl c m) (p : OracleComp (a + b) α) :
    simulateQ (hab + hc) (liftM p : OracleComp ((a + b) + c) α) = simulateQ hab p :=
  simulateQ_add_liftComp_sum_left hab hc p

/-- Discard two unused right-hand handlers when lifting into a nested sum interface. -/
theorem simulateQ_add_add_liftComp_left
    (ha : QueryImpl a m) (hb : QueryImpl b m) (hc : QueryImpl c m)
    (p : OracleComp a α) :
    simulateQ ((ha + hb) + hc) (liftComp p ((a + b) + c)) = simulateQ ha p := by
  rw [liftComp_def]
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro q
  change simulateQ _ (liftM (((a + b) + c).query (.inl (.inl q)))) = _
  rw [simulateQ_spec_query]
  rfl

end OracleComp

namespace OracleComp

variable {ι κ ν : Type*} {α : Type u} {a : OracleSpec.{_, u} ι} {b : OracleSpec.{_, u} κ}
  {c : OracleSpec.{_, u} ν}

/-- Lifting a computation from `a + (b + c)` into `(a + b) + c` regroups its queries, so the
regrouped handlers run it as the original handlers do, including state. -/
theorem simulateQ_add_add_liftComp_assoc {m : Type u → Type*} [Monad m] [LawfulMonad m]
    (ha : QueryImpl a m) (hb : QueryImpl b m) (hc : QueryImpl c m)
    (p : OracleComp (a + (b + c)) α) :
    simulateQ ((ha + hb) + hc) (liftComp p ((a + b) + c)) = simulateQ (ha + (hb + hc)) p := by
  rw [liftComp_def]
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (q | q | q)
  · change simulateQ _ (liftM (((a + b) + c).query (.inl (.inl q)))) = _
    rw [simulateQ_spec_query]
    rfl
  · change simulateQ _ (liftM (((a + b) + c).query (.inl (.inr q)))) = _
    rw [simulateQ_spec_query]
    rfl
  · change simulateQ _ (liftM (((a + b) + c).query (.inr q))) = _
    rw [simulateQ_spec_query]
    rfl

end OracleComp
