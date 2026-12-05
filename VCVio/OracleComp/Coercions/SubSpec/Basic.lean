/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module

public import VCVio.OracleComp.Support
public import VCVio.OracleComp.SimSemantics.SimulateQ
public import PolyFun.PFunctor.Lens.Cartesian
public import PolyFun.PFunctor.Free.WP

/-!
# Inclusions of oracle specifications

An inclusion `spec ⊂ₒ superSpec` (the class `OracleSpec.SubSpec`) says how to answer each query
of `spec` with one query of `superSpec`: the query `t` becomes the query `onQuery t`, and an
answer `u` to that query is translated back to the answer `onResponse t u` to `t`. With an
inclusion, a computation `oa : OracleComp spec α` can run where the oracles of `superSpec` are
available: the coercion `(oa : OracleComp superSpec α)` is `OracleComp.liftComp oa superSpec`.
The two translation maps form a lens of polynomial functors, `OracleSpec.SubSpec.toLens`.

An inclusion may reach only some answers of `spec`. A lawful inclusion
(`OracleSpec.LawfulSubSpec`) translates the answers to each query bijectively. Lifting along it
keeps the support of a computation (`OracleComp.support_liftComp`). The output distributions of
lifted computations are in `VCVio.OracleComp.Coercions.SubSpec.Measure`.

## Main definitions

* `OracleSpec.SubSpec spec superSpec`, written `spec ⊂ₒ superSpec`: the translation of queries
  of `spec` into queries of `superSpec` and of their answers back.
* `OracleSpec.SubSpec.toLens`: the translation as a lens
  `PFunctor.Lens spec.toPFunctor superSpec.toPFunctor`.
* `OracleSpec.SubSpec.trans`: the composite of two inclusions.
* `OracleSpec.LawfulSubSpec`, written `spec ˡ⊂ₒ superSpec`: each answer translation
  `onResponse t` is a bijection.
* `OracleSpec.DisjointSubSpec`, written `spec₁ ⊥ₒ[superSpec] spec₂`: two inclusions into
  `superSpec` send queries to disjoint sets.
* `OracleComp.liftComp oa superSpec`: `oa` with each query replaced by its lift into
  `superSpec`. It is also the `MonadLift (OracleComp spec) (OracleComp superSpec)` instance, and
  there are lifts for `OptionT` and `StateT` over `OracleComp`.

## Main statements

* `OracleComp.liftComp_bind`, `OracleComp.liftComp_eq_liftM`: lifting commutes with `bind`,
  and `liftComp` is the coercion `liftM`.
* `OracleComp.support_liftComp`: lifting along a lawful inclusion does not change the support.
* `OracleComp.mem_support_of_mem_support_liftComp`: along any query lift, the support of the
  lifted computation is contained in the support of the original.
* `OracleComp.liftComp_liftComp`, `OracleComp.liftComp_inst_irrel`: two routes of lifts that
  agree on single queries give the same lifted computation.

## Implementation notes

The lift `MonadLift (OracleComp spec) (OracleComp superSpec)` has low priority. The docstring of
the instance explains how this makes a self-lift the identity by definition and keeps the lift
of a single query from going through `OracleComp.liftComp`.
-/

public section

open OracleSpec OracleComp ENNReal

universe u u' v v' w w'

open scoped OracleSpec.PrimitiveQuery

variable {ι : Type u} {τ : Type v}
  {spec : OracleSpec ι} {superSpec : OracleSpec τ} {α β γ : Type w}

namespace OracleSpec

/-- An inclusion of the oracles of `spec` into those of `superSpec`, written
`spec ⊂ₒ superSpec`. It says how to answer a query of `spec` with one query of `superSpec`:
`onQuery` translates the query, and `onResponse t` translates an answer to `onQuery t` back to
an answer to `t`. The class extends `MonadLift (OracleQuery spec) (OracleQuery superSpec)`, and
`liftM_eq_lift` states that this lift applies the two translations. Together they form a lens
(`OracleSpec.SubSpec.toLens`). `OracleSpec.SubSpec.liftQuery q` is the translation of a query
`q`.

`⊂ₒ` is a separate notation from `⊂` because the coercions need the translation maps
themselves, not only the fact that an inclusion exists. -/
class SubSpec (spec : OracleSpec.{u, w} ι) (superSpec : OracleSpec.{v, w} τ)
    extends MonadLift (OracleQuery spec) (OracleQuery superSpec) where
  /-- Forward translation on query inputs (oracle indices). -/
  onQuery : spec.Domain → superSpec.Domain
  /-- Fiberwise backward translation on query responses. -/
  onResponse : (t : spec.Domain) → superSpec.Range (onQuery t) → spec.Range t
  /-- Coherence between the `MonadLift` action and the lens data: lifting a
  query is the lens applied to that query. Concrete instances supply
  `monadLift` directly in the lens form, making this `rfl`. -/
  liftM_eq_lift : ∀ {β : Type w} (q : OracleQuery spec β),
      monadLift q = ⟨onQuery q.input, q.cont ∘ onResponse q.input⟩ := by
    intros; rfl

@[inherit_doc] infix : 50 " ⊂ₒ " => SubSpec

namespace SubSpec

variable {κ : Type w'} {spec₃ : OracleSpec κ}

/-- The lens action on a single query: forward on the input, post-compose the
backward fiber on the continuation. Used as the canonical reduced form of
`liftM q` for proofs that need to inspect the resulting query. -/
@[reducible] def liftQuery [h : SubSpec spec superSpec] (q : OracleQuery spec α) :
    OracleQuery superSpec α :=
  ⟨h.onQuery q.input, q.cont ∘ h.onResponse q.input⟩

/-- The lens `PFunctor.Lens spec.toPFunctor superSpec.toPFunctor` of an inclusion: `onQuery` on
queries and `onResponse` on answers. Properties of the inclusion, such as cartesianness under
`LawfulSubSpec`, are stated on this lens.

The other half of the data, `monadLift`, is fixed by `liftM_eq_lift` to be
the standard action of this lens on `OracleQuery`. -/
@[expose]
def toLens (h : SubSpec spec superSpec) :
    PFunctor.Lens spec.toPFunctor superSpec.toPFunctor where
  toFunA := h.onQuery
  toFunB := h.onResponse

@[simp] lemma toLens_toFunA (h : SubSpec spec superSpec) :
    h.toLens.toFunA = h.onQuery := rfl

@[simp] lemma toLens_toFunB (h : SubSpec spec superSpec) :
    h.toLens.toFunB = h.onResponse := rfl

/-- The composite of two inclusions: translate a query along `h₁` and then `h₂`, and translate
the answer back along `h₂` and then `h₁`. Its lens is the composite lens (`trans_toLens`). -/
@[expose, reducible] def trans (h₁ : spec ⊂ₒ superSpec) (h₂ : superSpec ⊂ₒ spec₃) :
    spec ⊂ₒ spec₃ where
  monadLift q :=
    ⟨h₂.onQuery (h₁.onQuery q.input),
      q.cont ∘ h₁.onResponse q.input ∘ h₂.onResponse (h₁.onQuery q.input)⟩
  onQuery t := h₂.onQuery (h₁.onQuery t)
  onResponse t r := h₁.onResponse t (h₂.onResponse (h₁.onQuery t) r)

open scoped PFunctor in
@[simp] lemma trans_toLens (h₁ : spec ⊂ₒ superSpec) (h₂ : superSpec ⊂ₒ spec₃) :
    (SubSpec.trans h₁ h₂).toLens = h₂.toLens ∘ₗ h₁.toLens := rfl

end SubSpec

/-- `LawfulSubSpec` extends `SubSpec` with the requirement that the backward
translation `onResponse` is bijective on every fiber. Equivalently: the
underlying lens `SubSpec.toLens` is *cartesian* in the sense of
`PFunctor.Lens.IsCartesian`, i.e. it is a fiberwise isomorphism over an
arbitrary forward map on positions.

This is *strictly weaker* than `PFunctor.Lens.Equiv`, which would also force
`onQuery` to be a bijection. We intentionally only require fiberwise
bijectivity because the canonical `SubSpec` instances embed a small spec
into a larger one (e.g. `spec₁ ⊂ₒ (spec₁ + spec₂)` with `onQuery = Sum.inl`),
and these embeddings are essential to the API.

Along a lawful inclusion, a lifted computation has the same support as the original
(`OracleComp.support_liftComp`) and, when both specifications answer uniformly, the same
distribution (`OracleComp.evalDistEq_liftComp_uniform`). For other answer distributions the
lift needs a hypothesis on single queries (`OracleComp.evalDist_liftComp_of_evalDistEq`). The
instance `LawfulSubSpec.toLens_isCartesian` states that the lens is cartesian. -/
class LawfulSubSpec (spec : OracleSpec.{u, w} ι) (superSpec : OracleSpec.{v, w} τ)
    [h : SubSpec spec superSpec] : Prop where
  /-- The backward translation is bijective on every fiber. -/
  onResponse_bijective (t : spec.Domain) :
    Function.Bijective (h.onResponse t)

/-- Lawful oracle-spec inclusion: a `SubSpec` whose response translation is
bijective on every fiber. -/
macro:50 lhs:term " ˡ⊂ₒ " rhs:term : term => `(LawfulSubSpec $lhs $rhs)

namespace LawfulSubSpec

variable {ι : Type u} {τ : Type v} {spec : OracleSpec ι} {superSpec : OracleSpec τ}
    [h : spec ⊂ₒ superSpec] [spec ˡ⊂ₒ superSpec]

/-- The lens of a lawful sub-spec embedding is cartesian at each query. -/
instance toLens_isCartesian : h.toLens.IsCartesian where
  bijective t := onResponse_bijective (h := h) t


end LawfulSubSpec

/-- Two inclusions of `spec₁` and `spec₂` into the same `superSpec` send queries to disjoint
sets: no query of `spec₁` and query of `spec₂` become the same query of `superSpec`. This is
independent of lawfulness, which is about the translation of answers. -/
class DisjointSubSpec
    {ι₁ : Type u} {ι₂ : Type v} {τ : Type w'}
    (spec₁ : OracleSpec.{u, w} ι₁) (spec₂ : OracleSpec.{v, w} ι₂)
    (superSpec : OracleSpec.{w', w} τ)
    [h₁ : SubSpec spec₁ superSpec] [h₂ : SubSpec spec₂ superSpec] : Prop where
  /-- The two forward query maps have disjoint images. -/
  disjoint_onQuery (t₁ : spec₁.Domain) (t₂ : spec₂.Domain) :
    h₁.onQuery t₁ ≠ h₂.onQuery t₂

/-- `spec₁ ⊥ₒ[superSpec] spec₂`: the inclusions of `spec₁` and `spec₂` into `superSpec` send
queries to disjoint sets. -/
macro:50 lhs:term " ⊥ₒ[" ambient:term "] " rhs:term : term =>
  `(DisjointSubSpec $lhs $rhs $ambient)

end OracleSpec


namespace OracleComp

/-- Lifting a single query into `OracleComp superSpec` first lifts it to a query of `superSpec`
and then makes that query. -/
lemma liftM_eq_liftM_liftM [MonadLiftT (OracleQuery spec) (OracleQuery superSpec)]
    (q : OracleQuery spec α) :
    (liftM q : OracleComp superSpec α) =
      liftM (liftM q : OracleQuery superSpec α) := rfl

section liftComp

/-- Lift a computation from `spec` to `superSpec`: replace each query `t` by the lift of
`query t` along the query-level lift `MonadLiftT (OracleQuery spec) (OracleQuery superSpec)`.
An `OracleSpec.SubSpec` instance provides such a lift. The coercion `liftM` is usually enough;
`liftComp` names the target specification explicitly. -/
@[expose]
def liftComp (mx : OracleComp spec α) (superSpec : OracleSpec τ)
    [h : MonadLiftT (OracleQuery spec) (OracleQuery superSpec)] :
    OracleComp superSpec α :=
    simulateQ (r := OracleComp superSpec) ⟨fun t => liftM (spec.query t)⟩ mx

variable (superSpec : OracleSpec τ)
    [h : MonadLiftT (OracleQuery spec) (OracleQuery superSpec)]

@[grind =, aesop unsafe norm]
lemma liftComp_def (mx : OracleComp spec α) : liftComp mx superSpec =
    simulateQ (r := OracleComp superSpec) ⟨fun t => liftM (spec.query t)⟩ mx := rfl

@[simp]
lemma liftComp_pure (x : α) : liftComp (pure x : OracleComp spec α) superSpec = pure x := rfl

@[simp]
lemma liftComp_query (q : OracleQuery spec α) :
    liftComp (q : OracleComp spec _) superSpec =
      q.cont <$> (liftM (spec.query q.input) : OracleComp superSpec _) := by
  simp [liftComp]

/-- Signature translation of a primitive query is its query lift. -/
lemma liftComp_liftM_query (t : spec.Domain) :
    liftComp (liftM (spec.query t) : OracleComp spec (spec.Range t)) superSpec =
      (liftM (spec.query t) : OracleComp superSpec (spec.Range t)) := by
  simpa only [OracleQuery.cont_query, OracleQuery.input_query, id_map] using
    liftComp_query superSpec (spec.query t)

@[simp]
lemma liftComp_bind (mx : OracleComp spec α) (ob : α → OracleComp spec β) :
    liftComp (mx >>= ob) superSpec =
      liftComp mx superSpec >>= fun x ↦ liftComp (ob x) superSpec := by
  grind

@[simp]
lemma liftComp_self (mx : OracleComp spec α) :
    liftComp mx spec = mx := by
  induction mx using OracleComp.inductionOn with
  | pure x => rfl
  | query_bind t k ih => simp [liftComp_bind, liftComp_query, ih]

@[simp]
lemma liftComp_map (mx : OracleComp spec α) (f : α → β) :
    liftComp (f <$> mx) superSpec = f <$> liftComp mx superSpec := by
  simp [liftComp]

/-- `bind`-`pure` form of `liftComp_map`, matching the term shape produced by `do`-notation
(`do let a ← oa; pure (f a)`) before any `bind_pure_comp` normalization. -/
lemma liftComp_bind_pure (oa : OracleComp spec α) (f : α → β) :
    OracleComp.liftComp (do let a ← oa; pure (f a)) superSpec =
      f <$> OracleComp.liftComp oa superSpec := by
  rw [liftComp_bind, map_eq_bind_pure_comp]
  rfl

/-- One-directional, assumption-light variant of `mem_support_liftComp_iff`: under just a
query-level lift (no `SubSpec` or lawfulness assumptions), the support of a lifted computation
is bounded by the support of the original. The reverse inclusion can fail without lawfulness,
since an arbitrary embedding need not reach all responses of the original oracles. -/
lemma mem_support_of_mem_support_liftComp (oa : OracleComp spec α) (x : α) :
    x ∈ support (oa.liftComp superSpec) → x ∈ support oa := by
  intro hx
  rw [← PFunctor.FreeM.reachable_eq_support] at hx ⊢
  change x ∈ (PFunctor.FreeM.liftM
    (fun t => (liftM (spec.query t) : OracleComp superSpec (spec.Range t))) oa).reachable at hx
  exact (PFunctor.FreeM.reachable_liftM_subset
    (handler := fun t => (liftM (spec.query t) : OracleComp superSpec (spec.Range t)))
    oa) hx

@[simp]
lemma liftComp_seq (og : OracleComp spec (α → β)) (mx : OracleComp spec α) :
    liftComp (og <*> mx) superSpec = liftComp og superSpec <*> liftComp mx superSpec := by
  simp [liftComp, monad_norm]

@[simp]
lemma liftComp_seqLeft (mx : OracleComp spec α) (my : OracleComp spec β) :
    liftComp (mx <* my) superSpec = liftComp mx superSpec <* liftComp my superSpec := by
  simp [seqLeft_eq]

@[simp]
lemma liftComp_seqRight (mx : OracleComp spec α) (my : OracleComp spec β) :
    liftComp (mx *> my) superSpec = liftComp mx superSpec *> liftComp my superSpec := by
  simp [seqRight_eq]

-- NOTE: `liftComp_failure` cannot be stated for `OracleComp spec` because `failure` only exists
-- in `OptionT (OracleComp spec)`, not in `OracleComp spec` itself. `OracleComp` is
-- `PFunctor.FreeM` which has no `Alternative` instance. Use `liftM_failure` in the OptionT
-- section below for the analogous result.

end liftComp



section liftComp_support

variable {ι : Type u} {τ : Type v}
  {spec : OracleSpec ι} {superSpec : OracleSpec τ} {α : Type w}
  [h : spec ⊂ₒ superSpec] [spec ˡ⊂ₒ superSpec]

/-- Lifting along a lawful inclusion does not change which outputs are reachable. This is the
support counterpart of `OracleComp.evalDistEq_liftComp_uniform`. -/
lemma support_liftComp (mx : OracleComp spec α) :
    support (liftComp mx superSpec) = support mx := by
  simp only [liftComp]
  induction mx using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t oa ih =>
    simp only [simulateQ_query_bind, MonadAttach.support_bind, OracleQuery.input_query,
      monadLift_self, ih]
    have hs : support (liftM (OracleSpec.query t) : OracleComp superSpec (spec.Range t)) =
        Set.univ := by
      change support ((liftM : OracleQuery superSpec _ → OracleComp superSpec _)
        ((monadLift : OracleQuery spec _ → OracleQuery superSpec _) (OracleSpec.query t))) = _
      rw [support_liftM, show (monadLift (OracleSpec.query t) : OracleQuery superSpec _) =
        ⟨h.onQuery t, h.onResponse t⟩ from h.liftM_eq_lift (OracleSpec.query t)]
      exact (LawfulSubSpec.onResponse_bijective (h := h) t).surjective.range_eq
    rw [hs]; simp

@[grind =] lemma mem_support_liftComp_iff (mx : OracleComp spec α) (x : α) :
    x ∈ support (liftComp mx superSpec) ↔ x ∈ support mx := by
  simp [support_liftComp]

end liftComp_support

/-- Extend a lifting on `OracleQuery` to a lifting on `OracleComp`.

Registered as a low-priority `MonadLift` (not `MonadLiftT`) so that:

* For `spec = superSpec`, Lean's built-in `instMonadLiftT` (which is
  definitionally `id`) wins typeclass resolution. This is what
  `Std.WP.Spec.UnfoldLift.monadLift_refl` (a `rfl`-based lemma) needs in
  order to peel off spurious self-lifts inside terms `vcgen` walks.

* For `MonadLiftT (OracleQuery spec) (OracleComp superSpec)`, the built-in
  high-priority `MonadLift (OracleQuery superSpec) (OracleComp superSpec)` is
  tried first by `monadLiftTrans` and succeeds via the `SubSpec` chain on
  `OracleQuery`, never reaching this instance. Single-query lifts therefore
  go through the standard "lift query then embed" path with no spurious
  walk through `liftComp`.

* For `MonadLiftT (OracleComp spec) (OracleComp superSpec)` with
  `spec ≠ superSpec`, the high-priority built-in fails (no
  `MonadLiftT (OracleComp _) (OracleQuery _)`), Lean backtracks to this
  low-priority instance, and the recursive subgoal collapses via
  `instMonadLiftT`. The result is a single `liftComp mx superSpec`. -/
instance (priority := low) [MonadLift (OracleQuery spec) (OracleQuery superSpec)] :
    MonadLift (OracleComp spec) (OracleComp superSpec) where
  monadLift mx := liftComp mx superSpec

/-- We choose to actively rewrite `liftComp` as `liftM` to enable `LawfulMonadLift` lemmas. -/
@[simp, aesop safe norm]
lemma liftComp_eq_liftM [MonadLift (OracleQuery spec) (OracleQuery superSpec)]
    (mx : OracleComp spec α) : liftComp mx superSpec = (liftM mx : OracleComp superSpec α) := rfl

/-- `liftComp_query` in the `liftM` normal form. `liftComp_eq_liftM` rewrites a `liftComp` to
`liftM` before `liftComp_query` can fire, so pass this lemma to `simp` when a lifted query remains.
It is not `@[simp]`, because it would fire before root lemmas such as
`QueryImpl.simulateQ_add_liftM_right`. -/
lemma liftM_liftM_query [MonadLift (OracleQuery spec) (OracleQuery superSpec)]
    (q : OracleQuery spec α) :
    (liftM (liftM q : OracleComp spec α) : OracleComp superSpec α) =
      q.cont <$> (liftM (spec.query q.input) : OracleComp superSpec _) :=
  liftComp_query superSpec q

/-- Peel the outermost step off a *chained* `OracleComp`-level lift: a `liftM` whose
`MonadLiftT (OracleComp spec) (OracleComp spec₃)` instance is the transitive composition of
the query-keyed `MonadLift (OracleComp superSpec) (OracleComp spec₃)` step with a remaining
chain `MonadLiftT (OracleComp spec) (OracleComp superSpec)` is the `liftComp` of the
remaining lift. Typeclass resolution builds exactly this shape (via
`instMonadLiftTOfMonadLift`) when lifting across two or more `OracleSpec.add` layers, e.g.
`OracleComp spec₂ → OracleComp (spec + (spec₁ + spec₂))` through the intermediate
`spec + spec₂`. None of the single-step lemmas (`liftComp_eq_liftM`, `liftComp_query`, …)
can engage such a chain directly, since their statements bake in the one-step instance.

Not `@[simp]`: with `spec = superSpec` the remaining chain can be `instMonadLiftT`, and the
right-hand side would then re-match the left-hand side. Use via explicit `rw`, then rewrite
the inner lift with `← liftComp_eq_liftM` and proceed with the `liftComp` API. -/
lemma liftM_eq_liftComp_liftM {κ : Type*} {spec₃ : OracleSpec κ}
    [MonadLift (OracleQuery superSpec) (OracleQuery spec₃)]
    [MonadLiftT (OracleComp spec) (OracleComp superSpec)]
    (mx : OracleComp spec α) :
    (liftM mx : OracleComp spec₃ α) =
      liftComp (liftM mx : OracleComp superSpec α) spec₃ := rfl

instance [MonadLift (OracleQuery spec) (OracleQuery superSpec)] :
    LawfulMonadLift (OracleComp spec) (OracleComp superSpec) where
  monadLift_pure x := liftComp_pure superSpec x
  monadLift_bind mx my := liftComp_bind superSpec mx my

/-- Self-lift on `OracleComp` is definitionally `id`, supplied by Lean's
built-in `instMonadLiftT` thanks to the low-priority `MonadLift` instance
above (which causes the parametric path to lose typeclass resolution to
`instMonadLiftT` when `spec = superSpec`). -/
@[simp]
lemma monadLift_eq_self {α} (mx : OracleComp spec α) :
    (monadLift mx : OracleComp spec α) = mx := rfl

/-! The examples below check the instance priorities above. If the parametric `MonadLift`
won over `instMonadLiftT`, the self-lift would no longer be `id` by definition and the `rfl`
proof would fail. The `MonadLiftT` examples check that the transitive lift is found. -/

example (mx : OracleComp spec Nat) :
    (monadLift mx : OracleComp spec Nat) = mx := rfl

example : MonadLiftT (OracleComp spec) (OracleComp spec) :=
  inferInstance

example [MonadLift (OracleQuery spec) (OracleQuery superSpec)] :
    MonadLiftT (OracleComp spec) (OracleComp superSpec) :=
  inferInstance

-- NOTE: With constant universal levels it is fairly easy to abstract the below in a class
-- Getting a similar level of generality as the manual instances below would be useful,
--    might require some more general framework about monad transformers.

section OptionT

instance [MonadLift (OracleQuery spec) (OracleQuery superSpec)] :
    MonadLift (OptionT (OracleComp spec)) (OptionT (OracleComp superSpec)) where
  monadLift mx := OptionT.mk
    (simulateQ (r := OracleComp superSpec) ⟨fun t => liftM (spec.query t)⟩ (OptionT.run mx))

@[simp]
lemma liftM_OptionT_eq [MonadLift (OracleQuery spec) (OracleQuery superSpec)]
    (mx : OptionT (OracleComp spec) α) : (liftM mx : OptionT (OracleComp superSpec) α) =
      let impl : QueryImpl spec (OracleComp superSpec) := ⟨fun t => liftM (spec.query t)⟩
      simulateQ impl mx := rfl

lemma liftM_failure [MonadLift (OracleQuery spec) (OracleQuery superSpec)] :
    (liftM (failure : OptionT (OracleComp spec) α) : OptionT (OracleComp superSpec) α) =
      failure := rfl

instance [MonadLift (OracleQuery spec) (OracleQuery superSpec)] :
    LawfulMonadLift (OptionT (OracleComp spec)) (OptionT (OracleComp superSpec)) where
  monadLift_pure _ := rfl
  monadLift_bind mx my := by
    apply OptionT.ext
    simp only [MonadLift.monadLift, OptionT.run_bind, Option.elimM, simulateQ_bind, OptionT.mk_bind,
      OptionT.run_monadLift, monadLift_self, OptionT.run_mk, bind_map_left, Option.elim_some]
    exact bind_congr fun x => by cases x <;> simp

/-- Coherence: lifting an `OracleComp` to a superspec and then into `OptionT` via the standard
  `MonadLift` equals lifting directly through the transitive `MonadLiftT` chain (which goes
  through the `simulateQ`-based `OptionT` MonadLift instance). -/
@[simp]
lemma monadLift_liftM_OptionT [MonadLift (OracleQuery spec) (OracleQuery superSpec)]
    (mx : OracleComp spec α) :
    (monadLift (liftM mx : OracleComp superSpec α) : OptionT (OracleComp superSpec) α) =
    (liftM mx : OptionT (OracleComp superSpec) α) := by
  apply OptionT.ext
  simp only [OptionT.run_monadLift, monadLift_eq_self]
  conv_rhs => dsimp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift]
  simp only [OptionT.run_mk, OptionT.lift]
  rw [simulateQ_bind]
  simp only [simulateQ_pure, ← map_eq_pure_bind]
  rfl

end OptionT

section StateT

instance {σ : Type _} [MonadLift (OracleQuery spec) (OracleQuery superSpec)] :
    MonadLift (StateT σ (OracleComp spec)) (StateT σ (OracleComp superSpec)) where
  monadLift mx := StateT.mk fun s => liftComp (StateT.run mx s) superSpec

@[simp]
lemma liftM_StateT_eq {σ : Type _} [MonadLift (OracleQuery spec) (OracleQuery superSpec)]
    (mx : StateT σ (OracleComp spec) α) : (liftM mx : StateT σ (OracleComp superSpec) α) =
      StateT.mk fun s => liftM (StateT.run mx s) := rfl

end StateT

/-! ### Independence of `liftComp` from the lift route

Lifting across nested sum specs (for example `(spec₁ + spec₂) + spec₃`) can go through several
`MonadLiftT (OracleQuery _) (OracleQuery _)` instance routes, which are not definitionally equal.
The lemmas below align any two routes that agree on single queries; the agreement hypothesis is
typically closed by `rfl` for the canonical sum embeddings. All instances are free implicit
arguments, so `rw` applies to whatever route appears in the goal. -/

/-- Lifting an oracle computation in two steps (`spec₁ ↪ spec₂ ↪ spec₃`) equals lifting it
directly, provided the two routes agree on single queries. -/
lemma liftComp_liftComp {ι₁ ι₂ ι₃ : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} {spec₃ : OracleSpec ι₃} {α : Type}
    {i₁₂ : MonadLiftT (OracleQuery spec₁) (OracleQuery spec₂)}
    {i₂₃ : MonadLiftT (OracleQuery spec₂) (OracleQuery spec₃)}
    {i₁₃ : MonadLiftT (OracleQuery spec₁) (OracleQuery spec₃)}
    (hq : ∀ (t : spec₁.Domain),
      ((liftM (spec₁.query t) : OracleComp spec₂ (spec₁.Range t)).liftComp spec₃)
        = (liftM (spec₁.query t) : OracleComp spec₃ (spec₁.Range t)))
    (x : OracleComp spec₁ α) :
    liftComp (liftComp x spec₂) spec₃ = liftComp x spec₃ := by
  induction x using OracleComp.inductionOn with
  | pure x => simp only [liftComp_pure]
  | query_bind t k ih =>
    simp only [liftComp_bind, liftComp_query, bind_map_left, ih]
    rw [hq]

/-- `liftComp` only depends on the `MonadLiftT` instance through its action on single queries:
two (possibly structurally different) instance routes that agree on queries give equal lifts. -/
lemma liftComp_inst_irrel {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} {α : Type}
    {i₁ i₂ : MonadLiftT (OracleQuery spec₁) (OracleQuery spec₂)}
    (hq : ∀ (t : spec₁.Domain),
      (liftComp ((spec₁.query t : OracleQuery spec₁ _) : OracleComp spec₁ _) spec₂
          (h := i₁))
        = (liftComp ((spec₁.query t : OracleQuery spec₁ _) : OracleComp spec₁ _) spec₂
            (h := i₂)))
    (x : OracleComp spec₁ α) :
    liftComp x spec₂ (h := i₁) = liftComp x spec₂ (h := i₂) := by
  induction x using OracleComp.inductionOn with
  | pure x => simp only [liftComp_pure]
  | query_bind t k ih =>
    simp only [liftComp_bind, ih]
    exact congrArg (· >>= _) (hq t)

end OracleComp
