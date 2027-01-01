/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Alexander Hicks
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import PolyFun.PFunctor.Free.Cost.Support
public import PolyFun.PFunctor.Handler.Charge
public import VCVio.OracleComp.Support
public import VCVio.OracleComp.QueryTracking.CountingOracle.Core
public import VCVio.OracleComp.SimSemantics.Append.Core
public import VCVio.OracleComp.SimSemantics.StateT.Basic
public import VCVio.OracleComp.Traversal

/-!
# Structural query bounds

This file defines predicates that bound the queries a computation `oa : OracleComp spec α` makes.
A bound is a property of the tree of `oa`: it must hold on every path, for every answer to every
query. It therefore does not depend on a handler or on a distribution of the answers. Each query
on a path counts. A computation that makes the same query twice spends two units of budget, even
if a caching handler would answer the second query without querying again: "at most `n` queries"
is not "at most `n` distinct queries". A query whose answer type is empty still counts, because
the query is made even though no path continues after it.

The general predicate `OracleComp.IsQueryBound oa budget canQuery cost` starts with `budget`. At
each query `t` with current budget `b` it requires `canQuery t b`, and the continuation gets the
budget `cost t b`. The other bounds are special cases:

* `OracleComp.IsTotalQueryBound oa n`: at most `n` queries on every path, at all indices together.
* `OracleComp.IsQueryBoundP oa p n`: at most `n` queries at indices satisfying `p` on every path.
  Queries at other indices are free.
* `OracleComp.IsPerIndexQueryBound oa qb`: at most `qb t` queries at index `t`, for every `t`.
  The index of a query is its input `t : ι`. On a single oracle `A →ₒ B` the bound is therefore
  per queried point.
* `OracleComp.AllQueriesSatisfy oa P`: every query is at an index satisfying `P`. It counts
  nothing.

The first three are PolyFun's prefix charge bounds `PFunctor.FreeM.IsChargeBound` with a charge
of one unit per counted query, in the coordinate of the queried index for the per-index bound
(`OracleComp.isTotalQueryBound_iff_isChargeBound` and its variants).
A weighted sum of query charges is a charge bound with arbitrary charges; see
`QueryBound/Weighted.lean`.

## Main definitions

* `OracleComp.IsQueryBound`: a bound by an arbitrary budget type, admission test and update.
* `OracleComp.IsQueryBoundP`: at most `n` queries at indices satisfying a predicate.
* `OracleComp.AllQueriesSatisfy`: every query is at an index satisfying a predicate.
* `OracleComp.IsPerIndexQueryBound`: at most `qb t` queries at each index `t`.
* `OracleComp.IsTotalQueryBound`: at most `n` queries in total.

## Main statements

* `OracleComp.isQueryBound_bind`, `OracleComp.isQueryBoundP_bind`,
  `OracleComp.isPerIndexQueryBound_bind`, `OracleComp.isTotalQueryBound_bind`: a budget of `oa`
  and a budget of every continuation combine into a budget of `oa >>= ob`. For the
  natural-number bounds the budgets add.
* `OracleComp.isQueryBound_iff_of_map_eq`: a bound transfers between `oa` and `f <$> oa`, which
  is how bounds pass through handlers that only add a log or a state.
* `OracleComp.IsQueryBound.proj`, `OracleComp.IsQueryBoundP.and_isQueryBound_pair`: move between
  a bound with a budget of several components and bounds on single components.
* `OracleComp.isQueryBoundP_iff_isChargeBound`,
  `OracleComp.isPerIndexQueryBound_iff_isChargeBound`,
  `OracleComp.isTotalQueryBound_iff_isChargeBound`: the bounds as PolyFun charge bounds.
* `OracleComp.isQueryBoundP_zero_iff`: no query satisfying `¬ P` is the same as every query
  satisfying `P`.
* `OracleComp.IsPerIndexQueryBound.counting_bounded`: every count that
  `OracleSpec.countingOracle` records for a run of `oa` is at most the per-index bound.
* `OracleComp.IsQueryBound.simulateQ_run_of_step`,
  `OracleComp.IsQueryBoundP.simulateQ_run_StateT_of_step`,
  `OracleComp.IsPerIndexQueryBound.simulateQ_run_of_uniform_step`,
  `OracleComp.IsTotalQueryBound.simulateQ_run_of_step`,
  `OracleComp.IsTotalQueryBound.simulateQ_of_step_le`: a bound on `oa` and a bound on each
  handler step give a bound on the simulation `simulateQ impl oa`. More transfers are in
  `QueryBound/Simulation.lean`.
-/

public section

open OracleSpec

universe u i j

open scoped OracleSpec.PrimitiveQuery

namespace OracleComp

variable {ι : Type i} {spec : OracleSpec.{i, u} ι} {α β : Type u}

section IsQueryBound

variable {B : Type*}

/-- `IsQueryBound oa budget canQuery cost` bounds the queries of `oa` by a budget of any type `B`.
`pure` satisfies every bound. `query t >>= mx` satisfies the bound at budget `b` when the query
is admitted, `canQuery t b`, and every continuation `mx u` satisfies the bound at `cost t b`. Every
query on every path is checked, including repeated queries and queries with no possible answer.

This is the specialization of `PFunctor.FreeM.IsRollBound` to
`OracleComp spec α = FreeM spec.toPFunctor α`: an oracle index `t : ι` plays
the role of a polynomial-functor position, and a query continuation
`spec t → OracleComp spec α` is the FreeM `roll` continuation. Most
structural lemmas defer to their FreeM analogues. -/
@[expose]
def IsQueryBound (oa : OracleComp spec α) (budget : B)
    (canQuery : ι → B → Prop) (cost : ι → B → B) : Prop :=
  PFunctor.FreeM.IsRollBound (P := spec.toPFunctor) oa budget canQuery cost

/-- The bridge to the FreeM-level predicate is `Iff.rfl`: `IsQueryBound` is
literally `PFunctor.FreeM.IsRollBound` on the underlying free monad. -/
theorem isQueryBound_iff_isRollBound (oa : OracleComp spec α) (budget : B)
    (canQuery : ι → B → Prop) (cost : ι → B → B) :
    IsQueryBound oa budget canQuery cost ↔
      PFunctor.FreeM.IsRollBound (P := spec.toPFunctor) oa budget canQuery cost :=
  Iff.rfl

@[simp, grind .]
lemma isQueryBound_pure (x : α) (b : B)
    (canQuery : ι → B → Prop) (cost : ι → B → B) :
    IsQueryBound (pure x : OracleComp spec α) b canQuery cost := trivial

@[simp, grind =]
lemma isQueryBound_query_bind_iff (t : ι) (mx : spec t → OracleComp spec α)
    (b : B) (canQuery : ι → B → Prop) (cost : ι → B → B) :
    IsQueryBound (liftM (spec.query t) >>= mx) b canQuery cost ↔
      canQuery t b ∧ ∀ u, IsQueryBound (mx u) (cost t b) canQuery cost :=
  Iff.rfl

@[simp, grind =]
lemma isQueryBound_query_iff (t : ι) (b : B)
    (canQuery : ι → B → Prop) (cost : ι → B → B) :
    IsQueryBound (liftM (spec.query t) : OracleComp spec _) b canQuery cost ↔
    canQuery t b := by
  rw [isQueryBound_iff_isRollBound, OracleComp.liftM_def]
  exact PFunctor.FreeM.isRollBound_lift_iff (P := spec.toPFunctor) t b canQuery cost

@[simp, grind =]
lemma isQueryBound_map_iff (oa : OracleComp spec α) (f : α → β) (b : B)
    (canQuery : ι → B → Prop) (cost : ι → B → B) :
    IsQueryBound (f <$> oa) b canQuery cost ↔ IsQueryBound oa b canQuery cost :=
  PFunctor.FreeM.isRollBound_map_iff oa f b canQuery cost

/-- If `f <$> oa = ob` for any `f`, the query-bound predicate transfers between them. The
standard shape is `oa = (simulateQ wrapped mx).run s` and `ob = simulateQ inner mx` (or
`(simulateQ inner mx).run s'`), where `wrapped` threads bookkeeping (a state, a writer log)
that the underlying simulation does not see. The projection equality is supplied by the
corresponding `QueryImpl.fst_map_run_*` lemma (with `f = Prod.fst`) or by an auxiliary
projection identity such as `QueryImpl.withCachingAux_run_proj_eq` (with
`f = Prod.map id Prod.fst`). -/
lemma isQueryBound_iff_of_map_eq
    {β : Type u} {oa : OracleComp spec α} {ob : OracleComp spec β} {f : α → β} {b : B}
    (h : f <$> oa = ob) (canQuery : ι → B → Prop) (cost : ι → B → B) :
    IsQueryBound oa b canQuery cost ↔ IsQueryBound ob b canQuery cost :=
  PFunctor.FreeM.isRollBound_iff_of_map_eq h canQuery cost

lemma isQueryBound_congr
    {oa : OracleComp spec α} {b : B}
    {canQuery₁ canQuery₂ : ι → B → Prop} {cost₁ cost₂ : ι → B → B}
    (hcan : ∀ (t : ι) (b : B), canQuery₁ t b ↔ canQuery₂ t b)
    (hcost : ∀ (t : ι) (b : B), cost₁ t b = cost₂ t b) :
    oa.IsQueryBound b canQuery₁ cost₁ ↔ oa.IsQueryBound b canQuery₂ cost₂ :=
  PFunctor.FreeM.isRollBound_congr hcan hcost

/-- Project an `IsQueryBound` along a budget projection `proj : B → B'`.

If the source bound at budget `b` validates queries at every step, the projected
bound at `proj b` is also validated, provided:
* `h_can`: whenever a step is allowed in the source (`canQuery t b'`), it is
  allowed in the projection (`canQuery' t (proj b')`);
* `h_cost`: the projection commutes with the cost step on the allowed branch
  (`proj (cost t b') = cost' t (proj b')`).

Typical use: extract a bound on one component from a bound whose budget is a pair, such as
the bound of `OracleComp.IsQueryBoundP.and_isQueryBound_pair`, by setting `proj := Prod.fst`. -/
lemma IsQueryBound.proj
    {B' : Type*} (proj : B → B')
    {oa : OracleComp spec α} {b : B}
    {canQuery : ι → B → Prop} {cost : ι → B → B}
    {canQuery' : ι → B' → Prop} {cost' : ι → B' → B'}
    (h_can : ∀ (t : ι) (b' : B), canQuery t b' → canQuery' t (proj b'))
    (h_cost : ∀ (t : ι) (b' : B), canQuery t b' → proj (cost t b') = cost' t (proj b'))
    (h : IsQueryBound oa b canQuery cost) :
    IsQueryBound oa (proj b) canQuery' cost' :=
  PFunctor.FreeM.IsRollBound.proj proj h_can h_cost h

/-- If `oa` satisfies a bound at budget `b₁` and every continuation `ob x` satisfies it at `b₂`,
then `oa >>= ob` satisfies it at `combine b₁ b₂`. The natural-number bounds
(`isTotalQueryBound_bind`, `isQueryBoundP_bind`, `isPerIndexQueryBound_bind`) have the same
shape with `combine := (· + ·)`.

The two side conditions are universally quantified so they survive recursion under
`generalizing b₁`:
* `h_can`: extending any validated budget on either side via `combine` keeps the query
  valid;
* `h_cost`: `cost` distributes left and right over `combine` on validated budgets. -/
lemma isQueryBound_bind {oa : OracleComp spec α} {ob : α → OracleComp spec β}
    {canQuery : ι → B → Prop} {cost : ι → B → B}
    (combine : B → B → B) {b₁ b₂ : B}
    (h_can : ∀ t b₁' b₂' b, canQuery t b → canQuery t (combine b₁' b) ∧
      canQuery t (combine b b₂'))
    (h_cost : ∀ t b₁' b₂' b, canQuery t b →
      combine b₁' (cost t b) = cost t (combine b₁' b) ∧
      cost t (combine b b₂') = combine (cost t b) b₂')
    (h₁ : IsQueryBound oa b₁ canQuery cost)
    (h₂ : ∀ x, IsQueryBound (ob x) b₂ canQuery cost) :
    IsQueryBound (oa >>= ob) (combine b₁ b₂) canQuery cost :=
  PFunctor.FreeM.isRollBound_bind combine h_can h_cost h₁ h₂

/-- Forward-direction `seq` analogue of `isQueryBound_bind`. Reduces to the bind case via
`seq_eq_bind_map` plus `isQueryBound_map_iff` to discharge the constant continuation. -/
lemma isQueryBound_seq {og : OracleComp spec (α → β)} {oa : OracleComp spec α}
    {canQuery : ι → B → Prop} {cost : ι → B → B}
    (combine : B → B → B) {b₁ b₂ : B}
    (h_can : ∀ t b₁' b₂' b, canQuery t b → canQuery t (combine b₁' b) ∧
      canQuery t (combine b b₂'))
    (h_cost : ∀ t b₁' b₂' b, canQuery t b →
      combine b₁' (cost t b) = cost t (combine b₁' b) ∧
      cost t (combine b b₂') = combine (cost t b) b₂')
    (h₁ : IsQueryBound og b₁ canQuery cost)
    (h₂ : IsQueryBound oa b₂ canQuery cost) :
    IsQueryBound (og <*> oa) (combine b₁ b₂) canQuery cost :=
  PFunctor.FreeM.isRollBound_seq combine h_can h_cost h₁ h₂

/-- Transfer a query bound through a stateful handler
`impl : QueryImpl spec (StateT σ (OracleComp spec'))`. Suppose `oa` satisfies the source bound at
`budget`. Suppose each handler step `(impl t).run s` at an admitted source query satisfies the
target bound at `stepBudget t b` from every state, target bounds compose under bind by `combine`,
and `combine (stepBudget t b) (mapBudget (cost t b)) = mapBudget b`. Then
`(simulateQ impl oa).run s` satisfies the target bound at `mapBudget budget` from every state
`s`. The last condition says that a step's budget, combined with the budget left for the rest of
`oa`, gives the budget before the step. -/
theorem IsQueryBound.simulateQ_run_of_step
    {ι' : Type j} {spec' : OracleSpec.{j, u} ι'} {σ : Type u} {B' : Type*}
    {canQuery : ι → B → Prop} {cost : ι → B → B}
    {canQuery' : ι' → B' → Prop} {cost' : ι' → B' → B'}
    {combine : B' → B' → B'} {mapBudget : B → B'} {stepBudget : ι → B → B'}
    {impl : QueryImpl spec (StateT σ (OracleComp spec'))}
    {oa : OracleComp spec α} {budget : B}
    (h : IsQueryBound oa budget canQuery cost)
    (hbind : ∀ {γ δ : Type u} {oa' : OracleComp spec' γ} {ob : γ → OracleComp spec' δ}
        {b₁ b₂ : B'},
      IsQueryBound oa' b₁ canQuery' cost' →
      (∀ x, IsQueryBound (ob x) b₂ canQuery' cost') →
      IsQueryBound (oa' >>= ob) (combine b₁ b₂) canQuery' cost')
    (hstep : ∀ t b s, canQuery t b →
      IsQueryBound ((impl t).run s) (stepBudget t b) canQuery' cost')
    (hcombine : ∀ t b, canQuery t b →
      combine (stepBudget t b) (mapBudget (cost t b)) = mapBudget b)
    (s : σ) :
    IsQueryBound ((simulateQ impl oa).run s) (mapBudget budget) canQuery' cost' := by
  induction oa using OracleComp.inductionOn generalizing budget s with
  | pure x =>
      simp
  | query_bind t mx ih =>
      rw [isQueryBound_query_bind_iff] at h
      rw [simulateQ_query_bind, StateT.run_bind]
      have hstep' :
          IsQueryBound
            ((liftM (impl t) : StateT σ (OracleComp spec') (spec.Range t)).run s)
            (stepBudget t budget) canQuery' cost' := by
        simpa [OracleComp.liftM_run_StateT, MonadLift.monadLift] using
          hstep t budget s h.1
      simpa [hcombine t budget h.1] using
        hbind hstep' (fun p => ih p.1 (h.2 p.1) p.2)

end IsQueryBound

section IsQueryBoundP

/-- Predicate-targeted query bound: a middle ground between `IsQueryBound` and
`IsPerIndexQueryBound` / `IsTotalQueryBound`. `IsQueryBoundP oa p n` says that on every path `oa`
makes at most `n` queries at indices satisfying `p`, with no constraint on the number of queries
at indices where `p` fails. Repeated queries count each time.

The charge is one on matching queries and zero elsewhere. At budget zero this excludes every
matching request, even one without a reply. -/
@[expose]
def IsQueryBoundP (oa : OracleComp spec α) (p : ι → Prop) [DecidablePred p] (n : ℕ) : Prop :=
  oa.IsChargeBound (fun t => if p t then 1 else 0) n

variable (p : ι → Prop) [DecidablePred p]

/-- The remaining-budget form: a matching query needs a positive budget and decrements it. -/
@[grind =]
lemma isQueryBoundP_def (oa : OracleComp spec α) (n : ℕ) : IsQueryBoundP oa p n ↔
    IsQueryBound oa n (fun t qb => ¬ p t ∨ 0 < qb)
      (fun t qb => if p t then qb - 1 else qb) := by
  unfold IsQueryBoundP
  rw [PFunctor.FreeM.isChargeBound_iff_isRollBound_nat]
  exact isQueryBound_congr
    (fun t b => by by_cases ht : p t <;> simp [ht, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero])
    (fun t b => by by_cases ht : p t <;> simp [ht])

/-- The equivalent automaton decrements its remaining budget at matching calls. -/
theorem isQueryBoundP_iff_isRollBound (oa : OracleComp spec α) (n : ℕ) :
    IsQueryBoundP oa p n ↔
      PFunctor.FreeM.IsRollBound (P := spec.toPFunctor) oa n
        (fun t qb => ¬ p t ∨ 0 < qb)
        (fun t qb => if p t then qb - 1 else qb) :=
  isQueryBoundP_def p oa n

/-- Predicate-targeted budgets are prefix charge bounds with indicator charges. -/
theorem isQueryBoundP_iff_isChargeBound (oa : OracleComp spec α) (n : ℕ) :
    IsQueryBoundP oa p n ↔
      PFunctor.FreeM.IsChargeBound oa (fun t => if p t then 1 else 0) n := Iff.rfl

/-- `IsQueryBoundP` rephrased with the `if … then 0 < b else True` validity check.
A query `t` with `p t` needs a positive budget and uses one unit of it. Every other query is
free. -/
theorem isQueryBoundP_iff_isQueryBound_if (oa : OracleComp spec α) (n : ℕ) :
    IsQueryBoundP oa p n ↔
      IsQueryBound oa n
        (fun t b => if p t then 0 < b else True)
        (fun t b => if p t then b - 1 else b) :=
  (isQueryBoundP_def p oa n).trans <| isQueryBound_congr
    (fun t b => by by_cases ht : p t <;> simp [ht])
    (fun _ _ => rfl)

@[simp, grind =]
lemma isQueryBoundP_query_bind_iff (t : ι) (mx : spec t → OracleComp spec α) (n : ℕ) :
    IsQueryBoundP (liftM (spec.query t) >>= mx) p n ↔
      (¬ p t ∨ 0 < n) ∧ ∀ u, IsQueryBoundP (mx u) p (if p t then n - 1 else n) :=
  by simp only [isQueryBoundP_def, isQueryBound_query_bind_iff]

@[simp]
lemma isQueryBoundP_pure (x : α) (n : ℕ) :
    IsQueryBoundP (pure x : OracleComp spec α) p n := PFunctor.FreeM.isChargeBound_pure x

@[simp]
lemma isQueryBoundP_query_iff (t : spec.Domain) (n : ℕ) :
    IsQueryBoundP (liftM (spec.query t) : OracleComp spec _) p n ↔ (p t → 0 < n) := by
  simp [isQueryBoundP_def, imp_iff_not_or]

variable {p}

/-- Projection variant of `IsQueryBound.proj` that lands directly in
`IsQueryBoundP`. Given a vector-budget bound on `oa`, project to a scalar
budget along `proj : B → ℕ` and conclude an `IsQueryBoundP` bound at the
projected coordinate. The two side conditions only have to address `p`-queries:
allowed source steps must keep the projected budget positive when `p` fires
(`h_can`), and the projection must commute with the cost step in the shape
that `IsQueryBoundP` decrements on (`h_cost`).

Typical use: extract a per-predicate scalar bound (e.g. signing-only `qS`
from a `(qS, qH)` pair) without spelling out the `if … then 0 < b else True`
boilerplate at the call site. -/
lemma IsQueryBoundP.proj
    {B : Type*} {oa : OracleComp spec α} {b : B}
    {canQuery : ι → B → Prop} {cost : ι → B → B}
    (proj : B → ℕ)
    (h_can : ∀ (t : ι) (b' : B), canQuery t b' → p t → 0 < proj b')
    (h_cost : ∀ (t : ι) (b' : B), canQuery t b' →
      proj (cost t b') = if p t then proj b' - 1 else proj b')
    (h : IsQueryBound oa b canQuery cost) :
    IsQueryBoundP oa p (proj b) := by
  rw [isQueryBoundP_iff_isQueryBound_if]
  refine OracleComp.IsQueryBound.proj proj (fun t b' hcan => ?_) h_cost h
  by_cases hpt : p t <;> simp [hpt, h_can t b' hcan]

theorem IsQueryBoundP.mono {oa : OracleComp spec α} {n m : ℕ}
    (h : IsQueryBoundP oa p n) (hnm : n ≤ m) : IsQueryBoundP oa p m := by
  rw [isQueryBoundP_iff_isChargeBound] at h ⊢
  exact h.mono hnm

/-- Two `p`-budgets of the same computation give their minimum. A program that makes at most `n`
`p`-queries and at most `m` `p`-queries on every path makes at most `min n m` of them.

This adapts isQueryBoundP_min in Google DeepMind's code-verification repository at `808b4b7`
(`Computational/Proofs/ReductionDsl/StepSim.lean`). -/
protected theorem IsQueryBoundP.min {oa : OracleComp spec α} {n m : ℕ}
    (hn : IsQueryBoundP oa p n) (hm : IsQueryBoundP oa p m) : IsQueryBoundP oa p (min n m) := by
  rcases min_choice n m with h | h <;> rw [h] <;> assumption

/-- `oa >>= ob` is `p`-bounded by `n + m` when `oa` is `p`-bounded by `n` and every reachable
continuation `ob x` is `p`-bounded by `m`. -/
lemma isQueryBoundP_bind
    {oa : OracleComp spec α} {ob : α → OracleComp spec β} {n m : ℕ}
    (h : IsQueryBoundP oa p n) (h' : ∀ x ∈ support oa, IsQueryBoundP (ob x) p m) :
    IsQueryBoundP (oa >>= ob) p (n + m) := by
  rw [isQueryBoundP_iff_isChargeBound] at h ⊢
  exact h.bind_support fun x hx => (isQueryBoundP_iff_isChargeBound p (ob x) m).1 (h' x hx)

/-- `oa >>= ob` is `p`-bounded by any `k ≥ n + m` when `oa` is `p`-bounded by `n` and every
reachable continuation `ob x` is `p`-bounded by `m`. -/
lemma isQueryBoundP_bind_le
    {oa : OracleComp spec α} {ob : α → OracleComp spec β} {n m k : ℕ}
    (h : IsQueryBoundP oa p n) (h' : ∀ x ∈ support oa, IsQueryBoundP (ob x) p m)
    (hk : n + m ≤ k) : IsQueryBoundP (oa >>= ob) p k :=
  (isQueryBoundP_bind h h').mono hk

/-- `oa >>= ob` makes no `p`-query when `oa` and every continuation `ob x` make none. The
continuations are taken at every value, so the bound composes as a predicate on programs that
holds of every `pure` and is preserved by `bind`. -/
lemma isQueryBoundP_bind_zero (oa : OracleComp spec α) (ob : α → OracleComp spec β)
    (h : IsQueryBoundP oa p 0) (h' : ∀ x, IsQueryBoundP (ob x) p 0) :
    IsQueryBoundP (oa >>= ob) p 0 :=
  isQueryBoundP_bind h fun x _ => h' x

/-- `oa >>= g` is `p`-bounded by `n` when `oa >>= f` is and, at every possible output `x` of
`oa`, every `p`-budget of `f x` is a `p`-budget of `g x`. The comparison ranges over all budgets
because a bound on the whole program leaves each continuation the budget its path through `oa` has
not spent. -/
theorem IsQueryBoundP.bind_mono_right {oa : OracleComp spec α} {f g : α → OracleComp spec β}
    {n : ℕ} (h : IsQueryBoundP (oa >>= f) p n)
    (hfg : ∀ x ∈ support oa, ∀ m, IsQueryBoundP (f x) p m → IsQueryBoundP (g x) p m) :
    IsQueryBoundP (oa >>= g) p n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a =>
    rw [pure_bind] at h ⊢
    exact hfg a (by simp) n h
  | query_bind t k ih =>
    rw [bind_assoc, isQueryBoundP_query_bind_iff] at h ⊢
    exact ⟨h.1, fun u ↦ ih u (h.2 u) fun x hx ↦
      hfg x ((mem_support_bind_iff _ _ _).2 ⟨u, by simp, hx⟩)⟩

/-- A middle step inserted between the two stages of a program adds its budget: if
`oa >>= fun x ↦ f x y` makes at most `n` `p`-queries for every `y`, and `mid x` makes at most `m`
of them at every possible output `x` of `oa`, then `oa >>= fun x ↦ mid x >>= f x` makes at most
`n + m` of them. The second stage is bounded at every `y` because the middle step chooses it;
`γ` is nonempty so that the first stage alone is bounded by `n`. -/
theorem IsQueryBoundP.bind_bind_of_forall {γ : Type u} [Nonempty γ] {oa : OracleComp spec α}
    {mid : α → OracleComp spec γ} {f : α → γ → OracleComp spec β} {n m : ℕ}
    (h : ∀ y, IsQueryBoundP (oa >>= fun x ↦ f x y) p n)
    (hmid : ∀ x ∈ support oa, IsQueryBoundP (mid x) p m) :
    IsQueryBoundP (oa >>= fun x ↦ mid x >>= f x) p (n + m) := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a =>
    simp only [pure_bind] at h ⊢
    rw [Nat.add_comm]
    exact isQueryBoundP_bind (hmid a (by simp)) fun y _ ↦ h y
  | query_bind t k ih =>
    obtain ⟨y₀⟩ := ‹Nonempty γ›
    have h' (y : γ) := by
      have hy := h y
      rw [bind_assoc, isQueryBoundP_query_bind_iff] at hy
      exact hy
    rw [bind_assoc, isQueryBoundP_query_bind_iff]
    refine ⟨(h' y₀).1.imp id fun hn ↦ Nat.lt_add_right m hn, fun u ↦ ?_⟩
    have hu := ih u (fun y ↦ (h' y).2 u)
      fun x hx ↦ hmid x ((mem_support_bind_iff _ _ _).2 ⟨u, by simp, hx⟩)
    by_cases hp : p t
    · have hn : 0 < n := (h' y₀).1.resolve_left (not_not.2 hp)
      simp only [hp, ↓reduceIte] at hu ⊢
      exact hu.mono (by omega)
    · simpa [hp] using hu

/-- A probabilistic computation lifted to `unifSpec + hs` makes no query to `hs`. -/
theorem isQueryBoundP_liftM_isRight {ι : Type} {hs : OracleSpec ι} {α : Type} (oa : ProbComp α) :
    IsQueryBoundP (liftM oa : OracleComp (unifSpec + hs) α) (fun t => t.isRight) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact isQueryBoundP_pure _ a 0
  | query_bind n k ih =>
    simp only [liftM_bind]
    exact isQueryBoundP_bind_zero _ _
      ((isQueryBoundP_query_iff (spec := unifSpec + hs) _ (.inl n) 0).2 fun h => by
        simp at h) ih

/-- Transfer a predicate-targeted query bound through a `StateT` handler. If `oa` makes at most
`n` queries satisfying `p`, and from every state each handler step `(impl t).run s` makes at most
one query satisfying `q` when `p t` holds and none when it fails, then
`(simulateQ impl oa).run s` makes at most `n` queries satisfying `q`.

This is the `IsQueryBoundP` analogue of `IsQueryBound.simulateQ_run_of_step`. It suits logging
and forwarding handlers whose state updates do not make additional oracle queries. -/
theorem IsQueryBoundP.simulateQ_run_StateT_of_step
    {ι' : Type j} {spec' : OracleSpec.{j, u} ι'} {σ : Type u}
    {p : ι → Prop} [DecidablePred p]
    {q : ι' → Prop} [DecidablePred q]
    {impl : QueryImpl spec (StateT σ (OracleComp spec'))}
    {oa : OracleComp spec α} {n : ℕ}
    (h : IsQueryBoundP oa p n)
    (hstep : ∀ t s, IsQueryBoundP ((impl t).run s) q (if p t then 1 else 0))
    (s : σ) :
    IsQueryBoundP ((simulateQ impl oa).run s) q n := by
  rw [isQueryBoundP_iff_isChargeBound] at h ⊢
  exact h.run_liftM impl.toHandler
    (fun t s => (isQueryBoundP_iff_isChargeBound q _ _).1 (hstep t s)) s

/-- Predicate-extensionality: replacing `p` with an equivalent predicate does not change the
bound. -/
lemma isQueryBoundP_congr_pred {oa : OracleComp spec α} {p p' : ι → Prop}
    [DecidablePred p] [DecidablePred p'] {n : ℕ}
    (hpp : ∀ t, p t ↔ p' t) :
    IsQueryBoundP oa p n ↔ IsQueryBoundP oa p' n := by
  simp only [IsQueryBoundP, hpp]

/-- Antitone in the predicate: if every `p`-index is also a `p'`-index, then a `p'`-targeted
bound is a `p`-targeted bound at the same budget. The `p`-indices form a sub-collection of the
`p'`-indices, so any path makes at most as many `p`-queries as `p'`-queries. -/
lemma IsQueryBoundP.of_imp {oa : OracleComp spec α} {p p' : ι → Prop}
    [DecidablePred p] [DecidablePred p'] {n : ℕ}
    (himp : ∀ t, p t → p' t) (h : IsQueryBoundP oa p' n) :
    IsQueryBoundP oa p n := by
  rw [isQueryBoundP_iff_isChargeBound] at h ⊢
  refine h.mono_charge fun t => ?_
  by_cases hp : p t <;> by_cases hp' : p' t <;> simp_all

/-- Budgets add over a disjunction: a program making at most `n` `p`-queries and at most `m`
`q`-queries makes at most `n + m` queries at which `p` or `q` holds. -/
lemma IsQueryBoundP.or {oa : OracleComp spec α} {p q : ι → Prop} [DecidablePred p]
    [DecidablePred q] {n m : ℕ} (hp : IsQueryBoundP oa p n) (hq : IsQueryBoundP oa q m) :
    IsQueryBoundP oa (fun t => p t ∨ q t) (n + m) := by
  rw [isQueryBoundP_iff_isChargeBound] at hp hq ⊢
  have h := (PFunctor.FreeM.isChargeBound_pi_iff.2
    (show ∀ b : Bool, PFunctor.FreeM.IsChargeBound oa
      (fun t => if (if b then p t else q t) then 1 else 0)
      (if b then n else m) (0 : ℕ) from
      fun b => by cases b <;> assumption)).sum
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
  exact h.mono_charge fun t => by
    by_cases hp : p t <;> by_cases hq : q t <;> simp [hp, hq]

@[simp]
lemma isQueryBoundP_map_iff (oa : OracleComp spec α) (f : α → β) (n : ℕ) :
    IsQueryBoundP (f <$> oa) p n ↔ IsQueryBoundP oa p n :=
  PFunctor.FreeM.isChargeBound_map_iff' f oa

/-- Forward-direction `seq` analogue of `isQueryBoundP_bind`. Reduces to the bind case via
`seq_eq_bind_map` plus `isQueryBoundP_map_iff` to discharge the constant continuation. -/
lemma isQueryBoundP_seq {og : OracleComp spec (α → β)} {oa : OracleComp spec α} {n m : ℕ}
    (h : IsQueryBoundP og p n) (h' : IsQueryBoundP oa p m) :
    IsQueryBoundP (og <*> oa) p (n + m) := by
  rw [seq_eq_bind_map]
  exact isQueryBoundP_bind h
    (fun g _ => (isQueryBoundP_map_iff oa g m).mpr h')

/-- Predicate-targeted analogue of `isQueryBound_iff_of_map_eq`: if `f <$> oa = ob` for any `f`,
then `IsQueryBoundP` transfers between them. -/
lemma isQueryBoundP_iff_of_map_eq
    {β : Type u} {oa : OracleComp spec α} {ob : OracleComp spec β} {f : α → β} {n : ℕ}
    (h : f <$> oa = ob) :
    IsQueryBoundP oa p n ↔ IsQueryBoundP ob p n := by
  rw [← h]; exact (isQueryBoundP_map_iff oa f n).symm

/-- The conjunction of two scalar `IsQueryBoundP` bounds combines into a vector-budget
`IsQueryBound` whose `canQuery` admits a query iff every active predicate has positive
budget, and whose cost decrements only the matching coordinates.

This connects the predicate-targeted bounds to bounds with a pair budget. A proof that splits
the queries of an adversary into two kinds can state its hypotheses as two `IsQueryBoundP`
bounds and apply the `IsQueryBound` lemmas, such as `IsQueryBound.simulateQ_run_of_step`, to the
combined bound. The two predicates need not be disjoint. At a query satisfying both, both
coordinates decrement and both must be positive, which tracks the two counts separately. For a
bound through a charge, `PFunctor.FreeM.isChargeBound_prod_iff` pairs two budgets directly. -/
theorem IsQueryBoundP.and_isQueryBound_pair
    {oa : OracleComp spec α}
    {p₁ p₂ : ι → Prop} [DecidablePred p₁] [DecidablePred p₂]
    {n₁ n₂ : ℕ}
    (h₁ : oa.IsQueryBoundP p₁ n₁) (h₂ : oa.IsQueryBoundP p₂ n₂) :
    oa.IsQueryBound (n₁, n₂)
      (fun t b => (¬ p₁ t ∨ 0 < b.1) ∧ (¬ p₂ t ∨ 0 < b.2))
      (fun t b => (if p₁ t then b.1 - 1 else b.1, if p₂ t then b.2 - 1 else b.2)) := by
  rw [isQueryBoundP_iff_isRollBound] at h₁ h₂
  exact PFunctor.FreeM.IsRollBound.prod h₁ h₂

end IsQueryBoundP

/-! ### Predicate-only bounds

`AllQueriesSatisfy oa P` is `IsQueryBound` at the unit budget: it restricts which oracle indices
`oa` may query without counting queries at all.  `allQueriesSatisfy_def` recovers the generic
form, and `isQueryBoundP_zero_iff` identifies it with `IsQueryBoundP` at budget zero, so the
predicate-targeted API applies to it as well.  The structural laws below restate the generic
`@[simp]` lemmas at the new head symbol; `allQueriesSatisfy_bind` and `allQueriesSatisfy_ofFnM`
additionally discharge the `combine` side conditions of `isQueryBound_bind`, which the unit
budget makes trivial. -/

section AllQueriesSatisfy

/-- Predicate-only query bound: every query `oa` can make, on every response path, is to an
oracle index satisfying `P`.

This is `IsQueryBound` with the unit budget `()`, the validity check `fun t _ => P t`, and the
trivial cost, so nothing is counted and only the reachable oracle indices are constrained.  It
is the `DecidablePred`-free presentation of `IsQueryBoundP oa (fun t => ¬ P t) 0`
(`isQueryBoundP_zero_iff`), through which `IsQueryBoundP.mono`, `IsQueryBoundP.of_imp`,
`isQueryBoundP_bind`, and the predicate-targeted simulation transfers apply to it. -/
def AllQueriesSatisfy (oa : OracleComp spec α) (P : ι → Prop) : Prop :=
  oa.CallsIn {t | P t}

/-- `AllQueriesSatisfy` is the unit-budget `IsQueryBound`: this is the equation through which the
generic laws (`isQueryBound_map_iff`, `isQueryBound_iff_of_map_eq`,
`IsQueryBound.simulateQ_run_of_step`) reach the predicate-only form. -/
@[grind =]
lemma allQueriesSatisfy_def (oa : OracleComp spec α) (P : ι → Prop) :
    AllQueriesSatisfy oa P ↔ IsQueryBound oa () (fun t _ => P t) (fun _ _ => ()) :=
  Iff.rfl

/-- Every query satisfies `P` exactly when the complementary indicator has zero budget. -/
theorem allQueriesSatisfy_iff_isChargeBound (oa : OracleComp spec α) (P : ι → Prop)
    [DecidablePred P] :
    AllQueriesSatisfy oa P ↔
      PFunctor.FreeM.IsChargeBound oa (fun t => if P t then 0 else 1) (0 : ℕ) :=
  PFunctor.FreeM.callsIn_iff_isChargeBound (P := spec.toPFunctor) (S := {t : ι | P t}) oa

/-- The predicate-only bound is the predicate-targeted bound at budget zero on the complementary
predicate: spending no budget on `¬ P`-queries is exactly querying only `P`-indices.  This is the
bridge that makes the `IsQueryBoundP` API available to `AllQueriesSatisfy`. -/
theorem isQueryBoundP_zero_iff (oa : OracleComp spec α) (P : ι → Prop) [DecidablePred P] :
    IsQueryBoundP oa (fun t => ¬ P t) 0 ↔ AllQueriesSatisfy oa P := by
  rw [isQueryBoundP_iff_isChargeBound, allQueriesSatisfy_iff_isChargeBound]
  simp only [ite_not]

@[simp]
lemma allQueriesSatisfy_pure (x : α) (P : ι → Prop) :
    AllQueriesSatisfy (pure x : OracleComp spec α) P := trivial

@[simp]
lemma allQueriesSatisfy_query_iff (t : ι) (P : ι → Prop) :
    AllQueriesSatisfy (liftM (spec.query t) : OracleComp spec _) P ↔ P t :=
  isQueryBound_query_iff t () _ _

@[simp]
lemma allQueriesSatisfy_query_bind_iff (t : ι) (mx : spec t → OracleComp spec α)
    (P : ι → Prop) :
    AllQueriesSatisfy (liftM (spec.query t) >>= mx) P ↔
      P t ∧ ∀ u, AllQueriesSatisfy (mx u) P :=
  Iff.rfl

/-- Every query satisfies `P` exactly when, whatever the answers, every path asks only queries that
satisfy `P`. -/
theorem allQueriesSatisfy_iff_allPathsSatisfy (oa : OracleComp spec α) (P : ι → Prop) :
    AllQueriesSatisfy oa P ↔ allPathsSatisfy P (fun _ => True) (fun _ => Set.univ) oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff, allPathsSatisfy_query_bind]
    simp only [Set.mem_univ, forall_const, ih]

/-- A computation whose queries all satisfy `P` asks only such queries on every path, for any sets
of possible outputs. -/
theorem AllQueriesSatisfy.allPathsSatisfy {oa : OracleComp spec α} {P : ι → Prop}
    (h : AllQueriesSatisfy oa P) (possibleOutputs : (t : ι) → Set (spec.Range t)) :
    OracleComp.allPathsSatisfy P (fun _ => True) possibleOutputs oa :=
  allPathsSatisfy_mono (fun _ => id) (fun _ => id) (fun _ => Set.subset_univ _)
    ((allQueriesSatisfy_iff_allPathsSatisfy oa P).1 h)

/-- A predicate-only bound transfers along a pointwise implication of the predicates. -/
theorem AllQueriesSatisfy.mono {oa : OracleComp spec α} {P Q : ι → Prop}
    (h : AllQueriesSatisfy oa P) (hPQ : ∀ t, P t → Q t) : AllQueriesSatisfy oa Q := by
  classical
  rw [allQueriesSatisfy_iff_isChargeBound] at h ⊢
  refine h.mono_charge fun t => ?_
  by_cases hp : P t <;> by_cases hq : Q t <;> simp_all

/-- Two predicates that every query of `oa` satisfies hold jointly of every query. -/
theorem AllQueriesSatisfy.and {oa : OracleComp spec α} {P Q : ι → Prop}
    (hP : AllQueriesSatisfy oa P) (hQ : AllQueriesSatisfy oa Q) :
    AllQueriesSatisfy oa fun t => P t ∧ Q t := by
  classical
  rw [← isQueryBoundP_zero_iff] at hP hQ ⊢
  simpa only [not_and_or] using hP.or hQ

/-- A predicate-only bound composes through monadic sequencing.  The unit budget discharges both
side conditions of `isQueryBound_bind`. -/
lemma allQueriesSatisfy_bind {oa : OracleComp spec α} {ob : α → OracleComp spec β}
    {P : ι → Prop} (h₁ : AllQueriesSatisfy oa P) (h₂ : ∀ x, AllQueriesSatisfy (ob x) P) :
    AllQueriesSatisfy (oa >>= ob) P :=
  isQueryBound_bind (fun _ _ => ()) (fun _ _ _ _ h => ⟨h, h⟩) (fun _ _ _ _ _ => ⟨rfl, rfl⟩) h₁ h₂

/-- A predicate-only bound passes through `Vector.ofFnM` when every component has it. -/
lemma allQueriesSatisfy_ofFnM {n : ℕ} (f : Fin n → OracleComp spec α) {P : ι → Prop}
    (h : ∀ i, AllQueriesSatisfy (f i) P) :
    AllQueriesSatisfy (Vector.ofFnM f) P := by
  induction n with
  | zero =>
      rw [Vector.ofFnM_zero]
      exact allQueriesSatisfy_pure _ _
  | succ n ih =>
      rw [Vector.ofFnM_succ]
      exact allQueriesSatisfy_bind (ih (fun i => f i.castSucc) (fun i => h i.castSucc))
        fun _ => allQueriesSatisfy_bind (h (Fin.last n)) fun _ => allQueriesSatisfy_pure _ _

/-- Every computation satisfies a predicate-only bound whose predicate holds at every index. -/
lemma allQueriesSatisfy_of_forall {P : ι → Prop} (hP : ∀ t, P t) (oa : OracleComp spec α) :
    AllQueriesSatisfy oa P := by
  exact (PFunctor.FreeM.callsIn_iff_forall_mayCall (P := spec.toPFunctor) oa).2
    fun t _ => hP t

@[simp]
lemma allQueriesSatisfy_map_iff (oa : OracleComp spec α) (f : α → β) (P : ι → Prop) :
    AllQueriesSatisfy (f <$> oa) P ↔ AllQueriesSatisfy oa P :=
  isQueryBound_map_iff oa f () _ _

/-- Answer functions that agree on every query satisfying `P` give the same run of a program
whose queries all satisfy `P`. -/
theorem evalWithAnswerFn_eq_of_allQueriesSatisfy {ans ans' : QueryImpl spec Id} {P : ι → Prop}
    (hans : ∀ t, P t → ans t = ans' t) {oa : OracleComp spec α} (h : AllQueriesSatisfy oa P) :
    evalWithAnswerFn ans oa = evalWithAnswerFn ans' oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query,
      evalWithAnswerFn_liftM_query, hans t h.1, ih (ans' t) (h.2 _)]

/-- Query predicates of a sequenced program hold for the continuation at every possible output
of the first part. -/
theorem AllQueriesSatisfy.of_bind_right
    {oa : OracleComp spec α}
    {f : α → OracleComp spec β}
    {P : ι → Prop} (h : AllQueriesSatisfy (oa >>= f) P) :
    ∀ x ∈ support oa, AllQueriesSatisfy (f x) P := by
  rw [allQueriesSatisfy_iff_allPathsSatisfy, allPathsSatisfy_bind_iff] at h
  have h' : allOutputsSatisfyWhen (fun x => AllQueriesSatisfy (f x) P) (fun _ => Set.univ) oa :=
    allPathsSatisfy_mono (fun _ _ => trivial)
      (fun x hx => (allQueriesSatisfy_iff_allPathsSatisfy (f x) P).2 hx) (fun _ => subset_rfl) h
  rwa [allOutputsSatisfyWhen_iff_reachableWhen, reachableWhen_univ_eq_support] at h'

/-- Query predicates of a sequenced program hold for its first part. -/
theorem AllQueriesSatisfy.of_bind_left
    {oa : OracleComp spec α}
    {f : α → OracleComp spec β}
    {P : ι → Prop} (h : AllQueriesSatisfy (oa >>= f) P) :
    AllQueriesSatisfy oa P := by
  rw [allQueriesSatisfy_iff_allPathsSatisfy, allPathsSatisfy_bind_iff] at h
  exact (allQueriesSatisfy_iff_allPathsSatisfy oa P).2
    (allPathsSatisfy_mono (fun _ hq => hq) (fun _ _ => trivial) (fun _ => subset_rfl) h)

end AllQueriesSatisfy

section IsPerIndexQueryBound

variable [DecidableEq ι]

/-- Per-index query bound: `qb t` gives the maximum number of queries at index `t`, and each
query at `t` decrements `qb t` by one.

The index of a query is its input. On a single function oracle `A →ₒ B` the index is the queried
point `a : A`, so `qb a` bounds the queries at `a`, not the queries to the oracle as a whole. On a
sum spec the index names the summand and the input within it. Use `IsQueryBoundP` or
`IsTotalQueryBound` for a budget on all queries to one oracle. -/
@[expose]
def IsPerIndexQueryBound (oa : OracleComp spec α) (qb : ι → ℕ) : Prop :=
  oa.IsChargeBound QueryCount.single qb

/-- The remaining per-index budget decreases at just the requested index. -/
theorem isPerIndexQueryBound_def (oa : OracleComp spec α) (qb : ι → ℕ) :
    IsPerIndexQueryBound oa qb ↔
      IsQueryBound oa qb (fun t b => 0 < b t) (fun t b => Function.update b t (b t - 1)) :=
  PFunctor.FreeM.isChargeBound_single_iff_isRollBound oa qb

/-- `IsPerIndexQueryBound` is `IsRollBound` on the underlying `FreeM` with the
per-index validity and cost. -/
theorem isPerIndexQueryBound_iff_isRollBound (oa : OracleComp spec α) (qb : ι → ℕ) :
    IsPerIndexQueryBound oa qb ↔
      PFunctor.FreeM.IsRollBound (P := spec.toPFunctor) oa qb
        (fun t qb => 0 < qb t)
        (fun t qb => Function.update qb t (qb t - 1)) :=
  isPerIndexQueryBound_def oa qb

/-- Per-index budgets are prefix charge bounds with one unit in the queried coordinate. -/
theorem isPerIndexQueryBound_iff_isChargeBound (oa : OracleComp spec α) (qb : ι → ℕ) :
    IsPerIndexQueryBound oa qb ↔
      PFunctor.FreeM.IsChargeBound oa (fun t => Pi.single t 1) qb :=
  Iff.rfl

@[simp, grind .]
lemma isPerIndexQueryBound_pure (x : α) (qb : ι → ℕ) :
    IsPerIndexQueryBound (pure x : OracleComp spec α) qb :=
  PFunctor.FreeM.isChargeBound_pure _

@[simp, grind =]
lemma isPerIndexQueryBound_query_bind_iff (t : ι) (mx : spec t → OracleComp spec α)
    (qb : ι → ℕ) :
    IsPerIndexQueryBound (liftM (spec.query t) >>= mx) qb ↔
      0 < qb t ∧ ∀ u, IsPerIndexQueryBound (mx u) (Function.update qb t (qb t - 1)) := by
  simp only [isPerIndexQueryBound_def, isQueryBound_query_bind_iff]

@[simp, grind =]
lemma isPerIndexQueryBound_query_iff (t : ι) (qb : ι → ℕ) :
    IsPerIndexQueryBound (liftM (spec.query t) : OracleComp spec _) qb ↔
    0 < qb t := by
  simp [isPerIndexQueryBound_def]

lemma IsPerIndexQueryBound.mono {oa : OracleComp spec α} {qb qb' : ι → ℕ}
    (h : IsPerIndexQueryBound oa qb) (hle : qb ≤ qb') : IsPerIndexQueryBound oa qb' :=
  PFunctor.FreeM.IsChargeBound.mono h hle

lemma isPerIndexQueryBound_bind {oa : OracleComp spec α} {ob : α → OracleComp spec β}
    {qb₁ qb₂ : ι → ℕ}
    (h1 : IsPerIndexQueryBound oa qb₁) (h2 : ∀ x, IsPerIndexQueryBound (ob x) qb₂) :
    IsPerIndexQueryBound (oa >>= ob) (qb₁ + qb₂) :=
  PFunctor.FreeM.IsChargeBound.bind h1 h2

@[simp, grind =]
lemma isPerIndexQueryBound_map_iff (oa : OracleComp spec α) (f : α → β) (qb : ι → ℕ) :
    IsPerIndexQueryBound (f <$> oa) qb ↔ IsPerIndexQueryBound oa qb :=
  PFunctor.FreeM.isChargeBound_map_iff' f oa

/-- Forward-direction `seq` analogue of `isPerIndexQueryBound_bind`. Reduces to the bind
case via `seq_eq_bind_map` plus `isPerIndexQueryBound_map_iff` to discharge the constant
continuation. -/
lemma isPerIndexQueryBound_seq {og : OracleComp spec (α → β)} {oa : OracleComp spec α}
    {qb₁ qb₂ : ι → ℕ}
    (h1 : IsPerIndexQueryBound og qb₁) (h2 : IsPerIndexQueryBound oa qb₂) :
    IsPerIndexQueryBound (og <*> oa) (qb₁ + qb₂) := by
  rw [seq_eq_bind_map]
  exact isPerIndexQueryBound_bind h1
    (fun g => (isPerIndexQueryBound_map_iff oa g qb₂).mpr h2)

/-- Per-index analogue of `isQueryBound_iff_of_map_eq`: if `f <$> oa = ob` for any `f`, then
`IsPerIndexQueryBound` transfers between them. -/
lemma isPerIndexQueryBound_iff_of_map_eq
    {β : Type u} {oa : OracleComp spec α} {ob : OracleComp spec β} {f : α → β} {qb : ι → ℕ}
    (h : f <$> oa = ob) :
    IsPerIndexQueryBound oa qb ↔ IsPerIndexQueryBound ob qb := by
  rw [← h]; exact (isPerIndexQueryBound_map_iff oa f qb).symm

/-! ### Soundness: structural bound implies dynamic count bound -/

/-- A per-index bound bounds the counts that `OracleSpec.countingOracle` records: if `oa`
satisfies `IsPerIndexQueryBound oa qb`, then every possible result `z` of
`countingOracle.simulate oa 0` has count `z.2 t ≤ qb t` at every index `t`. -/
theorem IsPerIndexQueryBound.counting_bounded
    {ι : Type u} [DecidableEq ι] {spec : OracleSpec.{u, u} ι} {oa : OracleComp spec α} {qb : ι → ℕ}
    (h : IsPerIndexQueryBound oa qb)
    {z : α × QueryCount ι}
    (hz : z ∈ support (countingOracle.simulate oa 0)) :
    z.2 ≤ qb := by
  obtain ⟨p, rfl⟩ := (countingOracle.mem_support_simulate_zero_iff_path oa z).mp hz
  exact (zero_add _).symm.le.trans (PFunctor.FreeM.Path.charge_le_of_isChargeBound h p)

/-! ### Uniform per-step transfer for `simulateQ`

If each step `impl t` makes at most one query of the matching index `t` (and none of any
other), the source's per-index bound transfers across `simulateQ`. This is the shape of
`OracleSpec.cachingOracle` and `OracleSpec.seededOracle`, where each step delegates to a single
`query t`. -/

/-- If `oa` satisfies the per-index bound `qb`, and from every state each handler step
`(impl t).run s` makes at most one query, at the same index `t`, then
`(simulateQ impl oa).run s` also satisfies `qb`. -/
theorem IsPerIndexQueryBound.simulateQ_run_of_uniform_step
    {σ : Type u}
    {impl : QueryImpl spec (StateT σ (OracleComp spec))}
    {oa : OracleComp spec α} {qb : ι → ℕ}
    (h : IsPerIndexQueryBound oa qb)
    (hstep : ∀ t : spec.Domain, ∀ s : σ,
      IsPerIndexQueryBound ((impl t).run s) (Function.update 0 t 1))
    (s : σ) :
    IsPerIndexQueryBound ((simulateQ impl oa).run s) qb :=
  PFunctor.FreeM.IsChargeBound.run_liftM impl.toHandler hstep h s

/-- Stateless analogue of `IsPerIndexQueryBound.simulateQ_run_of_uniform_step`: when the
simulation target monad is `OracleComp spec` directly (no `StateT` layer), each step's
single-`t`-query bound transfers without an external state argument. -/
theorem IsPerIndexQueryBound.simulateQ_of_uniform_step
    {impl : QueryImpl spec (OracleComp spec)}
    {oa : OracleComp spec α} {qb : ι → ℕ}
    (h : IsPerIndexQueryBound oa qb)
    (hstep : ∀ t : spec.Domain,
      IsPerIndexQueryBound (impl t) (Function.update 0 t 1)) :
    IsPerIndexQueryBound (simulateQ impl oa) qb := by
  rw [isPerIndexQueryBound_iff_isChargeBound] at h ⊢
  exact h.liftM impl fun t => by
    simpa only [Pi.single, Function.update] using
      (isPerIndexQueryBound_iff_isChargeBound _ _).1 (hstep t)

end IsPerIndexQueryBound

/-! ### Total query bounds -/

/-- Total query bound: on every path, `oa` makes at most `n` queries, counted over all indices
together and with repeated queries counted each time. -/
@[expose]
def IsTotalQueryBound (oa : OracleComp spec α) (n : ℕ) : Prop :=
  oa.IsChargeBound (fun _ => (1 : ℕ)) n

/-- The remaining total budget decreases by one at each request. -/
theorem isTotalQueryBound_def (oa : OracleComp spec α) (n : ℕ) :
    IsTotalQueryBound oa n ↔ IsQueryBound oa n (fun _ b => 0 < b) (fun _ b => b - 1) :=
  PFunctor.FreeM.isChargeBound_one_iff_isTotalRollBound oa n

/-- A return makes no queries. -/
@[simp, grind .]
lemma isTotalQueryBound_pure (x : α) (n : ℕ) :
    IsTotalQueryBound (pure x : OracleComp spec α) n :=
  PFunctor.FreeM.isChargeBound_pure _

/-- `IsTotalQueryBound` is `IsRollBound` on the underlying `FreeM` with a
single-counter validity (`0 < b`) and cost (`b - 1`), independent of the
oracle index. -/
theorem isTotalQueryBound_iff_isRollBound (oa : OracleComp spec α) (n : ℕ) :
    IsTotalQueryBound oa n ↔
      PFunctor.FreeM.IsRollBound (P := spec.toPFunctor) oa n
        (fun _ b => 0 < b) (fun _ b => b - 1) :=
  isTotalQueryBound_def oa n

/-- Total query budgets are prefix charge bounds with unit charges. -/
theorem isTotalQueryBound_iff_isChargeBound (oa : OracleComp spec α) (n : ℕ) :
    IsTotalQueryBound oa n ↔ PFunctor.FreeM.IsChargeBound oa (fun _ => (1 : ℕ)) n :=
  Iff.rfl

/-- A single request requires one unit, even if its answer type is empty. -/
@[simp, grind =]
lemma isTotalQueryBound_query_iff (t : spec.Domain) (n : ℕ) :
    IsTotalQueryBound (liftM (spec.query t) : OracleComp spec _) n ↔ 0 < n := by
  simp [isTotalQueryBound_def]

@[simp, grind =]
lemma isTotalQueryBound_query_bind_iff {t : spec.Domain}
    {mx : spec.Range t → OracleComp spec α} {n : ℕ} :
    IsTotalQueryBound (liftM (query t) >>= mx) n ↔
      0 < n ∧ ∀ u, IsTotalQueryBound (mx u) (n - 1) := by
  simp only [isTotalQueryBound_def, isQueryBound_query_bind_iff]

/-- A computation makes no queries exactly when it is `pure x`. -/
theorem isTotalQueryBound_zero_iff {oa : OracleComp spec α} :
    IsTotalQueryBound oa 0 ↔ ∃ x, oa = pure x := by
  induction oa using OracleComp.inductionOn with
  | pure x => exact ⟨fun _ => ⟨x, rfl⟩, fun _ => isTotalQueryBound_pure _ _⟩
  | query_bind t mx _ =>
      rw [isTotalQueryBound_query_bind_iff]
      simp only [lt_irrefl, false_and, false_iff, not_exists]
      intro x h
      exact absurd (congrArg isPure h) (by simp)

lemma IsTotalQueryBound.mono {oa : OracleComp spec α} {n₁ n₂ : ℕ}
    (h : IsTotalQueryBound oa n₁) (hle : n₁ ≤ n₂) :
    IsTotalQueryBound oa n₂ :=
  PFunctor.FreeM.IsChargeBound.mono h hle

/-- Total query budgets add under sequencing. -/
lemma isTotalQueryBound_bind {oa : OracleComp spec α} {ob : α → OracleComp spec β}
    {n₁ n₂ : ℕ}
    (h1 : IsTotalQueryBound oa n₁) (h2 : ∀ x, IsTotalQueryBound (ob x) n₂) :
    IsTotalQueryBound (oa >>= ob) (n₁ + n₂) :=
  PFunctor.FreeM.IsChargeBound.bind h1 h2

/-- Total query budgets add under sequencing when the continuation is bounded on the structural
support of the prefix computation. -/
theorem isTotalQueryBound_bind_of_mem_support
    {oa : OracleComp spec α} {ob : α → OracleComp spec β}
    {prefixBound suffixBound : ℕ}
    (hprefix : IsTotalQueryBound oa prefixBound)
    (hsuffix : ∀ x ∈ support oa, IsTotalQueryBound (ob x) suffixBound) :
    IsTotalQueryBound (oa >>= ob) (prefixBound + suffixBound) :=
  PFunctor.FreeM.IsChargeBound.bind_support hprefix hsuffix

/-- If `oa >>= ob` has a total query bound `n`, then `oa` alone has total query bound `n`
(the continuation can only add queries, not remove them). -/
lemma IsTotalQueryBound.of_bind_left
    {oa : OracleComp spec α} {ob : α → OracleComp spec β} {n : ℕ}
    (h : IsTotalQueryBound (oa >>= ob) n) :
    IsTotalQueryBound oa n :=
  PFunctor.FreeM.IsChargeBound.of_bind_left h

/-- Mapping the result leaves the total query budget unchanged. -/
@[simp, grind =]
lemma isTotalQueryBound_map_iff (oa : OracleComp spec α) (f : α → β) (n : ℕ) :
    IsTotalQueryBound (f <$> oa) n ↔ IsTotalQueryBound oa n :=
  PFunctor.FreeM.isChargeBound_map_iff' f oa

/-- Forward-direction `seq` analogue of `isTotalQueryBound_bind`. Reduces to the bind case
via `seq_eq_bind_map` plus `isTotalQueryBound_map_iff` to discharge the constant continuation. -/
lemma isTotalQueryBound_seq {og : OracleComp spec (α → β)} {oa : OracleComp spec α}
    {n₁ n₂ : ℕ}
    (h1 : IsTotalQueryBound og n₁) (h2 : IsTotalQueryBound oa n₂) :
    IsTotalQueryBound (og <*> oa) (n₁ + n₂) := by
  rw [seq_eq_bind_map]
  exact isTotalQueryBound_bind h1
    (fun g => (isTotalQueryBound_map_iff oa g n₂).mpr h2)

/-- Transfer a total budget across a projection of the result. -/
lemma isTotalQueryBound_iff_of_map_eq
    {oa : OracleComp spec α} {ob : OracleComp spec β} {f : α → β} {n : ℕ}
    (h : f <$> oa = ob) :
    IsTotalQueryBound oa n ↔ IsTotalQueryBound ob n := by
  rw [← h]
  exact (isTotalQueryBound_map_iff oa f n).symm

/-- `Vector.ofFnM` makes at most the sum of the queries of its components. -/
lemma isTotalQueryBound_ofFnM {k : ℕ} (g : Fin k → OracleComp spec α) (budget : Fin k → ℕ)
    (h : ∀ i, IsTotalQueryBound (g i) (budget i)) :
    IsTotalQueryBound (Vector.ofFnM g) (∑ i, budget i) := by
  induction k with
  | zero => rw [Vector.ofFnM_zero]; exact isTotalQueryBound_pure _ _
  | succ k ih =>
      rw [Vector.ofFnM_succ, Fin.sum_univ_castSucc]
      refine isTotalQueryBound_bind (ih _ _ fun i => h i.castSucc) fun xs => ?_
      rw [bind_pure_comp, isTotalQueryBound_map_iff]
      exact h _

lemma not_isTotalQueryBound_bind_query_prefix_zero
    {oa : OracleComp spec α}
    {next : α → spec.Domain}
    {ob : ∀ x, spec.Range (next x) → OracleComp spec β} :
    ¬ IsTotalQueryBound
        (oa >>= fun x => liftM (spec.query (next x)) >>= ob x)
        0 := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      rw [pure_bind, isTotalQueryBound_query_bind_iff]
      simp
  | query_bind t mx ih =>
      rw [bind_assoc, isTotalQueryBound_query_bind_iff]
      simp

/-- If a computation is followed by a continuation that always starts with one query,
then a bound on the whole computation by `n + 1` yields a bound on the prefix by `n`. -/
lemma IsTotalQueryBound.of_bind_query_prefix [∀ t, Nonempty (spec.Range t)]
    {oa : OracleComp spec α}
    {next : α → spec.Domain}
    {ob : ∀ x, spec.Range (next x) → OracleComp spec β}
    {n : ℕ}
    (h :
      IsTotalQueryBound
        (oa >>= fun x => liftM (spec.query (next x)) >>= ob x)
        (n + 1)) :
    IsTotalQueryBound oa n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure _ => exact isTotalQueryBound_pure _ _
  | query_bind t mx ih =>
      rw [bind_assoc, isTotalQueryBound_query_bind_iff] at h
      rw [isTotalQueryBound_query_bind_iff]
      have hn : 0 < n := Nat.pos_of_ne_zero fun hz =>
        absurd (hz ▸ h.2 (Classical.arbitrary _)) not_isTotalQueryBound_bind_query_prefix_zero
      exact ⟨hn, fun u => ih u (n := n - 1) (Nat.sub_add_cancel hn ▸ h.2 u)⟩

/-- A total query bound implies a predicate-targeted bound for every predicate `p`. -/
theorem IsTotalQueryBound.isQueryBoundP {p : ι → Prop} [DecidablePred p] {oa : OracleComp spec α}
    {n : ℕ} (h : IsTotalQueryBound oa n) : IsQueryBoundP oa p n :=
  PFunctor.FreeM.IsChargeBound.mono_charge h fun t => by split <;> omega

/-- With the always-true predicate, `IsQueryBoundP` reduces to `IsTotalQueryBound`. -/
lemma isQueryBoundP_true_iff (oa : OracleComp spec α) (n : ℕ) :
    IsQueryBoundP oa (fun _ => True) n ↔ IsTotalQueryBound oa n := by
  simp [IsQueryBoundP, isTotalQueryBound_iff_isChargeBound]

/-- If `oa` makes at most `n` queries and from every state each handler step `(impl t).run s`
makes at most one query, then `(simulateQ impl oa).run s` makes at most `n` queries. -/
theorem IsTotalQueryBound.simulateQ_run_of_step {ι' : Type j} {spec' : OracleSpec.{j, u} ι'}
     {σ : Type u}
    {impl : QueryImpl spec (StateT σ (OracleComp spec'))}
    {oa : OracleComp spec α} {n : ℕ}
    (h : IsTotalQueryBound oa n)
    (hstep : ∀ t : spec.Domain, ∀ s : σ, IsTotalQueryBound ((impl t).run s) 1)
    (s : σ) :
    IsTotalQueryBound ((simulateQ impl oa).run s) n :=
  PFunctor.FreeM.IsChargeBound.run_liftM impl.toHandler hstep h s

/-- Stateless analogue of `IsTotalQueryBound.simulateQ_run_of_step`: when the simulation
target monad is `OracleComp spec'` directly (no `StateT` layer), every per-step bound
applies without an external state argument. Captures the `liftComp` shape, where each
source query becomes one query in the larger spec. -/
theorem IsTotalQueryBound.simulateQ_of_step {ι' : Type j} {spec' : OracleSpec.{j, u} ι'}
    {impl : QueryImpl spec (OracleComp spec')}
    {oa : OracleComp spec α} {n : ℕ}
    (h : IsTotalQueryBound oa n)
    (hstep : ∀ t : spec.Domain, IsTotalQueryBound (impl t) 1) :
    IsTotalQueryBound (simulateQ impl oa) n := by
  rw [isTotalQueryBound_iff_isChargeBound] at h ⊢
  exact h.liftM impl fun t => (isTotalQueryBound_iff_isChargeBound _ _).1 (hstep t)

/-- Generalisation of `IsTotalQueryBound.simulateQ_of_step` where each per-query handler
makes at most `step` queries (rather than at most `1`). The bound on the simulation is
`n * step`, where `n` is the bound on the source. -/
theorem IsTotalQueryBound.simulateQ_of_step_le {ι' : Type j} {spec' : OracleSpec.{j, u} ι'}
    {impl : QueryImpl spec (OracleComp spec')}
    {oa : OracleComp spec α} {n step : ℕ}
    (h : IsTotalQueryBound oa n)
    (hstep : ∀ t : spec.Domain, IsTotalQueryBound (impl t) step) :
    IsTotalQueryBound (simulateQ impl oa) (n * step) := by
  rw [isTotalQueryBound_iff_isChargeBound] at h ⊢
  simpa only [simulateQ, smul_eq_mul] using h.liftM_nsmul impl
    (fun t => (isTotalQueryBound_iff_isChargeBound _ _).1 (hstep t))

end OracleComp
