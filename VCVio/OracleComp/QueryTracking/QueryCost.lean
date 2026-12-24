/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.OracleComp.QueryTracking.WriterCost

/-!
# Query Cost of Programs Generic over `HasQuery`

This file measures the oracle queries of a program written for any monad with query access. Such
a program, `HasQuery.Program spec m α`, is a function of a `HasQuery spec m` instance. To measure
it, the file runs it with a handler `runtime : QueryImpl spec m` wrapped in
`QueryImpl.withAddCost runtime costFn` (`HasQuery.Program.withAddCost`). Each query `t` first adds
the charge `costFn t` to an additive cost kept in an `AddWriterT ω m` layer, and `runtime` then
answers it. The charge depends only on the query input, and every query is charged, including
one that `runtime` answers from a cache of its own. With `costFn := fun _ ↦ 1` the cost is the
number of queries.

Two kinds of statement are made about this run. The worst-case predicates
`HasQuery.UsesCostExactly`, `HasQuery.UsesCostAtMost` and `HasQuery.UsesCostAtLeast` say that the
recorded cost is exactly, at most or at least `w` on every execution. The expected cost
`HasQuery.expectedQueryCost` integrates a valuation `val : ω → ℝ≥0∞` of the recorded cost against
the subprobability distribution that `EvalDistSemantics m` gives to the run; the mass of failed
executions contributes `0`. Notations such as `Queries[ oa in runtime ] ≤ n` and
`ExpectedQueries[ oa in runtime ]` elaborate to these definitions without explicit monad
annotations.

## Main definitions

* `HasQuery.Program spec m α`: a program generic over a `HasQuery spec m` instance.
* `HasQuery.Program.eval`: runs a program with a handler `impl : QueryImpl spec m`.
* `HasQuery.Program.withAddCost`: runs a program with `impl.withAddCost costFn`, which records the
  sum of the charges.
* `HasQuery.UsesCostExactly`, `HasQuery.UsesCostAtMost`, `HasQuery.UsesCostAtLeast`: the recorded
  cost is exactly, at most or at least `w` on every execution.
* `HasQuery.UsesExactlyQueries`, `HasQuery.UsesAtMostQueries`, `HasQuery.UsesAtLeastQueries`: the
  same with unit charges: every execution makes exactly, at most or at least `n` queries.
* `HasQuery.expectedQueryCost`: the expected value of `val` at the recorded cost.
* `HasQuery.expectedQueries`: the expected number of queries.
* `HasQuery.queryCostDist`, `HasQuery.queryCountDist`: the recorded cost, or the number of
  queries, as a computation in `m`.
* The notations `Queries[ oa in runtime ]`, `QueryCost[ oa in runtime by costFn ]` (with `=`, `≤`
  or `≥`), `ExpectedQueries[ oa in runtime ]` and
  `ExpectedQueryCost[ oa in runtime by costFn using val ]`.

## Main statements

* `HasQuery.expectedQueryCost_le_of_usesCostAtMost`: a worst-case bound `w` gives the expected
  bound `val w` for a monotone measurable valuation `val`.
* `HasQuery.expectedQueries_le_of_usesAtMostQueries`: at most `n` queries on every execution give
  at most `n` queries in expectation.
* `HasQuery.expectedQueries_eq_of_usesExactlyQueries`: exactly `n` queries on every execution give
  exactly `n` in expectation, when the run loses no mass.
* `HasQuery.expectedQueries_eq_tsum_tail_probs`: the expected number of queries is
  `∑ i, Pr[i < number of queries]`.

## Implementation notes

`HasQuery.Computation` and `HasQuery.Program` are the same type `[HasQuery spec m] → m α`.
-/

@[expose] public section

open OracleSpec

namespace HasQuery

section programInstantiation

variable {ι : Type} {spec : OracleSpec ι} {m : Type → Type*} {α : Type}

/-- A program generic over a `HasQuery spec m` instance: given query access in `m`, it returns
a computation `m α`. Run it with a handler using `HasQuery.Program.eval`, or measure its queries
with `HasQuery.Program.withAddCost`. -/
abbrev Program (spec : OracleSpec ι) (m : Type → Type*) (α : Type) :=
  [HasQuery spec m] → m α

namespace Program

/-- Run the program `oa` with the handler `impl`, which answers each of its queries. -/
def eval (oa : Program spec m α) (impl : QueryImpl spec m) : m α := by
  letI := impl.toHasQuery
  exact oa

section instrumentation

variable [Monad m]

/-- Run the program `oa` with `impl.withAddCost costFn`: each query `t` first adds `costFn t` to
an additive cost in the `AddWriterT ω` layer and is then answered by `impl`. The result carries
the output and the sum of the charges. -/
def withAddCost {ω : Type} [AddMonoid ω]
    (oa : Program spec (AddWriterT ω m) α)
    (impl : QueryImpl spec m) (costFn : spec.Domain → ω) : AddWriterT ω m α := by
  letI := (impl.withAddCost costFn).toHasQuery
  exact oa

/-- Running a sequenced program with additive cost runs the two parts in sequence. -/
@[simp]
lemma withAddCost_bind {ω β : Type} [AddMonoid ω]
    (oa : Program spec (AddWriterT ω m) α) (f : α → Program spec (AddWriterT ω m) β)
    (impl : QueryImpl spec m) (costFn : spec.Domain → ω) :
    withAddCost (fun [HasQuery spec (AddWriterT ω m)] ↦ oa >>= fun a ↦ f a) impl costFn =
      withAddCost oa impl costFn >>= fun a ↦ withAddCost (f a) impl costFn := rfl

/-- A pure program run with additive cost is pure and records no cost. -/
@[simp]
lemma withAddCost_pure {ω : Type} [AddMonoid ω] (a : α)
    (impl : QueryImpl spec m) (costFn : spec.Domain → ω) :
    withAddCost (fun [HasQuery spec (AddWriterT ω m)] ↦ pure a) impl costFn = pure a := rfl

/-- Additive instrumentation interprets a query by recording its cost and delegating to the
underlying implementation. -/
@[simp]
lemma withAddCost_query {ω : Type} [AddMonoid ω]
    (impl : QueryImpl spec m) (costFn : spec.Domain → ω) (t : spec.Domain) :
    withAddCost
      (fun [HasQuery spec (AddWriterT ω m)] ↦ HasQuery.query (spec := spec) t)
      impl costFn = (do AddWriterT.addTell (costFn t); liftM (impl t)) := by
  simp [withAddCost]

/-- Run the program `oa` with `impl`, charging `1` per query: the recorded cost is the number
of queries. -/
abbrev withUnitCost (oa : Program spec (AddWriterT ℕ m) α)
    (impl : QueryImpl spec m) : AddWriterT ℕ m α :=
  withAddCost oa impl (fun _ ↦ 1)

theorem withUnitCost_eq_withAddCost (oa : Program spec (AddWriterT ℕ m) α)
    (impl : QueryImpl spec m) :
    withUnitCost oa impl = withAddCost oa impl (fun _ ↦ 1) := by
  rfl

end instrumentation

end Program
end programInstantiation

section queryBounds

variable {ι : Type} {spec : OracleSpec ι} {m : Type → Type*}
variable [Monad m] [LawfulMonad m]

lemma hasCost_withAddCost_query {ω : Type} [AddMonoid ω]
    (runtime : QueryImpl spec m) (costFn : spec.Domain → ω) (t : spec.Domain) :
    Cost[
      HasQuery.Program.withAddCost
        (fun [HasQuery spec (AddWriterT ω m)] =>
          HasQuery.query (spec := spec) (m := AddWriterT ω m) t)
        runtime costFn
    ] = costFn t := by
  simp [HasQuery.Program.withAddCost]

lemma queryBoundedAboveBy_withUnitCost_query
    [MonadAttach m] [ExactMonadAttach m]
    (runtime : QueryImpl spec m) (t : spec.Domain) :
    AddWriterT.QueryBoundedAboveBy
      (HasQuery.Program.withUnitCost
        (fun [HasQuery spec (AddWriterT ℕ m)] =>
          HasQuery.query (spec := spec) (m := AddWriterT ℕ m) t)
        runtime)
      1 := by
  simpa [HasQuery.Program.withUnitCost, HasQuery.Program.withAddCost] using
    AddWriterT.queryBoundedAboveBy_bind (n₁ := 1) (n₂ := 0)
      (AddWriterT.queryBoundedAboveBy_addTell 1)
      fun _ ↦ AddWriterT.queryBoundedAboveBy_monadLift (runtime t)

lemma queryBoundedBelowBy_withUnitCost_query
    [MonadAttach m] [ExactMonadAttach m]
    (runtime : QueryImpl spec m) (t : spec.Domain) :
    AddWriterT.QueryBoundedBelowBy
      (HasQuery.Program.withUnitCost
        (fun [HasQuery spec (AddWriterT ℕ m)] =>
          HasQuery.query (spec := spec) (m := AddWriterT ℕ m) t)
        runtime)
      1 := by
  simpa [HasQuery.Program.withUnitCost, HasQuery.Program.withAddCost] using
    AddWriterT.queryBoundedBelowBy_bind (n₁ := 1) (n₂ := 0)
      (AddWriterT.queryBoundedBelowBy_addTell 1)
      fun _ ↦ AddWriterT.queryBoundedBelowBy_monadLift (runtime t)

lemma queryCostExactly_withUnitCost_query
    [MonadAttach m] [ExactMonadAttach m]
    (runtime : QueryImpl spec m) (t : spec.Domain) :
    AddWriterT.QueryCostExactly
      (HasQuery.Program.withUnitCost
        (fun [HasQuery spec (AddWriterT ℕ m)] =>
          HasQuery.query (spec := spec) (m := AddWriterT ℕ m) t)
        runtime)
      1 :=
  ⟨queryBoundedAboveBy_withUnitCost_query runtime t,
    queryBoundedBelowBy_withUnitCost_query runtime t⟩

end queryBounds

section costAccounting

variable {ι : Type} {spec : OracleSpec ι} {m : Type → Type*} {α : Type}

/-- A computation generic over a `HasQuery spec m` instance. It is the same type as
`HasQuery.Program spec m α`. -/
abbrev Computation (spec : OracleSpec ι) (m : Type → Type*) (α : Type) :=
  [HasQuery spec m] → m α

section genericCost

variable [Monad m]

/-- When `oa` is run with `runtime.withAddCost costFn`, the recorded cost is `f` of the output
on every execution. -/
def UsesCostAs {ω : Type} [AddMonoid ω]
    (oa : Computation spec (AddWriterT ω m) α) (runtime : QueryImpl spec m)
    (costFn : spec.Domain → ω) (f : α → ω) : Prop :=
  AddWriterT.CostsAs (HasQuery.Program.withAddCost oa runtime costFn) f

/-- When `oa` is run with `runtime.withAddCost costFn`, every execution records the same cost
`w`. -/
def UsesCostExactly {ω : Type} [AddMonoid ω]
    (oa : Computation spec (AddWriterT ω m) α) (runtime : QueryImpl spec m)
    (costFn : spec.Domain → ω) (w : ω) : Prop :=
  Cost[ HasQuery.Program.withAddCost oa runtime costFn ] = w

/-- Worst-case upper bound: when `oa` is run with `runtime.withAddCost costFn`, every possible
result of the run, in the support given by `MonadAttach m`, records cost at most `w`. Unlike
`HasQuery.UsesCostAs`, it does not describe the cost as a function of the output. -/
def UsesCostAtMost {ω : Type} [AddMonoid ω] [Preorder ω] [MonadAttach m]
    [ExactMonadAttach m]
    (oa : Computation spec (AddWriterT ω m) α) (runtime : QueryImpl spec m)
    (costFn : spec.Domain → ω) (w : ω) : Prop :=
  AddWriterT.PathwiseCostAtMost (HasQuery.Program.withAddCost oa runtime costFn) w

/-- Worst-case lower bound: when `oa` is run with `runtime.withAddCost costFn`, every possible
result of the run records cost at least `w`. -/
def UsesCostAtLeast {ω : Type} [AddMonoid ω] [Preorder ω] [MonadAttach m]
    [ExactMonadAttach m]
    (oa : Computation spec (AddWriterT ω m) α) (runtime : QueryImpl spec m)
    (costFn : spec.Domain → ω) (w : ω) : Prop :=
  AddWriterT.PathwiseCostAtLeast (HasQuery.Program.withAddCost oa runtime costFn) w

lemma usesCostAtMost_of_usesCostExactly {ω : Type} [AddMonoid ω] [Preorder ω]
    [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]
    {oa : Computation spec (AddWriterT ω m) α} {runtime : QueryImpl spec m}
    {costFn : spec.Domain → ω} {w b : ω}
    (h : HasQuery.UsesCostExactly oa runtime costFn w) (hwb : w ≤ b) :
    HasQuery.UsesCostAtMost oa runtime costFn b :=
  AddWriterT.pathwiseCostAtMost_of_hasCost h hwb

lemma usesCostAtLeast_of_usesCostExactly {ω : Type} [AddMonoid ω] [Preorder ω]
    [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]
    {oa : Computation spec (AddWriterT ω m) α} {runtime : QueryImpl spec m}
    {costFn : spec.Domain → ω} {w b : ω}
    (h : HasQuery.UsesCostExactly oa runtime costFn w) (hbw : b ≤ w) :
    HasQuery.UsesCostAtLeast oa runtime costFn b :=
  AddWriterT.pathwiseCostAtLeast_of_hasCost h hbw

lemma usesCostAtMost_query_of_le {ω : Type} [AddMonoid ω] [Preorder ω]
    [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]
    (runtime : QueryImpl spec m) (costFn : spec.Domain → ω) (t : spec.Domain) {b : ω}
    (ht : costFn t ≤ b) :
    HasQuery.UsesCostAtMost
      (fun [HasQuery spec (AddWriterT ω m)] =>
        HasQuery.query (spec := spec) (m := AddWriterT ω m) t)
      runtime costFn b :=
  usesCostAtMost_of_usesCostExactly
    (hasCost_withAddCost_query (runtime := runtime) (costFn := costFn) (t := t))
    ht

/-- Every execution of `oa` with `runtime` makes exactly `n` queries: `HasQuery.UsesCostExactly`
with the charge `1` per query. -/
def UsesExactlyQueries (oa : Computation spec (AddWriterT ℕ m) α)
    (runtime : QueryImpl spec m) (n : ℕ) : Prop :=
  HasQuery.UsesCostExactly oa runtime (fun _ ↦ 1) n

/-- Every possible execution of `oa` with `runtime` makes at most `n` queries: the cost of the
run with the charge `1` per query is at most `n` on every possible result. -/
def UsesAtMostQueries [MonadAttach m] [ExactMonadAttach m]
    (oa : Computation spec (AddWriterT ℕ m) α)
    (runtime : QueryImpl spec m) (n : ℕ) : Prop :=
  AddWriterT.QueryBoundedAboveBy (HasQuery.Program.withUnitCost oa runtime) n

/-- Every possible execution of `oa` with `runtime` makes at least `n` queries: the cost of the
run with the charge `1` per query is at least `n` on every possible result. -/
def UsesAtLeastQueries [MonadAttach m] [ExactMonadAttach m]
    (oa : Computation spec (AddWriterT ℕ m) α)
    (runtime : QueryImpl spec m) (n : ℕ) : Prop :=
  AddWriterT.QueryBoundedBelowBy (HasQuery.Program.withUnitCost oa runtime) n

lemma usesAtMostQueries_of_usesExactlyQueries
    [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]
    {oa : Computation spec (AddWriterT ℕ m) α} {runtime : QueryImpl spec m}
    {n b : ℕ} (h : HasQuery.UsesExactlyQueries oa runtime n) (hnb : n ≤ b) :
    HasQuery.UsesAtMostQueries oa runtime b :=
  usesCostAtMost_of_usesCostExactly h hnb

lemma usesAtLeastQueries_of_usesExactlyQueries
    [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]
    {oa : Computation spec (AddWriterT ℕ m) α} {runtime : QueryImpl spec m}
    {n b : ℕ} (h : HasQuery.UsesExactlyQueries oa runtime n) (hbn : b ≤ n) :
    HasQuery.UsesAtLeastQueries oa runtime b :=
  usesCostAtLeast_of_usesCostExactly h hbn

end genericCost

section expectedCost

variable [Monad m] [EvalDistSemantics m]

/-- The expected weighted query cost of `oa` run with `runtime.withAddCost costFn`, valued by
`val`. Each query `t` is charged `costFn t`. The expectation integrates `val` of the recorded cost
against the subprobability distribution that `EvalDistSemantics m` gives to the run; failed
executions contribute `0`.

The unit-cost query-counting notion [`HasQuery.expectedQueries`] is a specialization of this
definition with `costFn := fun _ ↦ 1` and `val := fun n ↦ (n : ENNReal)`. -/
noncomputable def expectedQueryCost {ω : Type} [MeasurableSpace ω] [AddMonoid ω]
    (oa : Computation spec (AddWriterT ω m) α) (runtime : QueryImpl spec m)
    (costFn : spec.Domain → ω) (val : ω → ENNReal) : ENNReal :=
  AddWriterT.expectedCost (HasQuery.Program.withAddCost oa runtime costFn) val

/-- The recorded cost of `oa` run with `runtime.withAddCost costFn`, as a computation in `m`. -/
abbrev queryCostDist {ω : Type} [AddMonoid ω]
    (oa : Computation spec (AddWriterT ω m) α) (runtime : QueryImpl spec m)
    (costFn : spec.Domain → ω) : m ω :=
  AddWriterT.costs (HasQuery.Program.withAddCost oa runtime costFn)

/-- The number of queries that `oa` makes when run with `runtime`, as a computation in `m`. -/
abbrev queryCountDist
    (oa : Computation spec (AddWriterT ℕ m) α) (runtime : QueryImpl spec m) : m ℕ :=
  HasQuery.queryCostDist oa runtime (fun _ ↦ 1)

/-- The expected number of oracle queries made by `oa` when run with `runtime`, under the
distribution that `EvalDistSemantics m` gives to the run. -/
noncomputable abbrev expectedQueries
    (oa : Computation spec (AddWriterT ℕ m) α) (runtime : QueryImpl spec m) : ENNReal :=
  HasQuery.expectedQueryCost oa runtime (fun _ ↦ 1) (fun n ↦ (n : ENNReal))

/-- The total mass of the recorded cost of `oa` run with `runtime.withAddCost costFn`: the
probability that the run does not fail. -/
noncomputable def queryCostMass {ω : Type} [MeasurableSpace ω] [AddMonoid ω]
    (oa : Computation spec (AddWriterT ω m) α) (runtime : QueryImpl spec m)
    (costFn : spec.Domain → ω) : ENNReal :=
  AddWriterT.costMass (HasQuery.Program.withAddCost oa runtime costFn)

/-- The recorded cost of `oa` run with `runtime.withAddCost costFn` is at most `w` almost
surely under the distribution of `EvalDistSemantics m`. -/
noncomputable def AEUsesCostAtMost {ω : Type} [MeasurableSpace ω] [AddMonoid ω] [Preorder ω]
    (oa : Computation spec (AddWriterT ω m) α) (runtime : QueryImpl spec m)
    (costFn : spec.Domain → ω) (w : ω) : Prop :=
  AddWriterT.AECostAtMost (HasQuery.Program.withAddCost oa runtime costFn) w

/-- The recorded cost of `oa` run with `runtime.withAddCost costFn` is at least `w` almost
surely under the distribution of `EvalDistSemantics m`. -/
noncomputable def AEUsesCostAtLeast {ω : Type} [MeasurableSpace ω] [AddMonoid ω] [Preorder ω]
    (oa : Computation spec (AddWriterT ω m) α) (runtime : QueryImpl spec m)
    (costFn : spec.Domain → ω) (w : ω) : Prop :=
  AddWriterT.AECostAtLeast (HasQuery.Program.withAddCost oa runtime costFn) w

/-- An almost-everywhere upper query-cost bound bounds every monotone expected valuation. -/
theorem expectedQueryCost_le_of_aeUsesCostAtMost
    {ω : Type} [MeasurableSpace ω] [AddMonoid ω] [Preorder ω]
    {oa : Computation spec (AddWriterT ω m) α} {runtime : QueryImpl spec m}
    {costFn : spec.Domain → ω} {w : ω} {val : ω → ENNReal}
    (h : HasQuery.AEUsesCostAtMost oa runtime costFn w) (hval : Monotone val) :
    HasQuery.expectedQueryCost oa runtime costFn val ≤ val w :=
  AddWriterT.expectedCost_le_of_aeCostAtMost _ h hval

/-- An almost-everywhere lower query-cost bound gives a lower expected bound when the
instrumented computation is lossless. -/
theorem le_expectedQueryCost_of_aeUsesCostAtLeast
    {ω : Type} [MeasurableSpace ω] [AddMonoid ω] [Preorder ω]
    {oa : Computation spec (AddWriterT ω m) α} {runtime : QueryImpl spec m}
    {costFn : spec.Domain → ω} {w : ω} {val : ω → ENNReal}
    (h : HasQuery.AEUsesCostAtLeast oa runtime costFn w) (hval : Monotone val)
    (hmass : HasQuery.queryCostMass oa runtime costFn = 1) :
    val w ≤ HasQuery.expectedQueryCost oa runtime costFn val :=
  AddWriterT.le_expectedCost_of_aeCostAtLeast _ h hval hmass

/-- If weighted query cost is a function of the final output, its expectation is the integral of
that function over the instrumented output measure. -/
theorem expectedQueryCost_eq_lintegral_outputs_of_usesCostAs
    [LawfulMonad m] [LawfulEvalDistSemantics m] [MeasurableSpace α]
    {ω : Type} [MeasurableSpace ω] [AddMonoid ω]
    {oa : Computation spec (AddWriterT ω m) α} {runtime : QueryImpl spec m}
    {costFn : spec.Domain → ω} {f : α → ω} {val : ω → ENNReal}
    (h : HasQuery.UsesCostAs oa runtime costFn f) (hf : Measurable f)
    (hval : Measurable val) :
    HasQuery.expectedQueryCost oa runtime costFn val =
      ∫⁻ a, val (f a) ∂𝒟[AddWriterT.outputs
        (HasQuery.Program.withAddCost oa runtime costFn)] :=
  AddWriterT.expectedCost_eq_lintegral_outputs_of_costsAs h hf hval

/-- Tail-sum formula for the expected number of oracle queries made by `oa` in `runtime`:

`E[number of queries] = ∑ i, Pr[i < number of queries]`.

This is the generic `HasQuery` version of [`AddWriterT.expectedCostNat_eq_tsum_tail_probs`]. -/
lemma expectedQueries_eq_tsum_tail_probs
    [LawfulMonad m] [LawfulEvalDistSemantics m]
    (oa : Computation spec (AddWriterT ℕ m) α) (runtime : QueryImpl spec m) :
    HasQuery.expectedQueries oa runtime =
      ∑' i : ℕ, Pr{let c ← HasQuery.queryCountDist oa runtime}[i < c] := by
  simpa [HasQuery.expectedQueryCost, HasQuery.queryCountDist, HasQuery.queryCostDist,
    AddWriterT.expectedCostNat, HasQuery.Program.withUnitCost_eq_withAddCost] using
    AddWriterT.expectedCostNat_eq_tsum_tail_probs (oa := HasQuery.Program.withUnitCost oa runtime)

/-- Tail domination bounds expected query count.

If `Pr[i < number of queries] ≤ a i` for every `i`, then
`ExpectedQueries[ oa in runtime ] ≤ ∑ i, a i`. -/
lemma expectedQueries_le_tsum_of_tail_probs_le
    [LawfulMonad m] [LawfulEvalDistSemantics m]
    (oa : Computation spec (AddWriterT ℕ m) α) (runtime : QueryImpl spec m)
    {a : ℕ → ENNReal}
    (h : ∀ i : ℕ, Pr{let c ← HasQuery.queryCountDist oa runtime}[i < c] ≤ a i) :
    HasQuery.expectedQueries oa runtime ≤ ∑' i : ℕ, a i :=
  (HasQuery.expectedQueries_eq_tsum_tail_probs oa runtime).trans_le (tsum_le_tsum h)

/-- Finite tail-sum formula for expected query count under a pathwise upper bound.

If `oa` uses at most `n` oracle queries in every execution, then its expected query count is the
finite sum of the probabilities that the query count exceeds `i`, for `i < n`. -/
lemma expectedQueries_eq_sum_tail_probs_of_usesAtMostQueries
    [LawfulMonad m] [LawfulEvalDistSemantics m]
    [MonadAttach m] [ExactMonadAttach m]
    {oa : Computation spec (AddWriterT ℕ m) α} {runtime : QueryImpl spec m} {n : ℕ}
    (h : HasQuery.UsesAtMostQueries oa runtime n) :
    HasQuery.expectedQueries oa runtime =
      ∑ i ∈ Finset.range n,
        Pr{let c ← HasQuery.queryCountDist oa runtime}[i < c] := by
  simpa [HasQuery.expectedQueryCost, HasQuery.queryCostDist,
    HasQuery.Program.withUnitCost_eq_withAddCost] using
    (AddWriterT.expectedCostNat_eq_sum_tail_probs_of_pathwiseCostAtMost
      (oa := HasQuery.Program.withUnitCost oa runtime) h)

lemma expectedQueryCost_le_of_usesCostAtMost
    [LawfulMonad m] [LawfulEvalDistSemantics m]
    [MonadAttach m] [ExactMonadAttach m]
    {ω : Type} [MeasurableSpace ω] [AddMonoid ω] [Preorder ω]
    {oa : Computation spec (AddWriterT ω m) α} {runtime : QueryImpl spec m}
    {costFn : spec.Domain → ω} {w : ω} {val : ω → ENNReal}
    (h : HasQuery.UsesCostAtMost oa runtime costFn w) (hval : Monotone val)
    (hvalMeas : Measurable val) :
    HasQuery.expectedQueryCost oa runtime costFn val ≤ val w :=
  AddWriterT.expectedCost_le_of_pathwiseCostAtMost h hval hvalMeas

lemma expectedQueryCost_eq_tsum_outputs_of_usesCostAs
    [LawfulMonad m] [LawfulEvalDistSemantics m]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    {ω : Type} [MeasurableSpace ω] [AddMonoid ω]
    {oa : Computation spec (AddWriterT ω m) α} {runtime : QueryImpl spec m}
    {costFn : spec.Domain → ω} {f : α → ω} {val : ω → ENNReal}
    (h : HasQuery.UsesCostAs oa runtime costFn f) (hf : Measurable f)
    (hval : Measurable val) :
    HasQuery.expectedQueryCost oa runtime costFn val =
      ∑' a : α, 𝒟[AddWriterT.outputs
        (HasQuery.Program.withAddCost oa runtime costFn)] {a} * val (f a) :=
  AddWriterT.expectedCost_eq_tsum_outputs_of_costsAs h hf hval

lemma expectedQueries_le_of_usesAtMostQueries
    [LawfulMonad m] [LawfulEvalDistSemantics m]
    [MonadAttach m] [ExactMonadAttach m]
    {oa : Computation spec (AddWriterT ℕ m) α} {runtime : QueryImpl spec m} {n : ℕ}
    (h : HasQuery.UsesAtMostQueries oa runtime n) :
    HasQuery.expectedQueries oa runtime ≤ n := by
  simpa [HasQuery.expectedQueryCost, HasQuery.Program.withUnitCost_eq_withAddCost] using
    (AddWriterT.expectedCost_le_of_pathwiseCostAtMost
      (oa := HasQuery.Program.withUnitCost oa runtime) (w := n) (val := fun k ↦ (k : ENNReal)) h
      Nat.mono_cast Measurable.of_discrete)

end expectedCost

section losslessExpectedCost

variable [Monad m] [LawfulMonad m]
  [EvalDistSemantics m] [LawfulEvalDistSemantics m]

lemma le_expectedQueryCost_of_usesCostAtLeast
    [MonadAttach m] [ExactMonadAttach m]
    {ω : Type} [MeasurableSpace ω] [AddMonoid ω] [Preorder ω]
    {oa : Computation spec (AddWriterT ω m) α} {runtime : QueryImpl spec m}
    {costFn : spec.Domain → ω} {w : ω} {val : ω → ENNReal}
    [MeasureTheory.IsProbabilityMeasure 𝒟[HasQuery.queryCostDist oa runtime costFn]]
    (h : HasQuery.UsesCostAtLeast oa runtime costFn w) (hval : Monotone val)
    (hvalMeas : Measurable val) :
    val w ≤ HasQuery.expectedQueryCost oa runtime costFn val := by
  simpa [HasQuery.expectedQueryCost, HasQuery.Program.withUnitCost_eq_withAddCost] using
    (AddWriterT.le_expectedCost_of_pathwiseCostAtLeast
      (oa := HasQuery.Program.withAddCost oa runtime costFn) (w := w) (val := val) h hval hvalMeas)

lemma expectedQueryCost_eq_of_usesCostExactly
    {ω : Type} [MeasurableSpace ω] [AddMonoid ω]
    {oa : Computation spec (AddWriterT ω m) α} {runtime : QueryImpl spec m}
    {costFn : spec.Domain → ω} {w : ω} {val : ω → ENNReal}
    [MeasureTheory.IsProbabilityMeasure 𝒟[HasQuery.queryCostDist oa runtime costFn]]
    (h : HasQuery.UsesCostExactly oa runtime costFn w) (hval : Measurable val) :
    HasQuery.expectedQueryCost oa runtime costFn val = val w := by
  exact AddWriterT.expectedCost_eq_of_hasCost
    (HasQuery.Program.withAddCost oa runtime costFn) val hval h

lemma le_expectedQueries_of_usesAtLeastQueries
    [MonadAttach m] [ExactMonadAttach m]
    {oa : Computation spec (AddWriterT ℕ m) α} {runtime : QueryImpl spec m} {n : ℕ}
    [MeasureTheory.IsProbabilityMeasure 𝒟[HasQuery.queryCountDist oa runtime]]
    (h : HasQuery.UsesAtLeastQueries oa runtime n) :
    (n : ENNReal) ≤ HasQuery.expectedQueries oa runtime := by
  simpa [HasQuery.expectedQueryCost, HasQuery.Program.withUnitCost_eq_withAddCost] using
    (AddWriterT.le_expectedCost_of_pathwiseCostAtLeast
      (oa := HasQuery.Program.withUnitCost oa runtime) (w := n) (val := fun k ↦ (k : ENNReal)) h
      Nat.mono_cast Measurable.of_discrete)

lemma expectedQueries_eq_of_usesAtMostQueries_of_usesAtLeastQueries
    [MonadAttach m] [ExactMonadAttach m]
    {oa : Computation spec (AddWriterT ℕ m) α} {runtime : QueryImpl spec m} {n : ℕ}
    [MeasureTheory.IsProbabilityMeasure 𝒟[HasQuery.queryCountDist oa runtime]]
    (hUpper : HasQuery.UsesAtMostQueries oa runtime n)
    (hLower : HasQuery.UsesAtLeastQueries oa runtime n) :
    HasQuery.expectedQueries oa runtime = n :=
  le_antisymm
    (expectedQueries_le_of_usesAtMostQueries hUpper)
    (le_expectedQueries_of_usesAtLeastQueries hLower)

lemma expectedQueries_eq_of_usesExactlyQueries
    [MonadAttach m] [ExactMonadAttach m]
    {oa : Computation spec (AddWriterT ℕ m) α} {runtime : QueryImpl spec m} {n : ℕ}
    [MeasureTheory.IsProbabilityMeasure 𝒟[HasQuery.queryCountDist oa runtime]]
    (h : HasQuery.UsesExactlyQueries oa runtime n) :
    HasQuery.expectedQueries oa runtime = n :=
  expectedQueries_eq_of_usesAtMostQueries_of_usesAtLeastQueries
    (m := m) (oa := oa) (runtime := runtime) (n := n)
    (usesAtMostQueries_of_usesExactlyQueries h le_rfl)
    (usesAtLeastQueries_of_usesExactlyQueries h le_rfl)

end losslessExpectedCost

/-- `Queries[ oa in runtime ] = n` means that the generic `HasQuery` computation `oa` makes
exactly `n` oracle queries when instantiated in `runtime` and instrumented with unit additive
cost per query.

The computation `oa` is written in direct `HasQuery` style. The notation elaborates it against
the unit-cost analysis monad induced by `runtime`, so statements can usually be written without
explicit monad annotations such as `m := AddWriterT ℕ m`. -/
syntax:max "Queries[ " term " in " term " ]" " = " term:50 : term

macro_rules
  | `(Queries[ $oa in $runtime ] = $n) =>
      `(HasQuery.UsesExactlyQueries
          (((fun [HasQuery _ _] => $oa) : [HasQuery _ (AddWriterT ℕ _)] → AddWriterT ℕ _ _))
          $runtime $n)

/-- `Queries[ oa in runtime ] ≤ n` means that every execution path of `oa` makes at most `n`
oracle queries when run in the unit-cost instrumentation of `runtime`.

This packages the common cryptographic statement “the construction uses at most `n` queries” on
top of [`HasQuery.UsesAtMostQueries`]. -/
syntax:max "Queries[ " term " in " term " ]" " ≤ " term:50 : term

macro_rules
  | `(Queries[ $oa in $runtime ] ≤ $n) =>
      `(HasQuery.UsesAtMostQueries
          (((fun [HasQuery _ _] => $oa) : [HasQuery _ (AddWriterT ℕ _)] → AddWriterT ℕ _ _))
          $runtime $n)

/-- `Queries[ oa in runtime ] ≥ n` means that every execution of `oa` in the unit-cost
instrumentation of `runtime` incurs at least `n` query-cost units.

This is less common than the exact and upper-bound forms, but it is useful for statements saying
that a construction must query the oracle at least a certain number of times. -/
syntax:max "Queries[ " term " in " term " ]" " ≥ " term:50 : term

macro_rules
  | `(Queries[ $oa in $runtime ] ≥ $n) =>
      `(HasQuery.UsesAtLeastQueries
          (((fun [HasQuery _ _] => $oa) : [HasQuery _ (AddWriterT ℕ _)] → AddWriterT ℕ _ _))
          $runtime $n)

/-- `QueryCost[ oa in runtime ] = n` is the unit-cost specialization of weighted query cost:
each oracle query contributes additive cost `1`, so the total query cost is just the number of
queries made by `oa`. -/
syntax:max "QueryCost[ " term " in " term " ]" " = " term:50 : term

macro_rules
  | `(QueryCost[ $oa in $runtime ] = $w) =>
      `(HasQuery.UsesExactlyQueries
          (((fun [HasQuery _ _] => $oa) : [HasQuery _ (AddWriterT ℕ _)] → AddWriterT ℕ _ _))
          $runtime $w)

/-- `QueryCost[ oa in runtime by costFn ] = w` means that `oa`, instantiated in `runtime` and
instrumented so that each query `t` contributes cost `costFn t`, has constant total query cost
`w`.

Use this when the cost model is not unit cost, for example when different query families or
different query shapes carry different weights. -/
syntax:max "QueryCost[ " term " in " term " by " term " ]" " = " term:50 : term

macro_rules
  | `(QueryCost[ $oa in $runtime by $costFn ] = $w) =>
      `(HasQuery.UsesCostExactly
          (((fun [HasQuery _ _] => $oa) : [HasQuery _ (AddWriterT _ _)] → AddWriterT _ _ _))
          $runtime $costFn $w)

/-- `QueryCost[ oa in runtime ] ≤ n` is the unit-cost specialization of pathwise query-cost upper
bounds. It says that every execution of `oa` makes at most `n` oracle queries. -/
syntax:max "QueryCost[ " term " in " term " ]" " ≤ " term:50 : term

macro_rules
  | `(QueryCost[ $oa in $runtime ] ≤ $w) =>
      `(HasQuery.UsesAtMostQueries
          (((fun [HasQuery _ _] => $oa) : [HasQuery _ (AddWriterT ℕ _)] → AddWriterT ℕ _ _))
          $runtime $w)

/-- `QueryCost[ oa in runtime by costFn ] ≤ w` means that every execution path of `oa` has total
query cost bounded above by `w` under the weighting function `costFn`.

This is the weighted analogue of [`Queries[ oa in runtime ] ≤ n`]. -/
syntax:max "QueryCost[ " term " in " term " by " term " ]" " ≤ " term:50 : term

macro_rules
  | `(QueryCost[ $oa in $runtime by $costFn ] ≤ $w) =>
      `(HasQuery.UsesCostAtMost
          (((fun [HasQuery _ _] => $oa) : [HasQuery _ (AddWriterT _ _)] → AddWriterT _ _ _))
          $runtime $costFn $w)

/-- `QueryCost[ oa in runtime ] ≥ n` is the unit-cost specialization of pathwise query-cost lower
bounds. It says that every execution of `oa` makes at least `n` oracle queries. -/
syntax:max "QueryCost[ " term " in " term " ]" " ≥ " term:50 : term

macro_rules
  | `(QueryCost[ $oa in $runtime ] ≥ $w) =>
      `(HasQuery.UsesAtLeastQueries
          (((fun [HasQuery _ _] => $oa) : [HasQuery _ (AddWriterT ℕ _)] → AddWriterT ℕ _ _))
          $runtime $w)

/-- `QueryCost[ oa in runtime by costFn ] ≥ w` means that every execution path of `oa` has total
query cost bounded below by `w` under the weighting function `costFn`.

This is the weighted analogue of [`Queries[ oa in runtime ] ≥ n`]. -/
syntax:max "QueryCost[ " term " in " term " by " term " ]" " ≥ " term:50 : term

macro_rules
  | `(QueryCost[ $oa in $runtime by $costFn ] ≥ $w) =>
      `(HasQuery.UsesCostAtLeast
          (((fun [HasQuery _ _] => $oa) : [HasQuery _ (AddWriterT _ _)] → AddWriterT _ _ _))
          $runtime $costFn $w)

/-- `ExpectedQueryCost[ oa in runtime ]` is the expected number of oracle queries made by `oa`
when run in `runtime`, viewed as the unit-cost specialization of weighted expected query cost. -/
syntax:max "ExpectedQueryCost[ " term " in " term " ]" : term

macro_rules
  | `(ExpectedQueryCost[ $oa in $runtime ]) =>
      `(HasQuery.expectedQueryCost
          (((fun [HasQuery _ _] => $oa) : [HasQuery _ (AddWriterT ℕ _)] → AddWriterT ℕ _ _))
          $runtime (fun _ ↦ 1) (fun n ↦ (n : ENNReal)))

/-- `ExpectedQueryCost[ oa in runtime by costFn using val ]` is the expected weighted query cost of
`oa` when instantiated in `runtime`.

Each query `t` contributes additive cost `costFn t`, and the total cost is then valued by
`val : ω → ENNReal` before taking expectation. This is the primary expected-cost term for generic
`HasQuery` constructions. -/
syntax:max "ExpectedQueryCost[ " term " in " term " by " term " using " term " ]" : term

macro_rules
  | `(ExpectedQueryCost[ $oa in $runtime by $costFn using $val ]) =>
      `(HasQuery.expectedQueryCost
          (((fun [HasQuery _ _] => $oa) : [HasQuery _ (AddWriterT _ _)] → AddWriterT _ _ _))
          $runtime $costFn $val)

/-- `ExpectedQueries[ oa in runtime ]` is the expected number of oracle queries made by `oa` when
run in `runtime`, with each query carrying unit additive cost.

The result is an `ℝ≥0∞` expectation, so it can be compared directly against natural-number
bounds such as `ExpectedQueries[ oa in runtime ] ≤ n`.

This is the unit-cost specialization of
[`ExpectedQueryCost[ oa in runtime by costFn using val ]`], with `costFn := fun _ ↦ 1` and
`val := fun n ↦ (n : ENNReal)`. -/
syntax:max "ExpectedQueries[ " term " in " term " ]" : term

macro_rules
  | `(ExpectedQueries[ $oa in $runtime ]) =>
      `(HasQuery.expectedQueries
          (((fun [HasQuery _ _] => $oa) : [HasQuery _ (AddWriterT ℕ _)] → AddWriterT ℕ _ _))
          $runtime)

end costAccounting

end HasQuery
