/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Alexander Hicks
-/

module
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import VCVio.OracleComp.QueryTracking.QueryCost

/-!
# Cost Models for Oracle Computations

A cost model `cm : CostModel spec ω` charges `cm.queryCost t : ω` for each query `t` that a
computation `oa : OracleComp spec α` makes, and the charges of successive queries add up in the
commutative monoid `ω`. The charge depends only on the query input. It does not see the answer,
it does not measure the work done between queries, and a repeated query is charged again. Typical
cost types are `ℕ`, where `CostModel.unit` counts queries, `ℝ≥0∞`, and vectors `ι → ℕ` with one
coordinate per oracle.

The file gives two kinds of bound. `WorstCaseCostBound oa cm B` is a worst-case bound: along every
completed path of `oa`, that is for every sequence of answers that leads to a result, the total
charge is at most `B`. It needs no distribution on the answers. `expectedCost oa cm val` is an
expectation: it values the total charge with `val : ω → ℝ≥0∞` and averages it over the answers,
drawn from the answer distribution of the instance `OracleSpec.AnswerMeasure spec`.
`ExpectedCostBound` bounds it. A worst-case bound gives an expected bound
(`WorstCaseCostBound.toExpectedCostBound`).

To compute the expectation, `instrumentedRun oa cm` runs `oa` against its own oracles with the
cost oracle `addCostOracle cm.queryCost`. Each query `t` first adds `cm.queryCost t` to a cost
kept in an `AddWriterT ω` layer and is then made unchanged. `costDist oa cm` reads off the output
together with the total charge.

## Main definitions

* `CostModel spec ω`: a charge `queryCost t : ω` for each query input `t`.
* `CostModel.unit`: the charge `1` for every query. Its total cost is the number of queries.
* `WorstCaseCostBound oa cm B`: every completed path of `oa` has total charge at most `B`.
* `addCostOracle costFn`: the oracle that makes each query `t` of a computation unchanged after
  adding `costFn t` to an `AddWriterT ω` cost.
* `instrumentedRun oa cm`: the run `simulateQ (addCostOracle cm.queryCost) oa`, which records the
  total charge of `oa`.
* `costDist oa cm`: the output of `oa` together with its total charge, as an `OracleComp`.
* `expectedCost oa cm val`: the expected value of `val` at the total charge, with answers drawn
  from `AnswerMeasure spec`.
* `ExpectedCostBound oa cm val B`: the inequality `expectedCost oa cm val ≤ B`.

## Main statements

* `support_costDist_eq_range_path`: the possible results of `costDist oa cm` are the outputs of
  the completed paths of `oa`, each with the charge of its path.
* `worstCaseCostBound_iff_support_bound`: a worst-case bound is a bound on the recorded charge of
  every possible result of `costDist oa cm`.
* `fst_map_costDist`: dropping the charge from `costDist oa cm` gives back `oa`.
* `costDist_pure`, `costDist_bind`, `costDist_query`, `costDist_map`: the equations of `costDist`.
* `WorstCaseCostBound.bind`: worst-case bounds add under sequencing.
* `WorstCaseCostBound.toExpectedCostBound`: a worst-case bound `B` gives the expected bound
  `val B` for a monotone measurable valuation `val`.
* `prEvent_costDist_gt_le_expectedCost_div`: Markov's inequality for the total charge.
* `WorstCaseCostBound.toIsTotalQueryBound_unit` and
  `IsPerIndexQueryBound.toWorstCaseCostBound_unit_sum`: the relation of unit-cost bounds to query
  bounds.

## Implementation notes

`addCostOracle` is `(QueryImpl.id' spec).withAddCost`, and `QueryImpl.withAddCost` writes the
charge of a query before it runs the handler. It is PolyFun's charge writer
`PFunctor.Handler.withChargeW` on the identity handler (`addCostOracle_eq_withChargeW`), and
`WorstCaseCostBound` is stated with PolyFun's path charge `PFunctor.FreeM.Path.charge`. PolyFun
proves the general laws of both. A query whose answer type is empty has no completed path through
it, and `WorstCaseCostBound` therefore says nothing about it.

An upper bound uses the order on `ω`. With signed charges, a refund can cancel an earlier charge,
and a bound on completed paths says nothing about their prefixes. Reversing the order turns an
upper bound into a lower bound. With idempotent addition (such as `max`) or saturating addition,
many unit charges can add up to the value of one. A nonnegative, canonically ordered cost type is
therefore not by itself a query counter. A cost bound counts operations only for counting
arithmetic with a counting charge table, such as natural-number vectors with unit charges in the
chosen coordinates. A nonnegative model may also leave work out or charge zero for a query, and
each model must say what it does not charge. PolyFun's
[cost guide](https://github.com/Verified-zkEVM/PolyFun/blob/main/docs/guides/cost.md) discusses
these cases.

`CostModel` and `WorstCaseCostBound` read only the query tree of a program and the charge along each
completed path. Their query index, responses, results and cost type have independent universes.
`instrumentedRun`, and with it `costDist`, `expectedCost` and `ExpectedCostBound`, runs `simulateQ`
into `AddWriterT ω (OracleComp spec)`, defined in `ToMathlib/Control/WriterT.lean`. A writer layer
is `OracleComp spec (α × Multiplicative ω)`, and `simulateQ` folds into a monad whose inputs are in
the response universe. The responses, the results and the cost type therefore share one universe
there, and only the query index is independent. `worstCaseCostBound_iff_support_bound` and
`worstCaseCostBound_iff_pathwiseCostAtMost` relate the two layers in that shared universe.
Probability events (`Pr{…}[…]`, through PolyFun's `prEvent`, which evaluates a computation of
`Prop`), natural-valued costs and the bridge to per-index query bounds are stated in `Type`.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal

universe uι v uα w u

/-! ## Cost models and worst-case bounds -/

section Paths

variable {ι : Type uι} {spec : OracleSpec.{uι, v} ι} {α β : Type uα} {ω : Type w}

/-- A cost model charges `queryCost t : ω` for each query on input `t`. The charge depends only
on the input, every query is charged, including a repeated one, and the charges of a run add up.
The cost type `ω` can be `ℕ`, `ℝ≥0∞`, `ι → ℕ` (one coordinate per oracle), or any
`AddCommMonoid`. -/
structure CostModel (spec : OracleSpec.{uι, v} ι) (ω : Type w) [AddCommMonoid ω] where
  /-- The cost charged for one query on input `t`; costs of successive queries add up. -/
  queryCost : spec.Domain → ω

namespace CostModel

/-- The zero cost model: every query is free. -/
def zero [AddCommMonoid ω] : CostModel spec ω where
  queryCost _ := 0

/-- The unit cost model: every oracle query costs `1`. The total cost of a run is its number of
queries. -/
def unit : CostModel spec ℕ where
  queryCost _ := 1

end CostModel

/-- The worst-case bound: along every completed path of `oa`, that is for every sequence of
answers that leads to a result, the sum of the charges `cm.queryCost t` of the queries on the path
is at most `bound`. No distribution on the answers is involved. With signed charges this bounds
completed paths only, not their prefixes. -/
def WorstCaseCostBound [AddCommMonoid ω] [Preorder ω]
    (oa : OracleComp spec α) (cm : CostModel spec ω) (bound : ω) : Prop :=
  ∀ p : PFunctor.FreeM.Path oa, PFunctor.FreeM.Path.charge cm.queryCost oa p ≤ bound

/-- A worst-case cost bound bounds the charge of every completed path. It says nothing about
prefixes: with negative charges, a prefix may exceed a budget that every completed path meets. -/
theorem worstCaseCostBound_iff_forall_charge_le [AddCommMonoid ω] [Preorder ω]
    (oa : OracleComp spec α) (cm : CostModel spec ω) (bound : ω) :
    WorstCaseCostBound oa cm bound ↔
      ∀ p : PFunctor.FreeM.Path oa, PFunctor.FreeM.Path.charge cm.queryCost oa p ≤ bound :=
  Iff.rfl

/-- A worst-case cost bound holds for every larger budget. -/
theorem WorstCaseCostBound.mono [AddCommMonoid ω] [Preorder ω]
    {oa : OracleComp spec α} {cm : CostModel spec ω} {bound bound' : ω}
    (h : WorstCaseCostBound oa cm bound) (hle : bound ≤ bound') :
    WorstCaseCostBound oa cm bound' :=
  fun p => (h p).trans hle

/-- A budget bounds a sequenced program when it bounds the charge of each completed path through
the first program followed by a completed path through the continuation at its output. -/
theorem worstCaseCostBound_bind_iff [AddCommMonoid ω] [Preorder ω]
    (first : OracleComp spec α) (next : α → OracleComp spec β) (cm : CostModel spec ω)
    (bound : ω) :
    WorstCaseCostBound (first >>= next) cm bound ↔
      ∀ (p : PFunctor.FreeM.Path first)
        (q : PFunctor.FreeM.Path (next (PFunctor.FreeM.output first p))),
        PFunctor.FreeM.Path.charge cm.queryCost first p +
          PFunctor.FreeM.Path.charge cm.queryCost _ q ≤ bound := by
  constructor
  · intro h p q
    exact (PFunctor.FreeM.Path.charge_joinBind first next p q).symm.trans_le
      (h (PFunctor.FreeM.Path.joinBind first next p q))
  · intro h q
    exact (PFunctor.FreeM.Path.charge_splitBind first next q).trans_le (h _ _)

/-- A pure computation has zero charge. -/
@[simp] theorem worstCaseCostBound_pure [AddCommMonoid ω] [Preorder ω]
    (a : α) (cm : CostModel spec ω) (B : ω) :
    WorstCaseCostBound (pure a : OracleComp spec α) cm B ↔ 0 ≤ B :=
  ⟨fun h => h ⟨⟩, fun h _ => h⟩

/-- Mapping a function over the output does not change which worst-case bounds hold. -/
theorem worstCaseCostBound_map_iff [AddCommMonoid ω] [Preorder ω]
    (program : OracleComp spec α) (f : α → β) (cm : CostModel spec ω) (budget : ω) :
    WorstCaseCostBound (f <$> program) cm budget ↔ WorstCaseCostBound program cm budget := by
  rw [map_eq_bind_pure_comp, worstCaseCostBound_bind_iff]
  constructor
  · intro h p
    simpa using h p ⟨⟩
  · intro h p _
    simpa using h p

/-- Every completed response of a single query has its designated charge. -/
theorem worstCaseCostBound_query [AddCommMonoid ω] [Preorder ω] (query : spec.Domain)
    (cm : CostModel spec ω) :
    WorstCaseCostBound (spec.query query : OracleComp spec (spec.Range query)) cm
      (cm.queryCost query) := by
  rintro ⟨_, _⟩
  exact (add_zero _).le

/-- Pathwise budgets add under sequencing. -/
theorem WorstCaseCostBound.bind [AddCommMonoid ω] [Preorder ω] [IsOrderedAddMonoid ω]
    {oa : OracleComp spec α} {k : α → OracleComp spec β} {cm : CostModel spec ω} {A B : ω}
    (ha : WorstCaseCostBound oa cm A) (hb : ∀ a, WorstCaseCostBound (k a) cm B) :
    WorstCaseCostBound (oa >>= k) cm (A + B) :=
  (worstCaseCostBound_bind_iff oa k cm _).2 fun p q => add_le_add (ha p) (hb _ q)

end Paths

/-! ## Cost oracle, instrumented run and cost distribution

The writer layer `AddWriterT ω (OracleComp spec)` puts the responses, the results and the cost
carrier in one universe `u`. The query index stays independent.
-/

section Run

variable {ι : Type uι} {spec : OracleSpec.{uι, u} ι} {α β : Type u} {ω : Type u}

/-- `addCostOracle costFn` runs a computation against its own oracles and records the sum of its
query charges in an `AddWriterT ω` layer. It is `(QueryImpl.id' spec).withAddCost costFn`: each
query `t` adds `costFn t` to the cost and is then made unchanged. The charge depends only on the
query input, not on the work done between queries. -/
def addCostOracle [AddCommMonoid ω] (costFn : spec.Domain → ω) :
    QueryImpl spec (AddWriterT ω (OracleComp spec)) :=
  (QueryImpl.id' spec).withAddCost costFn

/-- The additive cost oracle is PolyFun's charge writer on the identity handler: each query
writes its charge and is then issued unchanged. -/
theorem addCostOracle_eq_withChargeW [AddCommMonoid ω] (costFn : spec.Domain → ω) :
    addCostOracle costFn =
      .ofHandler ((PFunctor.Handler.id spec.toPFunctor).withChargeW costFn) :=
  QueryImpl.withAddCost_eq_withChargeW _ costFn

@[simp]
lemma fst_map_run_simulateQ_addCostOracle [AddCommMonoid ω] (costFn : spec.Domain → ω)
    (oa : OracleComp spec α) :
    Prod.fst <$> (simulateQ (addCostOracle costFn) oa).run = oa :=
  (QueryImpl.fst_map_run_simulateQ_withAddCost _ costFn oa).trans (simulateQ_id' oa)

/-- Run `oa` against its own oracles and record its total charge under `cm`. It is
`simulateQ (addCostOracle cm.queryCost) oa`: each query `t` adds `cm.queryCost t` to an
`AddWriterT ω` cost before it is made. `costDist`, `expectedCost` and `ExpectedCostBound` are
defined from this run. -/
abbrev instrumentedRun [AddCommMonoid ω] (oa : OracleComp spec α) (cm : CostModel spec ω) :
    AddWriterT ω (OracleComp spec) α :=
  simulateQ ((QueryImpl.id' spec).withAddCost cm.queryCost) oa

/-- The output of `oa` together with its total charge under `cm`, as the computation
`(instrumentedRun oa cm).run`. Each completed path of `oa` contributes its output and the sum of
its charges (`support_costDist_eq_range_path`). Its distribution under an `AnswerMeasure spec`
instance is the joint distribution of the output and the total charge.

Since `Multiplicative ω` and `ω` are definitionally equal, the second component
of the product can be used directly as `ω`. -/
def costDist [AddCommMonoid ω] (oa : OracleComp spec α) (cm : CostModel spec ω) :
    OracleComp spec (α × Multiplicative ω) :=
  (instrumentedRun oa cm).run

/-- A pure computation records zero query cost. -/
@[simp] theorem costDist_pure [AddCommMonoid ω] (value : α) (cm : CostModel spec ω) :
    costDist (pure value) cm = pure (value, 1) := by
  simp only [costDist, instrumentedRun, simulateQ_pure, WriterT.run_pure]

/-- The charge of `first >>= next` is the charge of `first` plus the charge of `next` at the
output of `first`. -/
theorem costDist_bind [AddCommMonoid ω] (first : OracleComp spec α)
    (next : α → OracleComp spec β) (cm : CostModel spec ω) :
    costDist (first >>= next) cm = (do
      let left ← costDist first cm
      let right ← costDist (next left.1) cm
      return (right.1, left.2 * right.2)) := by
  simp only [costDist, instrumentedRun, simulateQ_bind, WriterT.run_bind]
  apply bind_congr
  intro left
  rw [map_eq_bind_pure_comp]
  rfl

/-- A single query records its designated charge and retains the response. -/
theorem costDist_query [AddCommMonoid ω] (query : spec.Domain) (cm : CostModel spec ω) :
    costDist (spec.query query : OracleComp spec (spec.Range query)) cm = (do
      let response ← (spec.query query : OracleComp spec (spec.Range query))
      return (response, Multiplicative.ofAdd (cm.queryCost query))) := by
  simp [costDist, instrumentedRun, QueryImpl.withAddCost, WriterT.run_bind]

/-- Mapping a function over the output maps the output of `costDist` and keeps the charge. -/
theorem costDist_map [AddCommMonoid ω] (program : OracleComp spec α) (f : α → β)
    (cm : CostModel spec ω) :
    costDist (f <$> program) cm =
      (fun result => (f result.1, result.2)) <$> costDist program cm := by
  simp [costDist, instrumentedRun, WriterT.run_map]

/-- Cost instrumentation does not change the output distribution. -/
@[simp]
theorem fst_map_costDist [AddCommMonoid ω] (oa : OracleComp spec α) (cm : CostModel spec ω) :
    (Prod.fst : α × Multiplicative ω → α) <$> costDist oa cm = oa :=
  fst_map_run_simulateQ_addCostOracle cm.queryCost oa

/-- **Completed paths.** The reachable `(output, totalCost)` pairs of the instrumented run are
the outputs of the completed paths of `oa` with their charges under `cm`. -/
theorem support_costDist_eq_range_path [AddCommMonoid ω] (oa : OracleComp spec α)
    (cm : CostModel spec ω) :
    support (costDist oa cm) = Set.range fun p : PFunctor.FreeM.Path oa =>
      (PFunctor.FreeM.output oa p,
        Multiplicative.ofAdd (PFunctor.FreeM.Path.charge cm.queryCost oa p)) := by
  rw [costDist, instrumentedRun, QueryImpl.withAddCost_eq_withChargeW]
  exact PFunctor.Handler.support_run_liftM_id_withChargeW cm.queryCost oa

/-- `WorstCaseCostBound` is equivalently a support bound over `costDist`. -/
theorem worstCaseCostBound_iff_support_bound [AddCommMonoid ω] [Preorder ω]
    (oa : OracleComp spec α) (cm : CostModel spec ω) (bound : ω) :
    WorstCaseCostBound oa cm bound ↔
      ∀ z ∈ support (costDist oa cm), Multiplicative.toAdd z.2 ≤ bound := by
  rw [support_costDist_eq_range_path, Set.forall_mem_range]
  rfl

/-- `WorstCaseCostBound` is the pathwise writer bound of the instrumented run. -/
theorem worstCaseCostBound_iff_pathwiseCostAtMost [AddCommMonoid ω] [Preorder ω]
    (oa : OracleComp spec α) (cm : CostModel spec ω) (bound : ω) :
    WorstCaseCostBound oa cm bound ↔
      AddWriterT.PathwiseCostAtMost (instrumentedRun oa cm) bound :=
  worstCaseCostBound_iff_support_bound oa cm bound

/-- For `query t >>= k`, `costDist` makes the query, then adds `cm.queryCost t` to the charge
of the continuation `k u` at the answer `u`. -/
theorem costDist_query_bind [AddCommMonoid ω]
    (t : spec.Domain) (k : spec.Range t → OracleComp spec α) (cm : CostModel spec ω) :
    costDist ((spec.query t : OracleComp spec (spec.Range t)) >>= k) cm =
      (spec.query t : OracleComp spec (spec.Range t)) >>= fun u =>
        (fun z => (z.1, Multiplicative.ofAdd (cm.queryCost t + Multiplicative.toAdd z.2))) <$>
          costDist (k u) cm := by
  simp [costDist, instrumentedRun, simulateQ_query,
    QueryImpl.withAddCost, WriterT.run_bind, bind_assoc]

/-- A bound `B` holds for `query t >>= k` exactly when, for every answer `u`, the charge
`cm.queryCost t` plus every possible charge of `k u` is at most `B`. -/
theorem worstCaseCostBound_query_bind_iff [AddCommMonoid ω] [Preorder ω]
    (t : spec.Domain) (k : spec.Range t → OracleComp spec α) (cm : CostModel spec ω) (B : ω) :
    WorstCaseCostBound ((spec.query t : OracleComp spec (spec.Range t)) >>= k) cm B ↔
      ∀ u z, z ∈ support (costDist (k u) cm) →
        cm.queryCost t + Multiplicative.toAdd z.2 ≤ B := by
  rw [worstCaseCostBound_iff_support_bound, costDist_query_bind]
  simp only [support_bind, support_liftM_query, Set.mem_iUnion, Set.mem_univ,
    support_map, Set.mem_image]
  constructor
  · intro h u z hz
    exact h _ ⟨u, trivial, z, hz, rfl⟩
  · intro h z hz
    obtain ⟨u, _, w, hw, rfl⟩ := hz
    exact h u w hw

/-! ## Expected Cost -/

section ExpectedCost

variable [AddCommMonoid ω] [MeasurableSpace ω]
variable [AnswerMeasure spec]

/-- The expected value of `val` at the total charge of `oa` under `cm`. The answers to the
queries of `oa` are drawn from the answer distribution of the instance `AnswerMeasure spec`, and
the expectation is the Lebesgue integral `∫⁻ (x, c), val c ∂𝒟[costDist oa cm]`
(`expectedCost_eq_lintegral_costDist`).

The valuation `val` maps the abstract cost type to `ℝ≥0∞` for expectation computation.
For `ω = ℕ`, use `(↑·)`. For `ω = ℝ≥0∞`, use `id`. For multi-dimensional cost,
choose which dimension to analyze. -/
noncomputable def expectedCost (oa : OracleComp spec α) (cm : CostModel spec ω)
    (val : ω → ℝ≥0∞) : ℝ≥0∞ :=
  AddWriterT.expectedCost (instrumentedRun oa cm) val

/-- `expectedCost oa cm val` is the Lebesgue integral of `val` at the charge component of
`costDist oa cm`. -/
theorem expectedCost_eq_lintegral_costDist [MeasurableSpace α]
    (oa : OracleComp spec α) (cm : CostModel spec ω)
    (val : ω → ℝ≥0∞) (hval : Measurable val) :
    expectedCost oa cm val =
      ∫⁻ z, val (Multiplicative.toAdd z.2) ∂𝒟[costDist oa cm] :=
  AddWriterT.expectedCost_eq_lintegral_run _ val hval

@[simp]
theorem expectedCost_pure (x : α) (cm : CostModel spec ω)
    (val : ω → ℝ≥0∞) (hvalMeas : Measurable val) (hval : val 0 = 0) :
    expectedCost (spec := spec) (pure x) cm val = 0 := by
  simpa only [expectedCost, instrumentedRun, simulateQ_pure] using
    (AddWriterT.expectedCost_pure x val hvalMeas).trans hval

/-- If `val z.2 ≤ c` for all `z` in the support of `costDist`, then `expectedCost ≤ c`.
This is the key bridge from worst-case (support) bounds to expected bounds. -/
theorem expectedCost_le_of_support_bound (oa : OracleComp spec α) (cm : CostModel spec ω)
    (val : ω → ℝ≥0∞) (c : ℝ≥0∞) (hval : Measurable val)
    (h : ∀ z ∈ support (costDist oa cm), val (Multiplicative.toAdd z.2) ≤ c) :
    expectedCost oa cm val ≤ c := by
  apply AddWriterT.expectedCost_le_of_ae_le
  apply evalDist.ae_of_forall_mem_support _ _ (measurableSet_le hval measurable_const)
  intro w hw
  rw [AddWriterT.costs_def, support_map] at hw
  obtain ⟨z, hz, rfl⟩ := hw
  exact h z hz

end ExpectedCost

/-! ## Cost Bounds -/

section CostBounds

variable [AddCommMonoid ω] [MeasurableSpace ω]
variable [AnswerMeasure spec]

/-- The expected bound: `expectedCost oa cm val ≤ bound`, with the answers drawn from the
instance `AnswerMeasure spec`. -/
def ExpectedCostBound (oa : OracleComp spec α) (cm : CostModel spec ω)
    (val : ω → ℝ≥0∞) (bound : ℝ≥0∞) : Prop :=
  expectedCost oa cm val ≤ bound

/-- A worst-case bound `bound` implies the expected bound `val bound`, for any answer
distribution, provided the valuation `val` is measurable and monotone with respect to `≤` on
`ω`. -/
theorem WorstCaseCostBound.toExpectedCostBound [Preorder ω]
    {oa : OracleComp spec α} {cm : CostModel spec ω} {bound : ω}
    (hstrict : WorstCaseCostBound oa cm bound)
    {val : ω → ℝ≥0∞} (hval_mono : Monotone val) (hval : Measurable val) :
    ExpectedCostBound oa cm val (val bound) :=
  AddWriterT.expectedCost_le_of_pathwiseCostAtMost
    ((worstCaseCostBound_iff_pathwiseCostAtMost oa cm bound).1 hstrict) hval_mono hval

end CostBounds

end Run

/-! ## Costs in `Type`

Natural-valued expected costs, probability events and the bridge to per-index query bounds are
stated with responses, results and costs in `Type`.
-/

section TypeZero

variable {ι : Type uι} {spec : OracleSpec.{uι, 0} ι} {α β : Type} {ω : Type}

/-- The expected total charge of a cost model with costs in `ℕ`: `expectedCost` with the cast
`ℕ → ℝ≥0∞` as valuation. -/
noncomputable abbrev expectedCostNat [AnswerMeasure spec] (oa : OracleComp spec α)
    (cm : CostModel spec ℕ) : ℝ≥0∞ :=
  expectedCost oa cm (fun n => ↑n)

section Markov

variable [AddCommMonoid ω] [MeasurableSpace ω]
variable [AnswerMeasure spec]

/-- **Markov's inequality for cost distributions** (multiplication form).
The probability that the valued cost exceeds `t`, times `t`, is at most `expectedCost`. -/
theorem prEvent_costDist_gt_mul_le_expectedCost
    (oa : OracleComp spec α) (cm : CostModel spec ω)
    (val : ω → ℝ≥0∞) (hval : Measurable val) (t : ℝ≥0∞) :
    Pr{let z ← costDist oa cm}[t < val (Multiplicative.toAdd z.2)] * t ≤
      expectedCost oa cm val := by
  simpa only [AddWriterT.prEvent_costs, expectedCost, costDist] using
    AddWriterT.prEvent_cost_gt_mul_le_expectedCost (instrumentedRun oa cm) hval t

/-- **Markov's inequality for cost distributions** (division form). -/
theorem prEvent_costDist_gt_le_expectedCost_div
    (oa : OracleComp spec α) (cm : CostModel spec ω) (val : ω → ℝ≥0∞) (hval : Measurable val)
    (t : ℝ≥0∞) (ht : 0 < t) (ht' : t ≠ ⊤) :
    Pr{let z ← costDist oa cm}[t < val (Multiplicative.toAdd z.2)] ≤
      expectedCost oa cm val / t :=
  (ENNReal.le_div_iff_mul_le (.inl ht.ne') (.inl ht')).mpr
    (prEvent_costDist_gt_mul_le_expectedCost oa cm val hval t)

end Markov

end TypeZero

section UnitCostBridge

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} {ω : Type}

@[simp]
private lemma addCostOracle_unit_run_apply (t : spec.Domain) :
    (addCostOracle CostModel.unit.queryCost t).run =
      (fun u => (u, Multiplicative.ofAdd 1)) <$>
        (spec.query t : OracleComp spec (spec.Range t)) := by
  simp [CostModel.unit, addCostOracle, QueryImpl.withAddCost]

private lemma mem_support_costDist_unit_query_bind_of_mem_support
    (t : spec.Domain) (mx : spec.Range t → OracleComp spec α) (u : spec.Range t)
    {z : α × Multiplicative ℕ} (hz : z ∈ support (costDist (mx u) CostModel.unit)) :
    (z.1, Multiplicative.ofAdd (Multiplicative.toAdd z.2 + 1)) ∈ support
      (costDist ((spec.query t : OracleComp spec (spec.Range t)) >>= mx) CostModel.unit) := by
  rw [costDist, instrumentedRun, simulateQ_bind, simulateQ_query, WriterT.run_bind]
  refine (mem_support_bind_iff _ _ _).2
    ⟨(u, (Multiplicative.ofAdd 1 : Multiplicative ℕ)), ?_, ?_⟩
  · simp [CostModel.unit]
  · rw [support_map]
    exact ⟨z, hz, by simp [Nat.add_comm]⟩

/-- A worst-case bound `bound` under the unit cost model gives `IsTotalQueryBound oa bound`: no
path of `oa` makes more than `bound` queries. Every answer type must be nonempty. -/
theorem WorstCaseCostBound.toIsTotalQueryBound_unit
    [∀ t, Nonempty (spec.Range t)]
    {oa : OracleComp spec α} {bound : ℕ}
    (h : WorstCaseCostBound oa CostModel.unit bound) : IsTotalQueryBound oa bound := by
  induction oa using OracleComp.inductionOn generalizing bound with
  | pure _ => trivial
  | query_bind t next ih =>
    rw [isTotalQueryBound_query_bind_iff]
    have tailBound (u : spec.Range t) (z : α × Multiplicative ℕ)
        (hz : z ∈ support (costDist (next u) CostModel.unit)) :
        Multiplicative.toAdd z.2 + 1 ≤ bound :=
      (worstCaseCostBound_iff_support_bound _ _ _).1 h _
        (mem_support_costDist_unit_query_bind_of_mem_support t next u hz)
    constructor
    · obtain ⟨u⟩ : Nonempty (spec.Range t) := inferInstance
      obtain ⟨z, hz⟩ := OracleComp.support_nonempty (costDist (next u) CostModel.unit)
      have := tailBound u z hz
      omega
    · intro u
      apply ih u
      refine (worstCaseCostBound_iff_support_bound _ _ _).2 fun z hz => ?_
      have := tailBound u z hz
      omega

/-- A worst-case bound under the unit cost model yields a uniform per-index query bound:
if every completed path makes at most `bound` queries, then each oracle index is queried at most
`bound` times on every path. Every answer type must be nonempty. -/
theorem WorstCaseCostBound.toIsPerIndexQueryBound_unit
    [DecidableEq ι] [∀ t, Nonempty (spec.Range t)]
    {oa : OracleComp spec α} {bound : ℕ}
    (h : WorstCaseCostBound oa CostModel.unit bound) :
    IsPerIndexQueryBound oa (fun _ => bound) := by
  have total := h.toIsTotalQueryBound_unit
  clear h
  induction oa using OracleComp.inductionOn generalizing bound with
  | pure _ => trivial
  | query_bind t next ih =>
    rw [isTotalQueryBound_query_bind_iff] at total
    refine ⟨total.1, fun u => (ih u (total.2 u)).mono fun i => ?_⟩
    simp only [Function.update_apply]
    split <;> omega

private lemma sum_update_pred_eq
    [DecidableEq ι] [Fintype ι]
    (qb : ι → ℕ) (t : ι) (ht : 0 < qb t) :
    (∑ j, Function.update qb t (qb t - 1) j) + 1 = ∑ j, qb j := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ t), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase _ qb (Finset.mem_univ t)]
  omega

/-- If `oa` makes at most `qb i` queries to each oracle `i`, then its total query count
(under the unit cost model) is at most `∑ i, qb i` on every execution path. -/
theorem IsPerIndexQueryBound.toWorstCaseCostBound_unit_sum
    [DecidableEq ι] [Fintype ι]
    {oa : OracleComp spec α} {qb : ι → ℕ}
    (h : IsPerIndexQueryBound oa qb) :
    WorstCaseCostBound oa CostModel.unit (∑ i, qb i) := by
  have haux :
      ∀ {oa : OracleComp spec α} {qb : ι → ℕ},
        IsPerIndexQueryBound oa qb →
          AddWriterT.QueryBoundedAboveBy (instrumentedRun oa CostModel.unit) (∑ i, qb i) := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure x =>
        intro qb _
        grw [← Nat.zero_le (∑ i, qb i)]
        simpa [instrumentedRun] using AddWriterT.queryBoundedAboveBy_pure x
    | query_bind t mx ih =>
        intro qb hqb
        rw [isPerIndexQueryBound_query_bind_iff] at hqb
        refine AddWriterT.queryBoundedAboveBy_mono
          (oa := instrumentedRun (liftM (query t) >>= mx) CostModel.unit)
          (n₁ := 1 + ∑ i, Function.update qb t (qb t - 1) i) (n₂ := ∑ i, qb i) ?_ ?_
        · have hbind := AddWriterT.queryBoundedAboveBy_bind (n₁ := 1)
            (oa := instrumentedRun (spec.query t : OracleComp spec (spec.Range t)) CostModel.unit)
            (f := fun u => instrumentedRun (mx u) CostModel.unit)
            (n₂ := ∑ i, Function.update qb t (qb t - 1) i)
            (by simpa [instrumentedRun, CostModel.unit,
                  HasQuery.Program.withUnitCost, HasQuery.Program.withAddCost] using
              (HasQuery.queryBoundedAboveBy_withUnitCost_query
                (QueryImpl.id' spec) t))
            (fun u => ih u (hqb.2 u))
          simpa [instrumentedRun, simulateQ_bind] using hbind
        · have := sum_update_pred_eq qb t hqb.1
          omega
  exact (worstCaseCostBound_iff_pathwiseCostAtMost oa CostModel.unit _).2 (haux h)

/-- If `oa` makes at most `qb i` queries to each oracle `i`, its expected number of queries,
under any answer distribution `AnswerMeasure spec`, is at most `∑ i, qb i`. It follows from the
worst-case bound `IsPerIndexQueryBound.toWorstCaseCostBound_unit_sum`. -/
theorem IsPerIndexQueryBound.toExpectedCostBound_unit_sum
    [DecidableEq ι] [Fintype ι]
    [AnswerMeasure spec]
    {oa : OracleComp spec α} {qb : ι → ℕ}
    (h : IsPerIndexQueryBound oa qb) :
    ExpectedCostBound oa CostModel.unit (fun n => (n : ENNReal)) (∑ i, qb i) := by
  simpa using (toWorstCaseCostBound_unit_sum h).toExpectedCostBound
    Nat.mono_cast Measurable.of_discrete

end UnitCostBridge

namespace OracleComp

/-- Run a `ProbComp` with unit-cost instrumentation: each call to the uniform-selection oracle
is counted as cost 1. -/
abbrev probCompUnitQueryRun {β : Type} (oa : ProbComp β) :
    AddWriterT ℕ ProbComp β :=
  simulateQ ((QueryImpl.ofLift unifSpec ProbComp).withUnitCost) oa

end OracleComp
