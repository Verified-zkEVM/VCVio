/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import PolyFun.PFunctor.Bound
public import VCVio.OracleComp.Support
public import VCVio.OracleComp.QueryTracking.CountingOracle.Core
public import VCVio.OracleComp.SimSemantics.Append.Core
public import VCVio.OracleComp.SimSemantics.StateT.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import VCVio.OracleComp.SimSemantics.StateT.StateSeparating
import VCVio.OracleComp.MapLens

/-!
# Query-bound transfer through oracle simulation

This file proves that the query bounds of `QueryBound/Basic.lean` pass through `simulateQ`. A
typical statement takes a bound on the source computation `oa` and a bound on each handler step
`impl t`, and concludes a bound on the simulation `simulateQ impl oa`, or on
`(simulateQ impl oa).run s` for a `StateT` handler. The bounds combine by multiplication: if `oa`
makes at most `n` counted queries and each step at a counted query makes at most `cost` counted
target queries, the simulation makes at most `n * cost`. Steps at uncounted source queries must
make no counted target query. As in `QueryBound/Basic.lean`, every query on every path counts,
repeated queries included.

The file also relates the bounds to `OracleSpec.countingOracle`. When the index type is finite
and every answer type is nonempty, a computation satisfies a total or predicate-targeted bound
exactly when every count that the counting oracle can record for it stays within the bound. A
handler transformer that only adds a log, a count or a cost, such as `QueryImpl.withCost`, does
not change the queries: its run satisfies a bound exactly when the run of the base handler does.
A program whose queries all satisfy `P` only needs the handler to behave well at queries
satisfying `P`. The file ends with bounds that depend on the size of the input.

## Main definitions

* `OracleComp.QueryUpperBound`: inputs of size at most `n` make at most `bound n i` queries at
  each index `i`.
* `OracleComp.TotalQueryUpperBound`: inputs of size at most `n` make at most `k * bound n`
  queries in total, for some constant `k`.
* `OracleComp.PolyQueryUpperBound`: a `QueryUpperBound` by a polynomial in the input size at each
  index.
* `OracleComp.PolyQueries`: polynomial per-index bounds, as data, for a family of computations
  indexed by a security parameter.

## Main statements

* `OracleComp.IsQueryBoundP.simulateQ_of_step_le`,
  `OracleComp.IsQueryBoundP.simulateQ_run_of_step_le`: `n` source queries satisfying `p`, each
  simulated by at most `cost` target queries satisfying `q`, give at most `n * cost` target
  queries satisfying `q`.
* `OracleComp.isTotalQueryBound_simulateQ_preInsert`,
  `OracleComp.isTotalQueryBound_simulateQ_postInsert`: inserting a computation before or after
  each handler call adds its bound to the step bound.
* `OracleComp.IsQueryBoundP.simulateQ_run_add_of_step`,
  `OracleComp.IsTotalQueryBound.simulateQ_run_add_of_step`,
  `OracleComp.IsPerIndexQueryBound.simulateQ_run_add_of_uniform_step`: transfers through a sum of
  handlers `impl₁ + impl₂`, with a step hypothesis for each handler.
* `OracleComp.isTotalQueryBound_iff_counting_total_le`,
  `OracleComp.isQueryBoundP_iff_counting_filter_le`: the bounds in terms of the counts of
  `OracleSpec.countingOracle`.
* `OracleComp.IsQueryBoundP.cost_le_of_mem_support_run_simulateQ`: a cost of the handler state
  that grows by at most one at each query satisfying `p`, and not at other queries, grows by at
  most `n` over a run of a computation with at most `n` such queries.
* `OracleComp.IsTotalQueryBound.of_perIndex`: a per-index bound `qb` gives the total bound
  `∑ i, qb i`.
* `OracleComp.IsQueryBound.map_run_simulateQ_eq_of_query_map_eq`: within a query budget, a state
  map that commutes with each allowed handler step commutes with the whole run.
* `OracleComp.AllQueriesSatisfy.map_run_simulateQ_eq_of_query_map_eq`,
  `OracleComp.AllQueriesSatisfy.holds_of_mem_support_run_simulateQ`: if every query of `oa`
  satisfies `P`, and each handler step at a query satisfying `P` commutes with a state map or
  preserves an invariant, then the whole run does too.
* `OracleComp.isTotalQueryBound_run_simulateQ_withTraceBefore_iff` and its variants for the other
  trace, cost and counting transformers: such a handler run satisfies a bound exactly when the
  run of the base handler does.
-/

public section

open OracleSpec

universe u v

open scoped OracleSpec.PrimitiveQuery

namespace OracleComp

variable {ι : Type u} {spec : OracleSpec.{u, u} ι} {α β : Type u}

/-! ### Forward query-bound transfer for `preInsert` / `postInsert`

Unlike the trace-flavour transfers (which are biconditional because `tell` makes zero
oracle queries), an arbitrary insertion `nx` may itself query the underlying oracle. So
the transfer is forward-only: a per-step bound on the inserted computation translates to
a multiplicative bound on the simulation.

The shape is `n * (b_nx + b_so)` where:
* `n` bounds the source computation `oa`,
* `b_so` bounds each per-query handler `impl t`,
* `b_nx` bounds each inserted computation `nx t` (or `nx t u` for `postInsert`).

When `b_nx = 0` (the trace case), the formula collapses to `n * b_so`, recovering the
biconditional trace transfer in one direction. -/

/-- If `oa` makes at most `n` queries, each handler call `impl t` at most `b_so` and each inserted
computation `nx t` at most `b_nx`, then the simulation with `nx t` run before each call makes at
most `n * (b_nx + b_so)` queries. -/
theorem isTotalQueryBound_simulateQ_preInsert
    {ι' : Type u} {spec' : OracleSpec ι'} {β : Type u}
    {impl : QueryImpl spec (OracleComp spec')}
    {nx : spec.Domain → OracleComp spec' β}
    {oa : OracleComp spec α} {n b_so b_nx : ℕ}
    (hoa : IsTotalQueryBound oa n)
    (h_so : ∀ t, IsTotalQueryBound (impl t) b_so)
    (h_nx : ∀ t, IsTotalQueryBound (nx t) b_nx) :
    IsTotalQueryBound (simulateQ (impl.preInsert nx) oa) (n * (b_nx + b_so)) := by
  refine IsTotalQueryBound.simulateQ_of_step_le hoa fun t => ?_
  simp only [QueryImpl.preInsert_apply, monadLift_self]
  exact isTotalQueryBound_bind (h_nx t) (fun _ => h_so t)

/-- If `oa` makes at most `n` queries, each handler call `impl t` at most `b_so` and each inserted
computation `nx t u` at most `b_nx`, then the simulation with `nx t u` run after each call makes
at most `n * (b_so + b_nx)` queries. -/
theorem isTotalQueryBound_simulateQ_postInsert
    {ι' : Type u} {spec' : OracleSpec ι'} {β : Type u}
    {impl : QueryImpl spec (OracleComp spec')}
    {nx : (t : spec.Domain) → spec.Range t → OracleComp spec' β}
    {oa : OracleComp spec α} {n b_so b_nx : ℕ}
    (hoa : IsTotalQueryBound oa n)
    (h_so : ∀ t, IsTotalQueryBound (impl t) b_so)
    (h_nx : ∀ t u, IsTotalQueryBound (nx t u) b_nx) :
    IsTotalQueryBound (simulateQ (impl.postInsert nx) oa) (n * (b_so + b_nx)) := by
  refine IsTotalQueryBound.simulateQ_of_step_le hoa fun t => ?_
  simp only [QueryImpl.postInsert_apply, monadLift_self]
  refine isTotalQueryBound_bind (h_so t) (fun u => ?_)
  exact isTotalQueryBound_bind (h_nx t u)
    (fun _ => show IsTotalQueryBound (pure u : OracleComp spec' _) 0 from trivial)

/-- Suppose each handler call `impl t` makes at most `cost` queries satisfying `q` when `p t`
holds, and none when it fails. If `oa` makes at most `n` queries satisfying `p`, then
`simulateQ impl oa` makes at most `n * cost` queries satisfying `q`. -/
theorem IsQueryBoundP.simulateQ_of_step_le {ι' : Type u} {spec' : OracleSpec ι'}
    {p : ι → Prop} [DecidablePred p] {q : ι' → Prop} [DecidablePred q]
    {impl : QueryImpl spec (OracleComp spec')} {oa : OracleComp spec α} {n cost : ℕ}
    (h : IsQueryBoundP oa p n)
    (hstep_p : ∀ t, p t → IsQueryBoundP (impl t) q cost)
    (hstep_np : ∀ t, ¬ p t → IsQueryBoundP (impl t) q 0) :
    IsQueryBoundP (simulateQ impl oa) q (n * cost) := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure x => simp
  | query_bind t mx ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      rw [simulateQ_bind, simulateQ_spec_query]
      by_cases hp : p t
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero
          (Nat.pos_iff_ne_zero.1 (h.1.resolve_left (not_not.2 hp)))
        refine (isQueryBoundP_bind (hstep_p t hp)
          fun u _ => ih u (by simpa [hp] using h.2 u)).mono ?_
        rw [Nat.add_mul, one_mul, add_comm]
      · simpa using isQueryBoundP_bind (hstep_np t hp)
          fun u _ => ih u (by simpa [hp] using h.2 u)

/-- Predicated version of `IsTotalQueryBound.simulateQ_of_step_le`: a total bound on the source
plus a predicated step bound transfers to a predicated bound on the simulation. -/
theorem IsQueryBoundP.simulateQ_of_step_le_total
    {ι' : Type u} {spec' : OracleSpec ι'}
    {q : ι' → Prop} [DecidablePred q]
    {impl : QueryImpl spec (OracleComp spec')}
    {oa : OracleComp spec α} {n step : ℕ}
    (h : IsTotalQueryBound oa n)
    (hstep : ∀ t : spec.Domain, IsQueryBoundP (impl t) q step) :
    IsQueryBoundP (simulateQ impl oa) q (n * step) :=
  (h.isQueryBoundP (p := fun _ => True)).simulateQ_of_step_le (fun t _ => hstep t)
    fun _ ht => (ht trivial).elim

/-- `q`-counting version of `isTotalQueryBound_simulateQ_preInsert`: a total bound `n` on `oa`
and bounds `b_so` and `b_nx` on the queries satisfying `q` of each handler call and each inserted
computation give the bound `n * (b_nx + b_so)` on the queries satisfying `q` of the simulation. -/
theorem isQueryBoundP_simulateQ_preInsert
    {ι' : Type u} {spec' : OracleSpec ι'} {β : Type u}
    {q : ι' → Prop} [DecidablePred q]
    {impl : QueryImpl spec (OracleComp spec')}
    {nx : spec.Domain → OracleComp spec' β}
    {oa : OracleComp spec α} {n b_so b_nx : ℕ}
    (hoa : IsTotalQueryBound oa n)
    (h_so : ∀ t, IsQueryBoundP (impl t) q b_so)
    (h_nx : ∀ t, IsQueryBoundP (nx t) q b_nx) :
    IsQueryBoundP (simulateQ (impl.preInsert nx) oa) q (n * (b_nx + b_so)) := by
  refine IsQueryBoundP.simulateQ_of_step_le_total hoa fun t => ?_
  simp only [QueryImpl.preInsert_apply, monadLift_self]
  exact isQueryBoundP_bind (h_nx t) (fun _ _ => h_so t)

/-- `q`-counting version of `isTotalQueryBound_simulateQ_postInsert`, with the bound
`n * (b_so + b_nx)`. -/
theorem isQueryBoundP_simulateQ_postInsert
    {ι' : Type u} {spec' : OracleSpec ι'} {β : Type u}
    {q : ι' → Prop} [DecidablePred q]
    {impl : QueryImpl spec (OracleComp spec')}
    {nx : (t : spec.Domain) → spec.Range t → OracleComp spec' β}
    {oa : OracleComp spec α} {n b_so b_nx : ℕ}
    (hoa : IsTotalQueryBound oa n)
    (h_so : ∀ t, IsQueryBoundP (impl t) q b_so)
    (h_nx : ∀ t u, IsQueryBoundP (nx t u) q b_nx) :
    IsQueryBoundP (simulateQ (impl.postInsert nx) oa) q (n * (b_so + b_nx)) := by
  refine IsQueryBoundP.simulateQ_of_step_le_total hoa fun t => ?_
  simp only [QueryImpl.postInsert_apply, monadLift_self]
  refine isQueryBoundP_bind (h_so t) (fun u _ => ?_)
  exact isQueryBoundP_bind (h_nx t u)
    (fun _ _ => show IsQueryBoundP (pure u : OracleComp spec' _) q 0 from isQueryBoundP_pure _ _ _)

/-- Sanity check: instrumenting an oracle with a side-querying "monitor" computation
fired before each query gives a clean multiplicative bound. -/
example {ι : Type u} {spec : OracleSpec ι} {α β : Type u}
    {impl : QueryImpl spec (OracleComp spec)} {monitor : OracleComp spec β}
    {oa : OracleComp spec α} {n b_so b_mon : ℕ}
    (hoa : IsTotalQueryBound oa n)
    (h_so : ∀ t, IsTotalQueryBound (impl t) b_so)
    (h_mon : IsTotalQueryBound monitor b_mon) :
    IsTotalQueryBound (simulateQ (impl.preInsert (fun _ => monitor)) oa)
      (n * (b_mon + b_so)) :=
  isTotalQueryBound_simulateQ_preInsert hoa h_so (fun _ => h_mon)

/-- The total query count of a single-query `QueryCount` is one. Shared by the counting-oracle
support lemmas that peel off one `QueryCount.single t` per query step. -/
private lemma sum_single_eq_one [DecidableEq ι] [Fintype ι] (t : ι) :
    ∑ i, QueryCount.single t i = 1 := by
  simp [QueryCount.single]

namespace countingOracle

lemma add_single_mem_support_simulate_queryBind [DecidableEq ι]
     {t : spec.Domain}
    {oa : spec.Range t → OracleComp spec α} {u : spec.Range t}
    {z : α × QueryCount ι}
    (hz : z ∈ support (countingOracle.simulate (spec := spec) (oa := oa u) 0)) :
    (z.1, QueryCount.single t + z.2) ∈
      support (countingOracle.simulate (spec := spec)
        (oa := ((query t : OracleComp spec _) >>= oa)) 0) := by
  rw [countingOracle.mem_support_simulate_queryBind_iff]
  refine ⟨by simp [QueryCount.single], ⟨u, ?_⟩⟩
  convert hz using 2
  funext j
  by_cases hj : j = t <;> simp [hj, QueryCount.single]

section CostSupport

variable [DecidableEq ι] [Fintype ι]

lemma exists_mem_support_simulate_of_mem_support_run_simulateQ_le_cost
    {σ : Type u} {impl : QueryImpl spec (StateT σ (OracleComp spec))}
    (cost : σ → ℕ)
    (hstep : ∀ t : spec.Domain, ∀ st : σ,
      ∀ x : spec.Range t × σ, x ∈ support ((impl t).run st) →
        cost x.2 ≤ cost st + 1)
    {oa : OracleComp spec α} {st₀ : σ} {z : α × σ}
    (hz : z ∈ support (((simulateQ impl oa).run st₀) : OracleComp spec (α × σ))) :
    ∃ qc : QueryCount ι,
      (z.1, qc) ∈ support ((countingOracle.simulate (spec := spec) (α := α) (oa := oa)
        (0 : QueryCount ι)) : OracleComp spec (α × QueryCount ι)) ∧
      cost z.2 ≤ cost st₀ + ∑ i, qc i := by
  induction oa using OracleComp.inductionOn generalizing st₀ z with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst z
      refine ⟨0, ?_, ?_⟩
      · simp [countingOracle.simulate]
      · simp
  | query_bind t mx ih =>
      rw [simulateQ_query_bind, StateT.run_bind] at hz
      rw [support_bind] at hz
      simp only [Set.mem_iUnion] at hz
      obtain ⟨qu, hqu, hz'⟩ := hz
      rcases ih qu.1 (st₀ := qu.2) (z := z) hz' with ⟨qc, hqc, hcost⟩
      refine ⟨QueryCount.single t + qc, ?_, ?_⟩
      · exact countingOracle.add_single_mem_support_simulate_queryBind hqc
      · have hstep' : cost qu.2 ≤ cost st₀ + 1 := hstep t st₀ qu hqu
        calc
          cost z.2 ≤ cost qu.2 + ∑ i, qc i := hcost
          _ ≤ (cost st₀ + 1) + ∑ i, qc i := by omega
          _ = cost st₀ + ∑ i, (QueryCount.single t + qc) i := by
              simp [Finset.sum_add_distrib, sum_single_eq_one t, add_left_comm, add_comm]

end CostSupport

end countingOracle

section CountingResidual

variable [DecidableEq ι]

/-- The counting-oracle simulation of any `OracleComp` has non-empty support whenever every
oracle range is inhabited. -/
lemma countingOracle.support_simulate_nonempty [∀ t, Nonempty (spec.Range t)]
    (oa : OracleComp spec α) :
    (support (countingOracle.simulate oa 0)).Nonempty :=
  OracleComp.support_nonempty _

variable [Fintype ι]

/-- If `oa >>= ob` is totally query-bounded by `n`, then after any support point of the
counting run of `oa`, the continuation `ob` is bounded by the residual budget. -/
theorem IsTotalQueryBound.residual_of_mem_support_counting
    {oa : OracleComp spec α} {ob : α → OracleComp spec β} {n : ℕ}
    (h : IsTotalQueryBound (oa >>= ob) n)
    {z : α × QueryCount ι}
    (hz : z ∈ support (countingOracle.simulate oa 0)) :
    IsTotalQueryBound (ob z.1) (n - ∑ i, z.2 i) := by
  induction oa using OracleComp.inductionOn generalizing n z with
  | pure x =>
      rw [countingOracle.mem_support_simulate_pure_iff] at hz
      subst z
      simpa [monad_norm] using h
  | query_bind t mx ih =>
      rw [bind_assoc, isTotalQueryBound_query_bind_iff] at h
      rw [countingOracle.mem_support_simulate_queryBind_iff] at hz
      obtain ⟨hz0, u, hz'⟩ := hz
      have hu : IsTotalQueryBound (ob z.1)
          ((n - 1) - ∑ i, (Function.update z.2 t (z.2 t - 1)) i) := ih u (h.2 u) hz'
      rw [sum_update_pred (Nat.pos_of_ne_zero hz0)] at hu
      have hsum_pos : 0 < ∑ i, z.2 i := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hz0)
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t))
      simpa [show (n - 1) - ((∑ i, z.2 i) - 1) = n - ∑ i, z.2 i by omega] using hu

/-- Any support point of the counting simulation of a totally query-bounded
computation has total query count at most the structural bound. -/
theorem IsTotalQueryBound.counting_total_le
    {oa : OracleComp spec α} {n : ℕ}
    (h : IsTotalQueryBound oa n)
    {z : α × QueryCount ι}
    (hz : z ∈ support (countingOracle.simulate oa 0)) :
    (∑ i, z.2 i) ≤ n := by
  induction oa using OracleComp.inductionOn generalizing n z with
  | pure x =>
      rw [countingOracle.mem_support_simulate_pure_iff] at hz
      subst z
      simp
  | query_bind t mx ih =>
      rw [isTotalQueryBound_query_bind_iff] at h
      rw [countingOracle.mem_support_simulate_queryBind_iff] at hz
      obtain ⟨hz0, u, hz'⟩ := hz
      have hu : ∑ i, Function.update z.2 t (z.2 t - 1) i ≤ n - 1 := ih u (h.2 u) hz'
      have hsum : ∑ i, Function.update z.2 t (z.2 t - 1) i = (∑ i, z.2 i) - 1 :=
        sum_update_pred (Nat.pos_of_ne_zero hz0)
      rw [hsum] at hu
      have hsum_pos : 0 < ∑ i, z.2 i := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hz0)
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t))
      omega

/-- Converse of `IsTotalQueryBound.counting_total_le`: a counting-oracle bound on every
support path implies the structural total query bound. Together they characterize
`IsTotalQueryBound` purely in terms of the counting-oracle support. -/
theorem isTotalQueryBound_iff_counting_total_le [∀ t, Nonempty (spec.Range t)]
    {oa : OracleComp spec α} {n : ℕ} :
    IsTotalQueryBound oa n ↔
      ∀ z ∈ support (countingOracle.simulate oa 0), (∑ i, z.2 i) ≤ n := by
  refine ⟨fun h _ hz => IsTotalQueryBound.counting_total_le h hz, fun h => ?_⟩
  induction oa using OracleComp.inductionOn generalizing n with
  | pure _ => trivial
  | query_bind t mx ih =>
      rw [isTotalQueryBound_query_bind_iff]
      have hsplit : ∀ q : QueryCount ι, (∑ i, (QueryCount.single t + q) i) = 1 + ∑ i, q i :=
        fun q => by simp [Pi.add_apply, Finset.sum_add_distrib, sum_single_eq_one]
      obtain ⟨u₀⟩ : Nonempty (spec.Range t) := inferInstance
      obtain ⟨z₀, hz₀⟩ := countingOracle.support_simulate_nonempty (mx u₀)
      have hbig : (z₀.1, QueryCount.single t + z₀.2) ∈
          support (countingOracle.simulate ((query t : OracleComp spec _) >>= mx) 0) :=
        countingOracle.add_single_mem_support_simulate_queryBind hz₀
      have hbound : 1 + (∑ i, z₀.2 i) ≤ n := (hsplit z₀.2) ▸ h _ hbig
      have hpos : 0 < n := by omega
      refine ⟨hpos, fun u => ?_⟩
      apply ih u
      intro z hz
      have hbig' : (z.1, QueryCount.single t + z.2) ∈
          support (countingOracle.simulate ((query t : OracleComp spec _) >>= mx) 0) :=
        countingOracle.add_single_mem_support_simulate_queryBind hz
      have hb : 1 + (∑ i, z.2 i) ≤ n := (hsplit z.2) ▸ h _ hbig'
      omega

end CountingResidual

/-- If a stateful simulation has support cost at most one per query step, then any support
point of the simulated prefix leaves the continuation bounded by the residual budget measured
by that cost. The cost may under-approximate the true query count, so the resulting residual
budget is correspondingly weaker but still sound. -/
theorem IsTotalQueryBound.residual_of_mem_support_run_simulateQ_le_cost [Finite ι]
    {σ : Type u} {impl : QueryImpl spec (StateT σ (OracleComp spec))}
    (cost : σ → ℕ)
    (hstep : ∀ t : spec.Domain, ∀ st : σ,
      ∀ x : spec.Range t × σ, x ∈ support ((impl t).run st) →
        cost x.2 ≤ cost st + 1)
    {oa : OracleComp spec α} {ob : α → OracleComp spec β} {n : ℕ}
    (h : IsTotalQueryBound (oa >>= ob) n)
    {st₀ : σ} {z : α × σ}
    (hz : z ∈ support ((simulateQ impl oa).run st₀)) :
    IsTotalQueryBound (ob z.1) (n - (cost z.2 - cost st₀)) := by
  let : DecidableEq ι := Classical.decEq ι
  let : Fintype ι := Fintype.ofFinite ι
  rcases countingOracle.exists_mem_support_simulate_of_mem_support_run_simulateQ_le_cost
      (spec := spec) (ι := ι) (impl := impl) cost hstep hz with
    ⟨qc, hqc, hcost⟩
  have hres : IsTotalQueryBound (ob z.1) (n - ∑ i, qc i) :=
    IsTotalQueryBound.residual_of_mem_support_counting
      (spec := spec) (ι := ι) (oa := oa) (ob := ob) (n := n) (z := (z.1, qc)) h hqc
  exact hres.mono (by omega)

/-- Let `impl : QueryImpl spec (StateT σ (OracleComp spec'))`, `p : ι → Prop` and `f : σ → ℕ∞`
satisfy, for every query `t`, every state `s` and every outcome `(_, s')` of `(impl t).run s`,
`f s' ≤ f s + 1` if `p t` and `f s' ≤ f s` otherwise. If `oa` makes at most `n` queries
satisfying `p`, then `f s' ≤ f s + n` for every outcome `(_, s')` of `(simulateQ impl oa).run s`.
The index type `ι` need not be finite. -/
theorem IsQueryBoundP.resource_le_add_of_mem_support_run_simulateQ
    {ι' : Type u} {spec' : OracleSpec ι'} {σ : Type u}
    {impl : QueryImpl spec (StateT σ (OracleComp spec'))} {p : ι → Prop} [DecidablePred p]
    (f : σ → ℕ∞)
    (hstep : ∀ t s, ∀ w ∈ support ((impl t).run s), f w.2 ≤ f s + if p t then 1 else 0)
    {oa : OracleComp spec α} {n : ℕ} (h : IsQueryBoundP oa p n) {s : σ} {z : α × σ}
    (hz : z ∈ support ((simulateQ impl oa).run s)) :
    f z.2 ≤ f s + n := by
  induction oa using OracleComp.inductionOn generalizing n s with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact le_self_add
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    refine (ih w.1 (h.2 w.1) hz).trans ?_
    by_cases hpt : p t
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (h.1.resolve_left (not_not_intro hpt)).ne'
      have hw' := hstep t s w hw
      simp only [hpt, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hw' ⊢
      calc f w.2 + m ≤ f s + 1 + m := add_le_add hw' le_rfl
        _ = f s + (m + 1) := by rw [add_assoc, add_comm 1]
    · have hw' := hstep t s w hw
      simp only [hpt, ↓reduceIte, add_zero] at hw' ⊢
      exact add_le_add hw' le_rfl

/-- Let `impl : QueryImpl spec (StateT σ (OracleComp spec'))`, `p : ι → Prop` and `f : σ → ℕ`
satisfy, for every query `t`, every state `s` and every outcome `(_, s')` of `(impl t).run s`:

* `f s' ≤ f s + 1` if `p t`;
* `f s' ≤ f s` if `¬ p t`.

If `oa` makes at most `n` queries satisfying `p`, then `f s' ≤ f s + n` for every outcome
`(_, s')` of `(simulateQ impl oa).run s`. The index type `ι` need not be finite. -/
theorem IsQueryBoundP.cost_le_of_mem_support_run_simulateQ
    {ι' : Type u} {spec' : OracleSpec ι'} {σ : Type u}
    {p : ι → Prop} [DecidablePred p]
    {impl : QueryImpl spec (StateT σ (OracleComp spec'))} (f : σ → ℕ)
    (hstep_p : ∀ t, p t → ∀ s, ∀ z ∈ support ((impl t).run s), f z.2 ≤ f s + 1)
    (hstep_np : ∀ t, ¬ p t → ∀ s, ∀ z ∈ support ((impl t).run s), f z.2 ≤ f s)
    {oa : OracleComp spec α} {n : ℕ} (h : IsQueryBoundP oa p n) (s : σ) :
    ∀ z ∈ support ((simulateQ impl oa).run s), f z.2 ≤ f s + n := by
  intro z hz
  have := h.resource_le_add_of_mem_support_run_simulateQ (fun s ↦ (f s : ℕ∞))
    (fun t s w hw ↦ by
      by_cases hpt : p t
      · simp only [hpt, ↓reduceIte]
        exact_mod_cast hstep_p t hpt s w hw
      · simp only [hpt, ↓reduceIte, add_zero]
        exact_mod_cast hstep_np t hpt s w hw) hz
  exact_mod_cast this

/-- Per-index bound implies total bound (sum over indices). -/
theorem IsTotalQueryBound.of_perIndex [DecidableEq ι] [Fintype ι]
     {oa : OracleComp spec α}
    {qb : ι → ℕ}
    (h : IsPerIndexQueryBound oa qb) :
    IsTotalQueryBound oa (∑ i, qb i) := by
  induction oa using OracleComp.inductionOn generalizing qb with
  | pure _ => trivial
  | query_bind t mx ih =>
      rw [isPerIndexQueryBound_query_bind_iff] at h
      rw [isTotalQueryBound_query_bind_iff]
      refine ⟨Nat.lt_of_lt_of_le h.1
        (Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ t)), fun u => ?_⟩
      rw [← sum_update_pred h.1]
      exact ih u (h.2 u)

/-! ### Conversions and soundness for `IsQueryBoundP` -/

section IsQueryBoundPRelations

variable {p : ι → Prop} [DecidablePred p]

/-- The `p`-filtered total of a single-query `QueryCount` is one when `t` satisfies `p`. Shared
by the counting-oracle characterizations that peel off one `QueryCount.single t` per step. -/
private lemma sum_single_filter_eq_one [DecidableEq ι] [Fintype ι] {t : ι} (hpt : p t) :
    ∑ i ∈ Finset.univ.filter p, QueryCount.single t i = 1 := by
  simp [QueryCount.single, hpt]

/-- The `p`-filtered total of a single-query `QueryCount` is zero when `t` fails `p`. -/
private lemma sum_single_filter_eq_zero [DecidableEq ι] [Fintype ι] {t : ι} (hpt : ¬ p t) :
    ∑ i ∈ Finset.univ.filter p, QueryCount.single t i = 0 :=
  Finset.sum_eq_zero fun j hj =>
    have hjt : j ≠ t := fun he => hpt (he ▸ (Finset.mem_filter.mp hj).2)
    by simp [QueryCount.single, hjt]

/-- The always-false predicate places no constraint. -/
@[simp]
lemma isQueryBoundP_false (oa : OracleComp spec α) (n : ℕ) :
    IsQueryBoundP oa (fun _ => False) n := by
  induction oa using OracleComp.inductionOn with
  | pure _ => exact isQueryBoundP_pure _ _ _
  | query_bind t mx ih =>
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl id, fun u => by simpa using ih u⟩

/-- A per-index bound implies a predicate-targeted bound at the sum of the per-index budgets
over the indices satisfying `p`. -/
theorem IsPerIndexQueryBound.isQueryBoundP [DecidableEq ι] [Fintype ι]
    {oa : OracleComp spec α} {qb : ι → ℕ}
    (h : IsPerIndexQueryBound oa qb) :
    IsQueryBoundP oa p (∑ i ∈ Finset.univ.filter p, qb i) := by
  induction oa using OracleComp.inductionOn generalizing qb with
  | pure _ => exact isQueryBoundP_pure _ _ _
  | query_bind t mx ih =>
      rw [isPerIndexQueryBound_query_bind_iff] at h
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨?_, fun u => ?_⟩
      · by_cases hpt : p t
        · exact Or.inr (Nat.lt_of_lt_of_le h.1 (Finset.single_le_sum (f := qb)
            (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hpt⟩)))
        · exact Or.inl hpt
      · split
        · next hpt =>
            rw [← sum_filter_update_of_pred_pos hpt h.1]
            exact ih u (h.2 u)
        · next hpt =>
            rw [← sum_filter_update_of_not_pred hpt]
            exact ih u (h.2 u)

/-- Soundness: any path of the counting-oracle simulation of a `p`-bounded computation has
sum of per-index counts over `p`-indices at most `n`. -/
theorem IsQueryBoundP.counting_bounded [DecidableEq ι] [Fintype ι]
    {oa : OracleComp spec α} {n : ℕ}
    (h : IsQueryBoundP oa p n)
    {z : α × QueryCount ι}
    (hz : z ∈ support (countingOracle.simulate oa 0)) :
    (∑ i ∈ Finset.univ.filter p, z.2 i) ≤ n := by
  induction oa using OracleComp.inductionOn generalizing n z with
  | pure x =>
      rw [countingOracle.mem_support_simulate_pure_iff] at hz
      subst hz
      simp
  | query_bind t mx ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      rw [countingOracle.mem_support_simulate_queryBind_iff] at hz
      obtain ⟨hne, u, hu⟩ := hz
      have hrec :
          (∑ i ∈ Finset.univ.filter p, (Function.update z.2 t (z.2 t - 1)) i) ≤
            (if p t then n - 1 else n) :=
        ih u (h.2 u) hu
      have hz_pos : 0 < z.2 t := Nat.pos_of_ne_zero hne
      by_cases hpt : p t
      · simp only [ite_eq_left hpt] at hrec
        rw [sum_filter_update_of_pred_pos hpt hz_pos] at hrec
        have hp_pos : 0 < ∑ i ∈ Finset.univ.filter p, z.2 i :=
          Nat.lt_of_lt_of_le hz_pos
            (Finset.single_le_sum (f := z.2) (fun _ _ => Nat.zero_le _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hpt⟩))
        have hn_pos : 0 < n := h.1.resolve_left (fun hnp => hnp hpt)
        have hshift : (∑ i ∈ Finset.univ.filter p, z.2 i) - 1 + 1 ≤ (n - 1) + 1 :=
          Nat.add_le_add_right hrec 1
        rwa [Nat.sub_add_cancel hp_pos, Nat.sub_add_cancel hn_pos] at hshift
      · simp only [ite_eq_right hpt] at hrec
        rwa [sum_filter_update_of_not_pred hpt] at hrec

/-- Residual bound via the counting oracle: after any partial counting-simulation of `oa`, the
continuation `ob` is `p`-bounded by `n` minus the filtered count so far. -/
theorem IsQueryBoundP.residual_of_mem_support_counting [DecidableEq ι] [Fintype ι]
    {oa : OracleComp spec α} {ob : α → OracleComp spec β} {n : ℕ}
    (h : IsQueryBoundP (oa >>= ob) p n)
    {z : α × QueryCount ι}
    (hz : z ∈ support (countingOracle.simulate oa 0)) :
    IsQueryBoundP (ob z.1) p (n - ∑ i ∈ Finset.univ.filter p, z.2 i) := by
  induction oa using OracleComp.inductionOn generalizing n z with
  | pure x =>
      rw [countingOracle.mem_support_simulate_pure_iff] at hz
      subst z
      simpa [monad_norm] using h
  | query_bind t mx ih =>
      rw [bind_assoc, isQueryBoundP_query_bind_iff] at h
      rw [countingOracle.mem_support_simulate_queryBind_iff] at hz
      obtain ⟨hne, u, hu⟩ := hz
      have hz_pos : 0 < z.2 t := Nat.pos_of_ne_zero hne
      have hrec :
          IsQueryBoundP (ob z.1) p
              ((if p t then n - 1 else n) -
                ∑ i ∈ Finset.univ.filter p, (Function.update z.2 t (z.2 t - 1)) i) :=
        ih u (h.2 u) hu
      by_cases hpt : p t
      · simp only [ite_eq_left hpt] at hrec
        rw [sum_filter_update_of_pred_pos hpt hz_pos] at hrec
        have hp_pos : 0 < ∑ i ∈ Finset.univ.filter p, z.2 i :=
          Nat.lt_of_lt_of_le hz_pos
            (Finset.single_le_sum (f := z.2) (fun _ _ => Nat.zero_le _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hpt⟩))
        refine hrec.mono ?_
        rw [Nat.sub_sub, Nat.add_sub_of_le hp_pos]
      · simp only [ite_eq_right hpt] at hrec
        rwa [sum_filter_update_of_not_pred hpt] at hrec

/-- Predicate-targeted analogue of `isTotalQueryBound_iff_counting_total_le`: a
counting-oracle filtered-sum bound characterizes the structural `IsQueryBoundP` bound. -/
theorem isQueryBoundP_iff_counting_filter_le
    [DecidableEq ι] [Fintype ι] [∀ t, Nonempty (spec.Range t)]
    {oa : OracleComp spec α} {n : ℕ} :
    IsQueryBoundP oa p n ↔
      ∀ z ∈ support (countingOracle.simulate oa 0),
        (∑ i ∈ Finset.univ.filter p, z.2 i) ≤ n := by
  refine ⟨fun h _ hz => IsQueryBoundP.counting_bounded h hz, fun h => ?_⟩
  induction oa using OracleComp.inductionOn generalizing n with
  | pure _ => exact isQueryBoundP_pure _ _ _
  | query_bind t mx ih =>
      rw [isQueryBoundP_query_bind_iff]
      have hsplit : ∀ (q : QueryCount ι),
          (∑ i ∈ Finset.univ.filter p, (QueryCount.single t + q) i) =
          (∑ i ∈ Finset.univ.filter p, QueryCount.single t i) +
          (∑ i ∈ Finset.univ.filter p, q i) := by
        intro q
        simp [Pi.add_apply, Finset.sum_add_distrib]
      refine ⟨?_, fun u => ?_⟩
      · by_cases hpt : p t
        · refine Or.inr ?_
          obtain ⟨u₀⟩ : Nonempty (spec.Range t) := inferInstance
          obtain ⟨z₀, hz₀⟩ := countingOracle.support_simulate_nonempty (mx u₀)
          have hbig : (z₀.1, QueryCount.single t + z₀.2) ∈
              support (countingOracle.simulate ((query t : OracleComp spec _) >>= mx) 0) :=
            countingOracle.add_single_mem_support_simulate_queryBind hz₀
          have hbound := h _ hbig
          rw [hsplit, sum_single_filter_eq_one hpt] at hbound
          omega
        · exact Or.inl hpt
      · apply ih u
        intro z hz
        have hbig' : (z.1, QueryCount.single t + z.2) ∈
            support (countingOracle.simulate ((query t : OracleComp spec _) >>= mx) 0) :=
          countingOracle.add_single_mem_support_simulate_queryBind hz
        have hbound := h _ hbig'
        rw [hsplit] at hbound
        by_cases hpt : p t
        · simp only [ite_eq_left hpt]
          rw [sum_single_filter_eq_one hpt] at hbound
          omega
        · simp only [ite_eq_right hpt]
          rwa [sum_single_filter_eq_zero hpt, zero_add] at hbound

end IsQueryBoundPRelations

/-- `StateT` version of `IsQueryBoundP.simulateQ_of_step_le`. Suppose from every state each
handler step `(impl t).run s` makes at most `cost` queries satisfying `q` when `p t` holds, and
none when it fails. If `oa` makes at most `n` queries satisfying `p`, then
`(simulateQ impl oa).run s` makes at most `n * cost` queries satisfying `q`. -/
theorem IsQueryBoundP.simulateQ_run_of_step_le {ι' : Type u} {spec' : OracleSpec ι'}
    {σ : Type u} {p : ι → Prop} [DecidablePred p] {q : ι' → Prop} [DecidablePred q]
    {impl : QueryImpl spec (StateT σ (OracleComp spec'))}
    {oa : OracleComp spec α} {n cost : ℕ}
    (h : IsQueryBoundP oa p n)
    (hstep_p : ∀ t, p t → ∀ s, IsQueryBoundP ((impl t).run s) q cost)
    (hstep_np : ∀ t, ¬ p t → ∀ s, IsQueryBoundP ((impl t).run s) q 0)
    (s : σ) : IsQueryBoundP ((simulateQ impl oa).run s) q (n * cost) := by
  induction oa using OracleComp.inductionOn generalizing n s with
  | pure value => simp
  | query_bind t next ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    rw [simulateQ_query_bind, StateT.run_bind]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, monadLift_self, id_eq]
    by_cases hp : p t
    · have hn : 0 < n := h.1.resolve_left (not_not.mpr hp)
      have hrest : ∀ output : spec.Range t × σ,
          IsQueryBoundP ((simulateQ impl (next output.1)).run output.2) q ((n - 1) * cost) :=
        fun output => ih output.1 (n := n - 1)
          (by simpa [hp] using h.2 output.1) output.2
      have hbound := isQueryBoundP_bind (hstep_p t hp s) (fun output _ => hrest output)
      have hcost : cost + (n - 1) * cost = n * cost := by
        calc
          cost + (n - 1) * cost = ((n - 1) + 1) * cost := by
            simp [Nat.add_mul, Nat.add_comm]
          _ = n * cost := by rw [Nat.sub_add_cancel hn]
      simpa only [hcost] using hbound
    · have hrest : ∀ output : spec.Range t × σ,
          IsQueryBoundP ((simulateQ impl (next output.1)).run output.2) q (n * cost) :=
        fun output => ih output.1 (n := n) (by simpa [hp] using h.2 output.1) output.2
      simpa using isQueryBoundP_bind (hstep_np t hp s) (fun output _ => hrest output)

/-- Transfer a predicate-targeted query bound through `simulateQ` into a stateful target
semantics, provided each simulated source query step is itself `q`-bounded (by `1` on
`p`-indices, by `0` on `¬ p`-indices). -/
theorem IsQueryBoundP.simulateQ_run_of_step {ι' : Type u} {spec' : OracleSpec ι'}
     {σ : Type u}
    {p : ι → Prop} [DecidablePred p] {q : ι' → Prop} [DecidablePred q]
    {impl : QueryImpl spec (StateT σ (OracleComp spec'))}
    {oa : OracleComp spec α} {n : ℕ}
    (h : IsQueryBoundP oa p n)
    (hstep_p : ∀ t, p t → ∀ s, IsQueryBoundP ((impl t).run s) q 1)
    (hstep_np : ∀ t, ¬ p t → ∀ s, IsQueryBoundP ((impl t).run s) q 0)
    (s : σ) :
    IsQueryBoundP ((simulateQ impl oa).run s) q n := by
  simpa only [Nat.mul_one] using
    IsQueryBoundP.simulateQ_run_of_step_le h hstep_p hstep_np s

/-- Inlining the side preserves a query bound that counts every keyed query. -/
theorem isQueryBoundP_runState_inlineSide {ν ι D α σ : Type u}
    {I : OracleSpec.{u, u} ν} {ambient : OracleSpec.{u, u} ι} {keyed : OracleSpec.{u, u} D}
    (h : QueryImpl.Stateful I ambient σ)
    (program : OracleComp (I + (ambient + keyed)) α) (st : σ)
    {counts : ν ⊕ (ι ⊕ D) → Prop} [DecidablePred counts]
    (hcounts : ∀ key, counts (.inr (.inr key))) {Q : ℕ}
    (hQ : IsQueryBoundP program counts Q) :
    IsQueryBoundP ((QueryImpl.Stateful.inlineSide h).runState st program)
      (fun t => t.isRight = true) Q := by
  refine hQ.simulateQ_run_StateT_of_step (impl := QueryImpl.Stateful.inlineSide h) ?_ st
  rintro (n | w | key) state
  · change IsQueryBoundP
      ((fun u : I n => (u, state)) <$> liftM ((I + keyed).query (.inl n)))
      _ _
    simp
  · change IsQueryBoundP (liftComp ((h w).run state) (I + keyed)) _ _
    rw [liftComp_add_left_eq_mapLens, isQueryBoundP_mapLens_iff _ (fun _ => Function.surjective_id)]
    simp
  · change IsQueryBoundP
      ((fun u : keyed key => (u, state)) <$> liftM ((I + keyed).query (.inr key)))
      _ _
    simp [hcounts key]

/-- Stateless analogue of `IsQueryBoundP.simulateQ_run_of_step`: when the simulation target
monad is `OracleComp spec'` directly (no `StateT` layer), the per-step bounds apply without
an external state argument. Captures the `liftComp` shape, where each `p`-step becomes one
`q`-query and each `¬ p`-step is `q`-free. -/
theorem IsQueryBoundP.simulateQ_of_step {ι' : Type u} {spec' : OracleSpec ι'}
    {p : ι → Prop} [DecidablePred p] {q : ι' → Prop} [DecidablePred q]
    {impl : QueryImpl spec (OracleComp spec')}
    {oa : OracleComp spec α} {n : ℕ}
    (h : IsQueryBoundP oa p n)
    (hstep_p : ∀ t, p t → IsQueryBoundP (impl t) q 1)
    (hstep_np : ∀ t, ¬ p t → IsQueryBoundP (impl t) q 0) :
    IsQueryBoundP (simulateQ impl oa) q n := by
  simpa only [Nat.mul_one] using h.simulateQ_of_step_le hstep_p hstep_np

/-- A simulation whose every step makes no `q`-query makes no `q`-query, whatever the
simulated computation. -/
theorem isQueryBoundP_simulateQ_zero {ι' : Type u} {spec' : OracleSpec ι'}
    {q : ι' → Prop} [DecidablePred q] {impl : QueryImpl spec (OracleComp spec')}
    (oa : OracleComp spec α) (h : ∀ t, IsQueryBoundP (impl t) q 0) :
    IsQueryBoundP (simulateQ impl oa) q 0 :=
  (isQueryBoundP_false oa 0).simulateQ_of_step (fun _ h => h.elim) fun t _ => h t

/-- Transfer a predicate-targeted query bound through `simulateQ` into an append-logged
`WriterT` target semantics, provided each simulated source query step is itself `q`-bounded (by
`1` on `p`-indices, by `0` on `¬ p`-indices). This is the `WriterT` counterpart of
`IsQueryBoundP.simulateQ_run_of_step`. -/
theorem IsQueryBoundP.simulateQ_run_writerT_of_step {ι' : Type u} {spec' : OracleSpec ι'}
    {ω : Type u} [EmptyCollection ω] [Append ω] [LawfulAppend ω]
    {p : ι → Prop} [DecidablePred p] {q : ι' → Prop} [DecidablePred q]
    {impl : QueryImpl spec (WriterT ω (OracleComp spec'))}
    {oa : OracleComp spec α} {n : ℕ}
    (h : IsQueryBoundP oa p n)
    (hstep_p : ∀ t, p t → IsQueryBoundP (impl t).run q 1)
    (hstep_np : ∀ t, ¬ p t → IsQueryBoundP (impl t).run q 0) :
    IsQueryBoundP (simulateQ impl oa).run q n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure x => simp
  | query_bind t mx ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      simp only [simulateQ_bind, WriterT.run_bind', simulateQ_spec_query]
      have hlift : IsQueryBoundP (impl t).run q (if p t then 1 else 0) := by
        by_cases hpt : p t
        · simpa [ite_eq_left hpt] using hstep_p t hpt
        · simpa [ite_eq_right hpt] using hstep_np t hpt
      have hbound : (if p t then 1 else 0) + (if p t then n - 1 else n) = n := by grind
      simpa [hbound] using isQueryBoundP_bind hlift fun u _ =>
        (isQueryBoundP_map_iff _ _ _).2 (ih u.1 (h.2 u.1))

/-- Transfer a predicate-targeted bound through `simulateQ` with a sum-of-implementations
`impl₁ + impl₂` on a sum source spec `spec₁ + spec₂`. The source predicate `p` is split into
its `.inl` and `.inr` branches, with separate step hypotheses for each impl on its own
sub-predicate. -/
theorem IsQueryBoundP.simulateQ_run_add_of_step
    {ι₁ ι₂ ι' : Type u} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    {spec' : OracleSpec ι'}
      {σ : Type u}
    {p : ι₁ ⊕ ι₂ → Prop} [DecidablePred p]
    {q : ι' → Prop} [DecidablePred q]
    {impl₁ : QueryImpl spec₁ (StateT σ (OracleComp spec'))}
    {impl₂ : QueryImpl spec₂ (StateT σ (OracleComp spec'))}
    {oa : OracleComp (spec₁ + spec₂) α} {n : ℕ}
    (h : IsQueryBoundP oa p n)
    (hstep_p₁ : ∀ t, p (.inl t) → ∀ s, IsQueryBoundP ((impl₁ t).run s) q 1)
    (hstep_np₁ : ∀ t, ¬ p (.inl t) → ∀ s, IsQueryBoundP ((impl₁ t).run s) q 0)
    (hstep_p₂ : ∀ t, p (.inr t) → ∀ s, IsQueryBoundP ((impl₂ t).run s) q 1)
    (hstep_np₂ : ∀ t, ¬ p (.inr t) → ∀ s, IsQueryBoundP ((impl₂ t).run s) q 0)
    (s : σ) :
    IsQueryBoundP ((simulateQ (impl₁ + impl₂) oa).run s) q n := by
  refine IsQueryBoundP.simulateQ_run_of_step h ?_ ?_ s
  · rintro (t | t) hp s
    · exact hstep_p₁ t hp s
    · exact hstep_p₂ t hp s
  · rintro (t | t) hnp s
    · exact hstep_np₁ t hnp s
    · exact hstep_np₂ t hnp s

/-- Specialization of `IsQueryBoundP.simulateQ_run_add_of_step` when the source predicate
is vacuously false on `.inr _` queries: only `impl₁` interacts with the predicate, and
`impl₂` only needs a uniform 0-bound step. -/
theorem IsQueryBoundP.simulateQ_run_add_inl_of_step
    {ι₁ ι₂ ι' : Type u} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    {spec' : OracleSpec ι'}
      {σ : Type u}
    {p : ι₁ ⊕ ι₂ → Prop} [DecidablePred p]
    {q : ι' → Prop} [DecidablePred q]
    {impl₁ : QueryImpl spec₁ (StateT σ (OracleComp spec'))}
    {impl₂ : QueryImpl spec₂ (StateT σ (OracleComp spec'))}
    {oa : OracleComp (spec₁ + spec₂) α} {n : ℕ}
    (hp_inr : ∀ t, ¬ p (.inr t))
    (h : IsQueryBoundP oa p n)
    (hstep_p₁ : ∀ t, p (.inl t) → ∀ s, IsQueryBoundP ((impl₁ t).run s) q 1)
    (hstep_np₁ : ∀ t, ¬ p (.inl t) → ∀ s, IsQueryBoundP ((impl₁ t).run s) q 0)
    (hstep_right : ∀ t s, IsQueryBoundP ((impl₂ t).run s) q 0)
    (s : σ) :
    IsQueryBoundP ((simulateQ (impl₁ + impl₂) oa).run s) q n :=
  IsQueryBoundP.simulateQ_run_add_of_step h hstep_p₁ hstep_np₁
    (fun t hp _ => absurd hp (hp_inr t))
    (fun t _ s => hstep_right t s) s

/-- Specialization of `IsQueryBoundP.simulateQ_run_add_of_step` when the source predicate
is vacuously false on `.inl _` queries: only `impl₂` interacts with the predicate, and
`impl₁` only needs a uniform 0-bound step. -/
theorem IsQueryBoundP.simulateQ_run_add_inr_of_step
    {ι₁ ι₂ ι' : Type u} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    {spec' : OracleSpec ι'}
      {σ : Type u}
    {p : ι₁ ⊕ ι₂ → Prop} [DecidablePred p]
    {q : ι' → Prop} [DecidablePred q]
    {impl₁ : QueryImpl spec₁ (StateT σ (OracleComp spec'))}
    {impl₂ : QueryImpl spec₂ (StateT σ (OracleComp spec'))}
    {oa : OracleComp (spec₁ + spec₂) α} {n : ℕ}
    (hp_inl : ∀ t, ¬ p (.inl t))
    (h : IsQueryBoundP oa p n)
    (hstep_left : ∀ t s, IsQueryBoundP ((impl₁ t).run s) q 0)
    (hstep_p₂ : ∀ t, p (.inr t) → ∀ s, IsQueryBoundP ((impl₂ t).run s) q 1)
    (hstep_np₂ : ∀ t, ¬ p (.inr t) → ∀ s, IsQueryBoundP ((impl₂ t).run s) q 0)
    (s : σ) :
    IsQueryBoundP ((simulateQ (impl₁ + impl₂) oa).run s) q n :=
  IsQueryBoundP.simulateQ_run_add_of_step h
    (fun t hp _ => absurd hp (hp_inl t))
    (fun t _ s => hstep_left t s)
    hstep_p₂ hstep_np₂ s

/-! ### Total-bound sum-handler transfer

`IsTotalQueryBound` lifts across `simulateQ (impl₁ + impl₂) oa` whenever each underlying
handler makes at most one query per step. The signature mirrors
`IsQueryBoundP.simulateQ_run_add_of_step` without the predicate machinery: every step on
either side counts toward the same uniform budget. -/

/-- If `oa` makes at most `n` queries, and from every state each step of `impl₁` and of `impl₂`
makes at most one query, then `(simulateQ (impl₁ + impl₂) oa).run s` makes at most `n`
queries. -/
theorem IsTotalQueryBound.simulateQ_run_add_of_step
    {ι₁ ι₂ ι' : Type u} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    {spec' : OracleSpec ι'}
      {σ : Type u}
    {impl₁ : QueryImpl spec₁ (StateT σ (OracleComp spec'))}
    {impl₂ : QueryImpl spec₂ (StateT σ (OracleComp spec'))}
    {oa : OracleComp (spec₁ + spec₂) α} {n : ℕ}
    (h : IsTotalQueryBound oa n)
    (hstep₁ : ∀ t : ι₁, ∀ s : σ, IsTotalQueryBound ((impl₁ t).run s) 1)
    (hstep₂ : ∀ t : ι₂, ∀ s : σ, IsTotalQueryBound ((impl₂ t).run s) 1)
    (s : σ) :
    IsTotalQueryBound ((simulateQ (impl₁ + impl₂) oa).run s) n := by
  refine IsTotalQueryBound.simulateQ_run_of_step h ?_ s
  rintro (t | t) s'
  · exact hstep₁ t s'
  · exact hstep₂ t s'

/-- Specialization of `IsTotalQueryBound.simulateQ_run_add_of_step` to a left-only
interaction: `impl₂` only needs a uniform 0-bound step. -/
theorem IsTotalQueryBound.simulateQ_run_add_inl_of_step
    {ι₁ ι₂ ι' : Type u} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    {spec' : OracleSpec ι'}
      {σ : Type u}
    {impl₁ : QueryImpl spec₁ (StateT σ (OracleComp spec'))}
    {impl₂ : QueryImpl spec₂ (StateT σ (OracleComp spec'))}
    {oa : OracleComp (spec₁ + spec₂) α} {n : ℕ}
    (h : IsTotalQueryBound oa n)
    (hstep₁ : ∀ t : ι₁, ∀ s : σ, IsTotalQueryBound ((impl₁ t).run s) 1)
    (hstep₂ : ∀ t : ι₂, ∀ s : σ, IsTotalQueryBound ((impl₂ t).run s) 0)
    (s : σ) :
    IsTotalQueryBound ((simulateQ (impl₁ + impl₂) oa).run s) n :=
  IsTotalQueryBound.simulateQ_run_add_of_step h hstep₁
    (fun t s' => (hstep₂ t s').mono (Nat.zero_le _)) s

/-- Specialization of `IsTotalQueryBound.simulateQ_run_add_of_step` to a right-only
interaction: `impl₁` only needs a uniform 0-bound step. -/
theorem IsTotalQueryBound.simulateQ_run_add_inr_of_step
    {ι₁ ι₂ ι' : Type u} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    {spec' : OracleSpec ι'}
      {σ : Type u}
    {impl₁ : QueryImpl spec₁ (StateT σ (OracleComp spec'))}
    {impl₂ : QueryImpl spec₂ (StateT σ (OracleComp spec'))}
    {oa : OracleComp (spec₁ + spec₂) α} {n : ℕ}
    (h : IsTotalQueryBound oa n)
    (hstep₁ : ∀ t : ι₁, ∀ s : σ, IsTotalQueryBound ((impl₁ t).run s) 0)
    (hstep₂ : ∀ t : ι₂, ∀ s : σ, IsTotalQueryBound ((impl₂ t).run s) 1)
    (s : σ) :
    IsTotalQueryBound ((simulateQ (impl₁ + impl₂) oa).run s) n :=
  IsTotalQueryBound.simulateQ_run_add_of_step h
    (fun t s' => (hstep₁ t s').mono (Nat.zero_le _))
    hstep₂ s

/-! ### Per-index sum-handler transfer

The per-index analogue of `IsTotalQueryBound.simulateQ_run_add_of_step`: each side's step
is required to make at most one query of its corresponding sum-tagged index in the result
spec, mirroring the single-spec `simulateQ_run_of_uniform_step`. -/

/-- If `oa` satisfies the per-index bound `qb`, and from every state each step of `impl₁` at `t`
makes at most one query, at `Sum.inl t`, and each step of `impl₂` at `t` at most one, at
`Sum.inr t`, then `(simulateQ (impl₁ + impl₂) oa).run s` also satisfies `qb`. -/
theorem IsPerIndexQueryBound.simulateQ_run_add_of_uniform_step
    {ι₁ ι₂ : Type u} [DecidableEq ι₁] [DecidableEq ι₂]
    {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    {σ : Type u}
    {impl₁ : QueryImpl spec₁ (StateT σ (OracleComp (spec₁ + spec₂)))}
    {impl₂ : QueryImpl spec₂ (StateT σ (OracleComp (spec₁ + spec₂)))}
    {oa : OracleComp (spec₁ + spec₂) α} {qb : ι₁ ⊕ ι₂ → ℕ}
    (h : IsPerIndexQueryBound oa qb)
    (hstep₁ : ∀ t : ι₁, ∀ s : σ,
      IsPerIndexQueryBound ((impl₁ t).run s) (Function.update 0 (Sum.inl t) 1))
    (hstep₂ : ∀ t : ι₂, ∀ s : σ,
      IsPerIndexQueryBound ((impl₂ t).run s) (Function.update 0 (Sum.inr t) 1))
    (s : σ) :
    IsPerIndexQueryBound ((simulateQ (impl₁ + impl₂) oa).run s) qb := by
  refine IsPerIndexQueryBound.simulateQ_run_of_uniform_step h ?_ s
  rintro (t | t) s'
  · exact hstep₁ t s'
  · exact hstep₂ t s'

/-- Specialization of `IsPerIndexQueryBound.simulateQ_run_add_of_uniform_step` to a left-only
interaction: `impl₂` only needs a uniform 0-step. -/
theorem IsPerIndexQueryBound.simulateQ_run_add_inl_of_uniform_step
    {ι₁ ι₂ : Type u} [DecidableEq ι₁] [DecidableEq ι₂]
    {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    {σ : Type u}
    {impl₁ : QueryImpl spec₁ (StateT σ (OracleComp (spec₁ + spec₂)))}
    {impl₂ : QueryImpl spec₂ (StateT σ (OracleComp (spec₁ + spec₂)))}
    {oa : OracleComp (spec₁ + spec₂) α} {qb : ι₁ ⊕ ι₂ → ℕ}
    (h : IsPerIndexQueryBound oa qb)
    (hstep₁ : ∀ t : ι₁, ∀ s : σ,
      IsPerIndexQueryBound ((impl₁ t).run s) (Function.update 0 (Sum.inl t) 1))
    (hstep₂ : ∀ t : ι₂, ∀ s : σ, IsPerIndexQueryBound ((impl₂ t).run s) 0)
    (s : σ) :
    IsPerIndexQueryBound ((simulateQ (impl₁ + impl₂) oa).run s) qb :=
  IsPerIndexQueryBound.simulateQ_run_add_of_uniform_step h hstep₁
    (fun t s' => (hstep₂ t s').mono (fun _ => Nat.zero_le _)) s

/-- Specialization of `IsPerIndexQueryBound.simulateQ_run_add_of_uniform_step` to a right-only
interaction: `impl₁` only needs a uniform 0-step. -/
theorem IsPerIndexQueryBound.simulateQ_run_add_inr_of_uniform_step
    {ι₁ ι₂ : Type u} [DecidableEq ι₁] [DecidableEq ι₂]
    {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    {σ : Type u}
    {impl₁ : QueryImpl spec₁ (StateT σ (OracleComp (spec₁ + spec₂)))}
    {impl₂ : QueryImpl spec₂ (StateT σ (OracleComp (spec₁ + spec₂)))}
    {oa : OracleComp (spec₁ + spec₂) α} {qb : ι₁ ⊕ ι₂ → ℕ}
    (h : IsPerIndexQueryBound oa qb)
    (hstep₁ : ∀ t : ι₁, ∀ s : σ, IsPerIndexQueryBound ((impl₁ t).run s) 0)
    (hstep₂ : ∀ t : ι₂, ∀ s : σ,
      IsPerIndexQueryBound ((impl₂ t).run s) (Function.update 0 (Sum.inr t) 1))
    (s : σ) :
    IsPerIndexQueryBound ((simulateQ (impl₁ + impl₂) oa).run s) qb :=
  IsPerIndexQueryBound.simulateQ_run_add_of_uniform_step h
    (fun t s' => (hstep₁ t s').mono (fun _ => Nat.zero_le _))
    hstep₂ s

/-! ## Simulation restricted to reachable queries

`AllQueriesSatisfy oa P` bounds which indices `oa` can query, so a stateful handler only needs
to behave well on `P`-indices for the simulation of `oa` to inherit that behaviour. The handler
may still update its state on the other indices, which `oa` never reaches. -/

/-- If every query `oa` can make satisfies `P`, and `impl` answers each `P`-query without
changing its state, then simulating `oa` leaves the state unchanged. -/
theorem AllQueriesSatisfy.simulateQ_run_eq_map_run'
    {m : Type u → Type v} [Monad m] [LawfulMonad m] {σ : Type u}
    {impl : QueryImpl spec (StateT σ m)} {P : ι → Prop} {oa : OracleComp spec α}
    (h : AllQueriesSatisfy oa P)
    (himpl : ∀ t, P t → ∀ s, (impl t).run s = (·, s) <$> (impl t).run' s) (s : σ) :
    (simulateQ impl oa).run s = (·, s) <$> (simulateQ impl oa).run' s := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t mx ih =>
      rw [allQueriesSatisfy_query_bind_iff] at h
      have hrun : (simulateQ impl (liftM (spec.query t) >>= mx)).run s =
          (impl t).run' s >>= fun u => (·, s) <$> (simulateQ impl (mx u)).run' s := by
        simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
          monadLift_self, StateT.run_bind, himpl t h.1 s, bind_map_left]
        exact bind_congr fun u => ih u (h.2 u)
      rw [StateT.run'_eq, hrun]
      simp only [map_bind, Functor.map_map, id_map']

/-- Output-only sequencing under `AllQueriesSatisfy.simulateQ_run_eq_map_run'`: a prefix that
leaves the state unchanged hands the initial state to the continuation. -/
theorem AllQueriesSatisfy.simulateQ_run'_bind
    {m : Type u → Type v} [Monad m] [LawfulMonad m] {σ : Type u}
    {impl : QueryImpl spec (StateT σ m)} {P : ι → Prop} {oa : OracleComp spec α}
    (h : AllQueriesSatisfy oa P)
    (himpl : ∀ t, P t → ∀ s, (impl t).run s = (·, s) <$> (impl t).run' s)
    (ob : α → OracleComp spec β) (s : σ) :
    (simulateQ impl (oa >>= ob)).run' s =
      (simulateQ impl oa).run' s >>= fun x => (simulateQ impl (ob x)).run' s := by
  rw [simulateQ_bind, StateT.run'_eq, StateT.run_bind, h.simulateQ_run_eq_map_run' himpl s,
    bind_map_left, map_bind]
  rfl

/-- A state map that commutes with every step of the handlers at the queries satisfying `P`
commutes with the simulation of a program whose queries all satisfy `P`: running the program and
mapping the final state is running it from the mapped state. -/
theorem AllQueriesSatisfy.map_run_simulateQ_eq_of_query_map_eq
    {m : Type u → Type v} [Monad m] [LawfulMonad m] {σ₁ σ₂ : Type u}
    {impl₁ : QueryImpl spec (StateT σ₁ m)} {impl₂ : QueryImpl spec (StateT σ₂ m)}
    {P : ι → Prop} {oa : OracleComp spec α} (h : AllQueriesSatisfy oa P) (proj : σ₁ → σ₂)
    (hproj : ∀ t, P t → ∀ s, Prod.map id proj <$> (impl₁ t).run s = (impl₂ t).run (proj s))
    (s : σ₁) :
    Prod.map id proj <$> (simulateQ impl₁ oa).run s = (simulateQ impl₂ oa).run (proj s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t k ih =>
      rw [allQueriesSatisfy_query_bind_iff] at h
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
      rw [← hproj t h.1 s, bind_map_left]
      exact bind_congr fun x => ih x.1 (h.2 x.1) x.2

/-- **State projection within a query budget.** Suppose `oa` satisfies the query bound
`IsQueryBound oa budget canQuery cost`, and `inv s b` relates a state of `impl₁` to the budget
left. If every step of `impl₁` at a query that `canQuery t b` allows preserves `inv` with the
budget lowered to `cost t b`, and commutes there with the state map `proj`, then running `oa`
under `impl₁` and mapping the final state is running it under `impl₂` from the mapped state.
Outside the budget the two handlers may differ. This is the budget-gated form of
`OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv'`. -/
theorem IsQueryBound.map_run_simulateQ_eq_of_query_map_eq
    {ι' : Type u} {spec' : OracleSpec.{u, u} ι'} {σ₁ σ₂ : Type u} {B : Type*}
    {impl₁ : QueryImpl spec (StateT σ₁ (OracleComp spec'))}
    {impl₂ : QueryImpl spec (StateT σ₂ (OracleComp spec'))}
    {canQuery : ι → B → Prop} {cost : ι → B → B} {oa : OracleComp spec α} {budget : B}
    (h : IsQueryBound oa budget canQuery cost) (inv : σ₁ → B → Prop) (proj : σ₁ → σ₂)
    (hinv : ∀ t b, canQuery t b → ∀ s, inv s b →
      ∀ z ∈ support ((impl₁ t).run s), inv z.2 (cost t b))
    (hproj : ∀ t b, canQuery t b → ∀ s, inv s b →
      Prod.map id proj <$> (impl₁ t).run s = (impl₂ t).run (proj s))
    (s : σ₁) (hs : inv s budget) :
    Prod.map id proj <$> (simulateQ impl₁ oa).run s = (simulateQ impl₂ oa).run (proj s) := by
  induction oa using OracleComp.inductionOn generalizing budget s with
  | pure x => simp
  | query_bind t k ih =>
      rw [isQueryBound_query_bind_iff] at h
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
      rw [← hproj t budget h.1 s hs, bind_map_left]
      exact bind_congr_of_forall_mem_support _ fun x hx =>
        ih x.1 (h.2 x.1) x.2 (hinv t budget h.1 s hs x hx)

/-- The outputs of the two runs in `IsQueryBound.map_run_simulateQ_eq_of_query_map_eq` are
equal. -/
theorem IsQueryBound.run'_simulateQ_eq_of_query_map_eq
    {ι' : Type u} {spec' : OracleSpec.{u, u} ι'} {σ₁ σ₂ : Type u} {B : Type*}
    {impl₁ : QueryImpl spec (StateT σ₁ (OracleComp spec'))}
    {impl₂ : QueryImpl spec (StateT σ₂ (OracleComp spec'))}
    {canQuery : ι → B → Prop} {cost : ι → B → B} {oa : OracleComp spec α} {budget : B}
    (h : IsQueryBound oa budget canQuery cost) (inv : σ₁ → B → Prop) (proj : σ₁ → σ₂)
    (hinv : ∀ t b, canQuery t b → ∀ s, inv s b →
      ∀ z ∈ support ((impl₁ t).run s), inv z.2 (cost t b))
    (hproj : ∀ t b, canQuery t b → ∀ s, inv s b →
      Prod.map id proj <$> (impl₁ t).run s = (impl₂ t).run (proj s))
    (s : σ₁) (hs : inv s budget) :
    (simulateQ impl₁ oa).run' s = (simulateQ impl₂ oa).run' (proj s) := by
  have hmap := congrArg (fun p => Prod.fst <$> p)
    (h.map_run_simulateQ_eq_of_query_map_eq inv proj hinv hproj s hs)
  simpa [StateT.run'_eq, Functor.map_map, Function.comp_def] using hmap

/-- **Invariants of a run with restricted queries.** If every query of `oa` satisfies `P`, and
every step of `impl` at a query satisfying `P` preserves `Inv`, then a run of `oa` from a state
satisfying `Inv` ends in a state satisfying `Inv`. -/
theorem AllQueriesSatisfy.holds_of_mem_support_run_simulateQ {ι : Type*} {spec : OracleSpec ι}
    {σ α : Type} {impl : QueryImpl spec (StateT σ ProbComp)} {P : ι → Prop}
    {oa : OracleComp spec α} (h : AllQueriesSatisfy oa P) (Inv : σ → Prop)
    (hstep : ∀ t, P t → ∀ s, Inv s → ∀ z ∈ support ((impl t).run s), Inv z.2) {s : σ}
    (hs : Inv s) {z : α × σ} (hz : z ∈ support ((simulateQ impl oa).run s)) : Inv z.2 := by
  induction oa using OracleComp.inductionOn generalizing s z with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    exact hz ▸ hs
  | query_bind t oa ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    have hz' : z ∈ support (((simulateQ impl
        (OracleSpec.query t : OracleComp spec (spec.Range t))).run s) >>=
          fun w ↦ (simulateQ impl (oa w.1)).run w.2) := by
      simpa [simulateQ_bind, OracleComp.liftM_def] using hz
    obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).1 hz'
    exact ih w.1 (h.2 w.1) (hstep t h.1 s hs w (by simpa [simulateQ_spec_query] using hw)) hz

/-- Interpreters agree on every program whose queries satisfy their agreement predicate. -/
theorem AllQueriesSatisfy.simulateQ_eq_of_query_eq
    {ι : Type u} {spec : OracleSpec.{u, u} ι} {α : Type u}
    {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {program : OracleComp spec α} {P : ι → Prop}
    {left right : QueryImpl spec m}
    (allowed : AllQueriesSatisfy program P)
    (step : ∀ input, P input → left input = right input) :
    _root_.simulateQ left program = _root_.simulateQ right program := by
  induction program using OracleComp.inductionOn with
  | pure answer => simp
  | query_bind input next ih =>
      obtain ⟨hinput, hnext⟩ :=
        (allQueriesSatisfy_query_bind_iff _ _ _).mp allowed
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        monadLift_self, step input hinput]
      exact bind_congr fun answer => ih answer (hnext answer)

/-- A simulation of a program whose queries all satisfy `P`, through a handler whose programs at
the queries satisfying `P` make only queries satisfying `Q`, makes only queries satisfying `Q`. -/
theorem AllQueriesSatisfy.simulateQ {τ : Type u} {spec' : OracleSpec.{u, u} τ}
    {impl : QueryImpl spec (OracleComp spec')} {P : ι → Prop} {Q : τ → Prop}
    {oa : OracleComp spec α} (h : AllQueriesSatisfy oa P)
    (himpl : ∀ t, P t → AllQueriesSatisfy (impl t) Q) :
    AllQueriesSatisfy (_root_.simulateQ impl oa) Q := by
  induction oa using OracleComp.inductionOn with
  | pure x => exact allQueriesSatisfy_pure x Q
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    rw [simulateQ_bind, simulateQ_spec_query]
    exact allQueriesSatisfy_bind (himpl t h.1) fun u ↦ ih u (h.2 u)

/-- A stateful simulation of a program whose queries all satisfy `P`, through a handler whose
steps at the queries satisfying `P` make, from every state, only queries satisfying `Q`, makes only
queries satisfying `Q` from every initial state. -/
theorem AllQueriesSatisfy.simulateQ_run {τ σ : Type u} {spec' : OracleSpec.{u, u} τ}
    {impl : QueryImpl spec (StateT σ (OracleComp spec'))} {P : ι → Prop} {Q : τ → Prop}
    {oa : OracleComp spec α} (h : AllQueriesSatisfy oa P)
    (himpl : ∀ t, P t → ∀ s, AllQueriesSatisfy ((impl t).run s) Q) (s : σ) :
    AllQueriesSatisfy ((_root_.simulateQ impl oa).run s) Q := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => exact allQueriesSatisfy_pure _ _
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    exact allQueriesSatisfy_bind (himpl t h.1 s) fun z ↦ ih z.1 (h.2 z.1) z.2

/-! ## Biconditional transfer under query-count-preserving simulators

`OracleSpec.countingOracle` and the transformers `QueryImpl.withTraceBefore`,
`QueryImpl.withTrace`, `QueryImpl.withTraceAppend`, `QueryImpl.withTraceAppendBefore`,
`QueryImpl.withCost` and `QueryImpl.withCounting` answer each source query with exactly the
queries of the base handler and add a writer output that the base run does not see. Bounds
transfer in both directions via the `fst_map_run_*` projection identities and
`isQueryBound_iff_of_map_eq`, `isQueryBoundP_iff_of_map_eq` and
`isPerIndexQueryBound_iff_of_map_eq`.

Handlers that answer some queries from a cache or a seed (`OracleSpec.cachingOracle`,
`OracleSpec.randomOracle`, `OracleSpec.seededOracle`) make fewer queries and admit only the
forward direction. For those, use `IsTotalQueryBound.simulateQ_run_of_step` or the caching
results such as `OracleComp.IsTotalQueryBound.simulateQ_run_withCaching`. -/

theorem isTotalQueryBound_run_simulateQ_countingOracle_iff
    {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι} {α : Type}
    (oa : OracleComp spec α) (n : ℕ) :
    IsTotalQueryBound ((simulateQ countingOracle oa).run) n ↔
    IsTotalQueryBound oa n :=
  isQueryBound_iff_of_map_eq (countingOracle.fst_map_run_simulateQ oa) _ _

theorem isQueryBoundP_run_simulateQ_countingOracle_iff
    {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
     {α : Type}
    (oa : OracleComp spec α) (p : ι → Prop) [DecidablePred p] (n : ℕ) :
    IsQueryBoundP ((simulateQ countingOracle oa).run) p n ↔
    IsQueryBoundP oa p n :=
  isQueryBoundP_iff_of_map_eq (p := p) (countingOracle.fst_map_run_simulateQ oa)

theorem isTotalQueryBound_run_simulateQ_withTraceBefore_iff
    {ι : Type u} {spec : OracleSpec ι}
    {ι' : Type u} {spec' : OracleSpec ι'}
    {ω : Type u} [Monoid ω]
    (so : QueryImpl spec (OracleComp spec')) (traceFn : spec.Domain → ω)
    {α : Type u} (mx : OracleComp spec α) (n : ℕ) :
    IsTotalQueryBound ((simulateQ (so.withTraceBefore traceFn) mx).run) n ↔
    IsTotalQueryBound (simulateQ so mx) n :=
  isQueryBound_iff_of_map_eq (QueryImpl.fst_map_run_withTraceBefore so traceFn mx) _ _

theorem isQueryBoundP_run_simulateQ_withTraceBefore_iff
    {ι : Type u} {spec : OracleSpec ι}
    {ι' : Type u} {spec' : OracleSpec ι'}
    {ω : Type u} [Monoid ω]
    (so : QueryImpl spec (OracleComp spec')) (traceFn : spec.Domain → ω)
    {α : Type u} (mx : OracleComp spec α)
    (q : ι' → Prop) [DecidablePred q] (n : ℕ) :
    IsQueryBoundP ((simulateQ (so.withTraceBefore traceFn) mx).run) q n ↔
    IsQueryBoundP (simulateQ so mx) q n :=
  isQueryBoundP_iff_of_map_eq (p := q) (QueryImpl.fst_map_run_withTraceBefore so traceFn mx)

theorem isTotalQueryBound_run_simulateQ_withTraceAppend_iff
    {ι : Type u} {spec : OracleSpec ι}
    {ι' : Type u} {spec' : OracleSpec ι'}
    {ω : Type u} [EmptyCollection ω] [Append ω] [LawfulAppend ω]
    (so : QueryImpl spec (OracleComp spec'))
    (traceFn : (t : spec.Domain) → spec.Range t → ω)
    {α : Type u} (mx : OracleComp spec α) (n : ℕ) :
    IsTotalQueryBound ((simulateQ (so.withTraceAppend traceFn) mx).run) n ↔
    IsTotalQueryBound (simulateQ so mx) n :=
  isQueryBound_iff_of_map_eq (QueryImpl.fst_map_run_withTraceAppend so traceFn mx) _ _

theorem isQueryBoundP_run_simulateQ_withTraceAppend_iff
    {ι : Type u} {spec : OracleSpec ι}
    {ι' : Type u} {spec' : OracleSpec ι'}
    {ω : Type u} [EmptyCollection ω] [Append ω] [LawfulAppend ω]
    (so : QueryImpl spec (OracleComp spec'))
    (traceFn : (t : spec.Domain) → spec.Range t → ω)
    {α : Type u} (mx : OracleComp spec α)
    (q : ι' → Prop) [DecidablePred q] (n : ℕ) :
    IsQueryBoundP ((simulateQ (so.withTraceAppend traceFn) mx).run) q n ↔
    IsQueryBoundP (simulateQ so mx) q n :=
  isQueryBoundP_iff_of_map_eq (p := q) (QueryImpl.fst_map_run_withTraceAppend so traceFn mx)

theorem isTotalQueryBound_run_simulateQ_withTrace_iff
    {ι : Type u} {spec : OracleSpec ι}
    {ι' : Type u} {spec' : OracleSpec ι'}
    {ω : Type u} [Monoid ω]
    (so : QueryImpl spec (OracleComp spec'))
    (traceFn : (t : spec.Domain) → spec.Range t → ω)
    {α : Type u} (mx : OracleComp spec α) (n : ℕ) :
    IsTotalQueryBound ((simulateQ (so.withTrace traceFn) mx).run) n ↔
    IsTotalQueryBound (simulateQ so mx) n :=
  isQueryBound_iff_of_map_eq (QueryImpl.fst_map_run_withTrace so traceFn mx) _ _

theorem isQueryBoundP_run_simulateQ_withTrace_iff
    {ι : Type u} {spec : OracleSpec ι}
    {ι' : Type u} {spec' : OracleSpec ι'}
    {ω : Type u} [Monoid ω]
    (so : QueryImpl spec (OracleComp spec'))
    (traceFn : (t : spec.Domain) → spec.Range t → ω)
    {α : Type u} (mx : OracleComp spec α)
    (q : ι' → Prop) [DecidablePred q] (n : ℕ) :
    IsQueryBoundP ((simulateQ (so.withTrace traceFn) mx).run) q n ↔
    IsQueryBoundP (simulateQ so mx) q n :=
  isQueryBoundP_iff_of_map_eq (p := q) (QueryImpl.fst_map_run_withTrace so traceFn mx)

theorem isTotalQueryBound_run_simulateQ_withTraceAppendBefore_iff
    {ι : Type u} {spec : OracleSpec ι}
    {ι' : Type u} {spec' : OracleSpec ι'}
    {ω : Type u} [EmptyCollection ω] [Append ω] [LawfulAppend ω]
    (so : QueryImpl spec (OracleComp spec')) (traceFn : spec.Domain → ω)
    {α : Type u} (mx : OracleComp spec α) (n : ℕ) :
    IsTotalQueryBound ((simulateQ (so.withTraceAppendBefore traceFn) mx).run) n ↔
    IsTotalQueryBound (simulateQ so mx) n :=
  isQueryBound_iff_of_map_eq (QueryImpl.fst_map_run_withTraceAppendBefore so traceFn mx) _ _

theorem isQueryBoundP_run_simulateQ_withTraceAppendBefore_iff
    {ι : Type u} {spec : OracleSpec ι}
    {ι' : Type u} {spec' : OracleSpec ι'}
    {ω : Type u} [EmptyCollection ω] [Append ω] [LawfulAppend ω]
    (so : QueryImpl spec (OracleComp spec')) (traceFn : spec.Domain → ω)
    {α : Type u} (mx : OracleComp spec α)
    (q : ι' → Prop) [DecidablePred q] (n : ℕ) :
    IsQueryBoundP ((simulateQ (so.withTraceAppendBefore traceFn) mx).run) q n ↔
    IsQueryBoundP (simulateQ so mx) q n :=
  isQueryBoundP_iff_of_map_eq (p := q) (QueryImpl.fst_map_run_withTraceAppendBefore so traceFn mx)

theorem isTotalQueryBound_run_simulateQ_withCost_iff
    {ι : Type u} {spec : OracleSpec ι}
    {ι' : Type u} {spec' : OracleSpec ι'}
    {ω : Type u} [Monoid ω]
    (so : QueryImpl spec (OracleComp spec')) (costFn : spec.Domain → ω)
    {α : Type u} (mx : OracleComp spec α) (n : ℕ) :
    IsTotalQueryBound ((simulateQ (so.withCost costFn) mx).run) n ↔
    IsTotalQueryBound (simulateQ so mx) n :=
  isQueryBound_iff_of_map_eq (QueryImpl.fst_map_run_withCost so costFn mx) _ _

theorem isQueryBoundP_run_simulateQ_withCost_iff
    {ι : Type u} {spec : OracleSpec ι}
    {ι' : Type u} {spec' : OracleSpec ι'}
    {ω : Type u} [Monoid ω]
    (so : QueryImpl spec (OracleComp spec')) (costFn : spec.Domain → ω)
    {α : Type u} (mx : OracleComp spec α)
    (q : ι' → Prop) [DecidablePred q] (n : ℕ) :
    IsQueryBoundP ((simulateQ (so.withCost costFn) mx).run) q n ↔
    IsQueryBoundP (simulateQ so mx) q n :=
  isQueryBoundP_iff_of_map_eq (p := q) (QueryImpl.fst_map_run_withCost so costFn mx)

theorem isTotalQueryBound_run_simulateQ_withCounting_iff
    {ι : Type u} [DecidableEq ι] {spec : OracleSpec ι}
    {ι' : Type u} {spec' : OracleSpec ι'}
    (so : QueryImpl spec (OracleComp spec'))
    {α : Type u} (mx : OracleComp spec α) (n : ℕ) :
    IsTotalQueryBound ((simulateQ (so.withCounting) mx).run) n ↔
    IsTotalQueryBound (simulateQ so mx) n :=
  isQueryBound_iff_of_map_eq (QueryImpl.fst_map_run_withCounting so mx) _ _

theorem isQueryBoundP_run_simulateQ_withCounting_iff
    {ι : Type u} [DecidableEq ι] {spec : OracleSpec ι}
    {ι' : Type u} {spec' : OracleSpec ι'}
    (so : QueryImpl spec (OracleComp spec'))
    {α : Type u} (mx : OracleComp spec α)
    (q : ι' → Prop) [DecidablePred q] (n : ℕ) :
    IsQueryBoundP ((simulateQ (so.withCounting) mx).run) q n ↔
    IsQueryBoundP (simulateQ so mx) q n :=
  isQueryBoundP_iff_of_map_eq (p := q) (QueryImpl.fst_map_run_withCounting so mx)

/-! ### Per-index analogues -/

theorem isPerIndexQueryBound_run_simulateQ_countingOracle_iff
    {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
     {α : Type}
    (oa : OracleComp spec α) (qb : ι → ℕ) :
    IsPerIndexQueryBound ((simulateQ countingOracle oa).run) qb ↔
    IsPerIndexQueryBound oa qb :=
  isPerIndexQueryBound_iff_of_map_eq (countingOracle.fst_map_run_simulateQ oa)

theorem isPerIndexQueryBound_run_simulateQ_withTraceBefore_iff
    {ι : Type u} {spec : OracleSpec ι}
    {ι' : Type u} [DecidableEq ι'] {spec' : OracleSpec ι'}
    {ω : Type u} [Monoid ω]
    (so : QueryImpl spec (OracleComp spec')) (traceFn : spec.Domain → ω)
    {α : Type u} (mx : OracleComp spec α) (qb : ι' → ℕ) :
    IsPerIndexQueryBound ((simulateQ (so.withTraceBefore traceFn) mx).run) qb ↔
    IsPerIndexQueryBound (simulateQ so mx) qb :=
  isPerIndexQueryBound_iff_of_map_eq (QueryImpl.fst_map_run_withTraceBefore so traceFn mx)

theorem isPerIndexQueryBound_run_simulateQ_withTrace_iff
    {ι : Type u} {spec : OracleSpec ι}
    {ι' : Type u} [DecidableEq ι'] {spec' : OracleSpec ι'}
    {ω : Type u} [Monoid ω]
    (so : QueryImpl spec (OracleComp spec'))
    (traceFn : (t : spec.Domain) → spec.Range t → ω)
    {α : Type u} (mx : OracleComp spec α) (qb : ι' → ℕ) :
    IsPerIndexQueryBound ((simulateQ (so.withTrace traceFn) mx).run) qb ↔
    IsPerIndexQueryBound (simulateQ so mx) qb :=
  isPerIndexQueryBound_iff_of_map_eq (QueryImpl.fst_map_run_withTrace so traceFn mx)

theorem isPerIndexQueryBound_run_simulateQ_withTraceAppendBefore_iff
    {ι : Type u} {spec : OracleSpec ι}
    {ι' : Type u} [DecidableEq ι'] {spec' : OracleSpec ι'}
    {ω : Type u} [EmptyCollection ω] [Append ω] [LawfulAppend ω]
    (so : QueryImpl spec (OracleComp spec')) (traceFn : spec.Domain → ω)
    {α : Type u} (mx : OracleComp spec α) (qb : ι' → ℕ) :
    IsPerIndexQueryBound ((simulateQ (so.withTraceAppendBefore traceFn) mx).run) qb ↔
    IsPerIndexQueryBound (simulateQ so mx) qb :=
  isPerIndexQueryBound_iff_of_map_eq (QueryImpl.fst_map_run_withTraceAppendBefore so traceFn mx)

theorem isPerIndexQueryBound_run_simulateQ_withTraceAppend_iff
    {ι : Type u} {spec : OracleSpec ι}
    {ι' : Type u} [DecidableEq ι'] {spec' : OracleSpec ι'}
    {ω : Type u} [EmptyCollection ω] [Append ω] [LawfulAppend ω]
    (so : QueryImpl spec (OracleComp spec'))
    (traceFn : (t : spec.Domain) → spec.Range t → ω)
    {α : Type u} (mx : OracleComp spec α) (qb : ι' → ℕ) :
    IsPerIndexQueryBound ((simulateQ (so.withTraceAppend traceFn) mx).run) qb ↔
    IsPerIndexQueryBound (simulateQ so mx) qb :=
  isPerIndexQueryBound_iff_of_map_eq (QueryImpl.fst_map_run_withTraceAppend so traceFn mx)

theorem isPerIndexQueryBound_run_simulateQ_withCost_iff
    {ι : Type u} {spec : OracleSpec ι}
    {ι' : Type u} [DecidableEq ι'] {spec' : OracleSpec ι'}
    {ω : Type u} [Monoid ω]
    (so : QueryImpl spec (OracleComp spec')) (costFn : spec.Domain → ω)
    {α : Type u} (mx : OracleComp spec α) (qb : ι' → ℕ) :
    IsPerIndexQueryBound ((simulateQ (so.withCost costFn) mx).run) qb ↔
    IsPerIndexQueryBound (simulateQ so mx) qb :=
  isPerIndexQueryBound_iff_of_map_eq (QueryImpl.fst_map_run_withCost so costFn mx)

theorem isPerIndexQueryBound_run_simulateQ_withCounting_iff
    {ι : Type u} [DecidableEq ι] {spec : OracleSpec ι}
    {ι' : Type u} [DecidableEq ι'] {spec' : OracleSpec ι'}
    (so : QueryImpl spec (OracleComp spec'))
    {α : Type u} (mx : OracleComp spec α) (qb : ι' → ℕ) :
    IsPerIndexQueryBound ((simulateQ (so.withCounting) mx).run) qb ↔
    IsPerIndexQueryBound (simulateQ so mx) qb :=
  isPerIndexQueryBound_iff_of_map_eq (QueryImpl.fst_map_run_withCounting so mx)

/-- Worst-case per-index query bound as a function of input size:
for all inputs `x` with `size x ≤ n`, the computation `f x` makes at most `bound n i`
queries at index `i` on every path. -/
@[expose]
def QueryUpperBound [DecidableEq ι] (f : α → OracleComp spec β) (size : α → ℕ)
    (bound : ℕ → ι → ℕ) : Prop :=
  ∀ n x, size x ≤ n → IsPerIndexQueryBound (f x) (bound n)

/-- Total query upper bound: there exists a constant `k` such that for all inputs `x`
with `size x ≤ n`, the computation `f x` makes at most `k * bound n` queries in total on every
path. The body is `IsTotalQueryBound (f x) (k * bound n)` written out as an `IsQueryBound`. -/
@[expose]
def TotalQueryUpperBound (f : α → OracleComp spec β) (size : α → ℕ) (bound : ℕ → ℕ) : Prop :=
  ∃ k : ℕ, ∀ n x, size x ≤ n → IsQueryBound (f x) (k * bound n)
    (fun _ b => 0 < b) (fun _ b => b - 1)

/-- `PolyQueryUpperBound f size` says that for some polynomial `qb i` at each index `i`, every
input `x` with `size x ≤ n` makes at most `(qb i).eval n` queries at index `i`. Unlike
`PolyQueries`, the oracle spec is fixed and the statement is a `Prop`. -/
@[expose]
def PolyQueryUpperBound [DecidableEq ι] (f : α → OracleComp spec β) (size : α → ℕ) : Prop :=
  ∃ qb : ι → Polynomial ℕ, QueryUpperBound f size (fun n i => (qb i).eval n)

/-- If `f` has a `QueryUpperBound`, then each `f x` satisfies `IsPerIndexQueryBound`. -/
lemma QueryUpperBound.apply [DecidableEq ι]
    {f : α → OracleComp spec β} {size : α → ℕ} {bound : ℕ → ι → ℕ}
    (h : QueryUpperBound f size bound) (x : α) :
    IsPerIndexQueryBound (f x) (bound (size x)) :=
  h (size x) x le_rfl

/-- If `oa` is a computation indexed by a security parameter, then `PolyQueries oa`
gives for each index a polynomial `qb` of the security parameter that bounds the number of
queries at that index. -/
structure PolyQueries {ι : Type} [DecidableEq ι] {spec : ℕ → OracleSpec ι}
    {α β : ℕ → Type} (oa : (n : ℕ) → α n → OracleComp (spec n) (β n)) where
  /-- `qb i` is a polynomial bound on the queries made at index `i`. -/
  qb : ι → Polynomial ℕ
  /-- The bound is actually a bound on the number of queries made. -/
  qb_isQueryBound (n : ℕ) (x : α n) :
    IsPerIndexQueryBound (oa n x) (fun i => (qb i).eval n)

end OracleComp
