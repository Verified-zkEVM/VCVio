/-
Copyright (c) 2026 Tom Wambsgans. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, Alexander Hicks
-/

module

public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import VCVio.EvalDist.ProbabilityBounds
public import VCVio.OracleComp.EvalDist.Measure

/-!
# Weighted query caps with an explicit stop result

`OracleComp.WeightedCap.capCompOpt weight limit oa` runs `oa` under a budget `limit : ℕ` on the
total weight of its queries. Before each query `t` it compares `weight t` with the remaining
budget. If the weight fits, it makes the query and subtracts the weight from the budget. If not,
it refuses the query: it returns `none` without making the query or running the rest of `oa`. A
result `x` of `oa` becomes `some x`. Every query is charged its weight, a repeated query
included, and a zero-weight query is allowed even at zero budget. The cap acts on every path; it
involves no distribution.

`OracleComp.WeightedCap.ReportsCost impl weight cost` says that the state of a handler `impl` into
`StateT S ProbComp` holds a counter `cost` that grows by exactly `weight t` on each query `t`. For
such handlers the file relates the capped run to the uncapped run `simulateQ impl oa`.
Probabilities are those of the `ProbComp` run of `impl`, and each event is about the returned
value and the final handler state together.

The files in `WeightedCap/` add a handler that enforces the cap (`WeightedCap/Handler.lean`), a
bound on a resource along capped runs (`WeightedCap/Resource.lean`), and a comparison of two caps
(`WeightedCap/Domination.lean`).

## Main definitions

* `OracleComp.WeightedCap.capCompOpt weight limit oa`: `oa` with each query charged its weight
  before it is made, stopping with `none` at the first query whose weight exceeds the remaining
  budget.
* `OracleComp.WeightedCap.ReportsCost impl weight cost`: the state of `impl` counts the total
  weight of the queries answered so far.

## Main statements

* `OracleComp.WeightedCap.evalDist_capCompOpt`: if every possible uncapped run adds at most
  `limit` to the reported cost, the capped run has the distribution of the uncapped run, with each
  result wrapped in `some`.
* `OracleComp.WeightedCap.cost_capCompOpt_le`: on every possible capped run, stopped or not, the
  reported cost grows by at most `limit`.
* `OracleComp.WeightedCap.isQueryBoundP_capCompOpt`: if every query satisfying `p` has positive
  weight, the capped computation makes at most `limit` such queries on every path.
* `OracleComp.WeightedCap.prEvent_run_capCompOpt_some_le`: an event on a result returned as `some`
  and the final state is at most as likely under the capped run as under the uncapped run.
* `OracleComp.WeightedCap.mem_support_of_capCompOpt_some`: a capped run that returns `some x` is a
  possible run of the uncapped computation.
-/

public section

open OracleSpec

namespace OracleComp.WeightedCap

variable {ι : Type} {spec : OracleSpec ι} {α : Type}

/-- Run `oa` under the budget `limit` on the total weight of its queries. Before each query `t`,
compare `weight t` with the remaining budget. If it fits, make the query and continue with the
budget reduced by `weight t`. Otherwise return `none` without making the query. A run that ends
within the budget returns `some x` for the result `x` of `oa`. -/
@[expose] noncomputable def capCompOpt (weight : ι → Nat) :
    Nat → OracleComp spec α → OracleComp spec (Option α) :=
  fun limit oa => OracleComp.construct (C := fun _ => Nat → OracleComp spec (Option α))
    (fun value _ => pure (some value))
    (fun t _ rest remaining =>
      if weight t ≤ remaining then
        liftM (spec.query t) >>= fun answer => rest answer (remaining - weight t)
      else pure none) oa limit

/-- The option-reporting cap returns a pure value as `some`. -/
theorem capCompOpt_pure (weight : ι → Nat) (limit : Nat) (value : α) :
    capCompOpt weight limit (pure value : OracleComp spec α) = pure (some value) := rfl

/-- The cap makes a query whose weight fits the budget and continues with the reduced budget;
otherwise it returns `none`. -/
theorem capCompOpt_query_bind (weight : ι → Nat) (limit : Nat) (t : ι)
    (next : spec.Range t → OracleComp spec α) :
    capCompOpt weight limit (liftM (spec.query t) >>= next) =
      if weight t ≤ limit then
        liftM (spec.query t) >>= fun answer => capCompOpt weight (limit - weight t)
          (next answer)
      else pure none := rfl

variable {S : Type}

/-- A handler whose state reports the weighted cost, query by query. -/
@[expose] def ReportsCost (impl : QueryImpl spec (StateT S ProbComp)) (weight : ι → Nat)
    (cost : S → Nat) : Prop :=
  ∀ (t : ι) (state : S), ∀ z ∈ support ((impl t).run state), cost z.2 = cost state + weight t

/-- The cost only grows along a run. -/
theorem cost_run_ge (impl : QueryImpl spec (StateT S ProbComp)) (weight : ι → Nat)
    (cost : S → Nat) (hcost : ReportsCost impl weight cost) :
    ∀ (oa : OracleComp spec α) (state : S),
      ∀ z ∈ support ((simulateQ impl oa).run state), cost state ≤ cost z.2 := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure value =>
    intro state z hz
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  | query_bind t next ih =>
    intro state z hz
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨step, hstep, hrest⟩ := hz
    have := ih step.1 step.2 z hrest
    have hstepCost := hcost t state step hstep
    omega

/-- On every possible capped run, whether it returns `some` or stops with `none`, the final
reported cost is at most the initial cost plus `limit`. -/
theorem cost_capCompOpt_le (impl : QueryImpl spec (StateT S ProbComp)) (weight : ι → Nat)
    (cost : S → Nat) (hcost : ReportsCost impl weight cost) :
    ∀ (oa : OracleComp spec α) (limit : Nat) (state : S),
      ∀ z ∈ support ((simulateQ impl (capCompOpt weight limit oa)).run state),
        cost z.2 ≤ cost state + limit := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure value =>
    intro limit state z hz
    rw [capCompOpt_pure, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    rw [hz]
    dsimp only
    omega
  | query_bind t next ih =>
    intro limit state z hz
    rw [capCompOpt_query_bind] at hz
    split_ifs at hz with hweight
    · rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨step, hstep, hrest⟩ := hz
      have := ih step.1 (limit - weight t) step.2 z hrest
      have hstepCost := hcost t state step hstep
      omega
    · rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      dsimp only
      omega

/-- If every possible uncapped run adds at most `limit` to the reported cost, the capped run
never stops early: the joint distribution of its result and final state is that of the uncapped
run, with each result wrapped in `some`. -/
theorem evalDist_capCompOpt (impl : QueryImpl spec (StateT S ProbComp)) (weight : ι → Nat)
    (cost : S → Nat) (hcost : ReportsCost impl weight cost) :
    ∀ (oa : OracleComp spec α) (limit : Nat) (state : S),
      (∀ z ∈ support ((simulateQ impl oa).run state), cost z.2 ≤ cost state + limit) →
        (simulateQ impl (capCompOpt weight limit oa)).run state =ᵈ
          ((fun z => (some z.1, z.2)) <$> (simulateQ impl oa).run state) := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure value =>
    intro limit state _
    rw [capCompOpt_pure, simulateQ_pure, simulateQ_pure, StateT.run_pure, StateT.run_pure,
      map_pure]
  | query_bind t next ih =>
    intro limit state hbound
    rw [capCompOpt_query_bind]
    split_ifs with hweight
    · simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
      refine OracleComp.EvalDistEq.bind_congr_of_support _ ?_
      intro step hstep
      refine ih step.1 (limit - weight t) step.2 fun z hz => ?_
      have hwhole : z ∈ support ((simulateQ impl (liftM (spec.query t) >>= next)).run state) := by
        rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff]
        exact ⟨step, hstep, hz⟩
      have := hbound z hwhole
      have hstepCost := hcost t state step hstep
      omega
    · exfalso
      obtain ⟨step, hstep⟩ := OracleComp.support_nonempty ((impl t).run state)
      obtain ⟨z, hz⟩ := OracleComp.support_nonempty ((simulateQ impl (next step.1)).run step.2)
      have hwhole : z ∈ support ((simulateQ impl (liftM (spec.query t) >>= next)).run state) := by
        rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff]
        exact ⟨step, hstep, hz⟩
      have h1 := hbound z hwhole
      have h2 := cost_run_ge impl weight cost hcost (next step.1) step.2 z hz
      have h3 := hcost t state step hstep
      omega

/-- If the capped run can return `some value` with final state `final`, the uncapped run can
return `value` with final state `final`. -/
theorem mem_support_of_capCompOpt_some (impl : QueryImpl spec (StateT S ProbComp))
    (weight : ι → Nat) :
    ∀ (oa : OracleComp spec α) (limit : Nat) (state : S) (value : α) (final : S),
      (some value, final) ∈ support ((simulateQ impl (capCompOpt weight limit oa)).run state) →
        (value, final) ∈ support ((simulateQ impl oa).run state) := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure value =>
    intro limit state v final hz
    rw [capCompOpt_pure, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff]
    cases hz
    rfl
  | query_bind t next ih =>
    intro limit state v final hz
    rw [capCompOpt_query_bind] at hz
    split_ifs at hz with hweight
    · rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨step, hstep, hrest⟩ := hz
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff]
      exact ⟨step, hstep, ih step.1 (limit - weight t) step.2 v final hrest⟩
    · rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      cases hz

/-- If every query satisfying `p` has positive weight, the capped computation makes at most
`limit` queries satisfying `p` on every path, since each of them uses at least one unit of the
budget. No hypothesis on `oa` is needed. -/
theorem isQueryBoundP_capCompOpt (weight : ι → Nat) (p : ι → Prop) [DecidablePred p]
    (positive : ∀ t, p t → 0 < weight t) :
    ∀ (oa : OracleComp spec α) (limit : Nat),
      IsQueryBoundP (capCompOpt weight limit oa) p limit := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure value =>
    intro limit
    rw [capCompOpt_pure]
    exact isQueryBoundP_pure p _ _
  | query_bind t next ih =>
    intro limit
    rw [capCompOpt_query_bind]
    split_ifs with affordable
    · rw [isQueryBoundP_query_bind_iff]
      refine ⟨?_, fun answer => ?_⟩
      · by_cases selected : p t
        · exact Or.inr (by have := positive t selected; omega)
        · exact Or.inl selected
      · apply (ih answer (limit - weight t)).mono
        split_ifs with selected
        · have := positive t selected
          omega
        · exact Nat.sub_le _ _
    · exact isQueryBoundP_pure p _ _

/-- If the computation starts with a query of weight `1` that does not satisfy `p`, and every
query satisfying `p` has positive weight, the capped computation makes at most `limit - 1` queries
satisfying `p`: the first query uses one unit of the budget. For `limit = 0` the first query does
not fit, the capped computation returns `none`, and the bound `0 - 1 = 0` in `ℕ` holds. -/
theorem isQueryBoundP_capCompOpt_after_unprotected_unit_query
    (weight : ι → Nat) (p : ι → Prop) [DecidablePred p]
    (positive : ∀ t, p t → 0 < weight t) (first : ι)
    (firstWeight : weight first = 1) (unselected : ¬ p first)
    (next : spec.Range first → OracleComp spec α) (limit : Nat) :
    IsQueryBoundP (capCompOpt weight limit (liftM (spec.query first) >>= next)) p
      (limit - 1) := by
  rw [capCompOpt_query_bind]
  split_ifs with affordable
  · rw [isQueryBoundP_query_bind_iff]
    refine ⟨Or.inl unselected, fun answer => ?_⟩
    simpa [unselected, firstWeight] using
      isQueryBoundP_capCompOpt weight p positive (next answer) (limit - weight first)
  · exact isQueryBoundP_pure p _ _

/-- An event on the result and the final state, counted only where the capped run returns
`some`, is at most as likely under the capped run as under the uncapped run. A capped run that
returns `none` does not count. No hypothesis on the handler, its cost or the program is needed. -/
theorem prEvent_run_capCompOpt_some_le {State : Type}
    (impl : QueryImpl spec (StateT State ProbComp)) (weight : ι → Nat)
    (event : α × State → Prop) :
    ∀ (oa : OracleComp spec α) (limit : Nat) (initial : State),
      Pr{let z ← (simulateQ impl (capCompOpt weight limit oa)).run initial}[
        z.1.elim False (fun value => event (value, z.2))] ≤
      Pr{let z ← (simulateQ impl oa).run initial}[event z] := by
  classical
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure value =>
    intro limit initial
    simp [capCompOpt_pure, simulateQ_pure, StateT.run_pure]
  | query_bind t next ih =>
    intro limit initial
    rw [capCompOpt_query_bind]
    split_ifs with affordable
    · simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      exact prEvent_bind_mono_of_forall_le _ _ _ _ _
        (fun step => ih step.1 (limit - weight t) step.2)
    · simp [simulateQ_pure, StateT.run_pure]

/-- Let a handler answer each query `i` by one query `indexMap i` to `target`, with the answer
mapped by `replyMap i`. If `targetWeight (indexMap i) = sourceWeight i` for every `i`, the handler
commutes with the cap: running the capped computation with the handler is capping the handled
computation under the target weights. Both stop at the same query. Neither the index map nor the
reply map needs an inverse. -/
theorem simulateQ_capCompOpt_single_query {κ : Type} {target : OracleSpec κ}
    (sourceWeight : ι → Nat) (targetWeight : κ → Nat) (indexMap : ι → κ)
    (replyMap : ∀ i, target.Range (indexMap i) → spec.Range i)
    (compatible : ∀ i, targetWeight (indexMap i) = sourceWeight i)
    (oa : OracleComp spec α) (limit : Nat) :
    simulateQ
        ⟨fun i => replyMap i <$>
          (liftM (target.query (indexMap i)) : OracleComp target (target.Range (indexMap i)))⟩
        (capCompOpt sourceWeight limit oa) =
      capCompOpt targetWeight limit
        (simulateQ
          ⟨fun i => replyMap i <$>
            (liftM (target.query (indexMap i)) : OracleComp target (target.Range (indexMap i)))⟩
          oa) := by
  let impl : QueryImpl spec (OracleComp target) :=
    ⟨fun i => replyMap i <$>
      (liftM (target.query (indexMap i)) : OracleComp target (target.Range (indexMap i)))⟩
  change simulateQ impl (capCompOpt sourceWeight limit oa) =
    capCompOpt targetWeight limit (simulateQ impl oa)
  induction oa using OracleComp.inductionOn generalizing limit with
  | pure value => simp [capCompOpt_pure]
  | query_bind i next ih =>
    by_cases affordable : sourceWeight i ≤ limit <;>
      simp [capCompOpt_query_bind, impl, compatible, affordable, bind_map_left, ih]

end OracleComp.WeightedCap
