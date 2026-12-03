/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import VCVio.OracleComp.SimSemantics.StateT.StateProjection
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import VCVio.OracleComp.EvalDist.Measure

/-!
# Projecting the state of an adaptive oracle computation

This file proves `OracleComp.AllQueriesSatisfy.evalDist_map_run`, a state-projection theorem
that checks only the queries a computation can make. Let `p` be an oracle computation whose
queries all satisfy `P` (`OracleComp.AllQueriesSatisfy p P`), and let `source` and `target` be
handlers in `StateT σ ProbComp` and `StateT τ ProbComp`. Suppose that, for every query `t`
satisfying `P` and every state satisfying an invariant `I`, the query of `source` preserves `I`,
and its answer and projected final state have the distribution of the query of `target` from the
projected state. Then the run of `p` under `source`, with the final state projected, has the same
distribution as the run of `p` under `target` from the projected initial state. The result
covers both the output of `p` and the final state.

`OracleComp.evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq` in
`VCVio/OracleComp/SimSemantics/StateT/StateProjection.lean` is the version that checks every
query from every state.
-/

public section

open OracleSpec

namespace OracleComp

/-- If every query of `p` satisfies `P`, and on states satisfying `I` every query `t` with `P t`
of `source` preserves `I` and, after projecting the final state with `proj`, has the
distribution of the query of `target` from the projected state, then the run of `p` under
`source` from a state satisfying `I`, with the final state projected, has the distribution of the
run of `p` under `target` from the projected state. -/
theorem AllQueriesSatisfy.evalDist_map_run
    {ι σ τ α : Type} {spec : OracleSpec ι} {P : ι → Prop}
    {p : OracleComp spec α} (queries : AllQueriesSatisfy p P)
    (source : QueryImpl spec (StateT σ ProbComp)) (target : QueryImpl spec (StateT τ ProbComp))
    (proj : σ → τ) (I : σ → Prop)
    (preserves : ∀ t, P t → ∀ s, I s → ∀ z ∈ support ((source t).run s), I z.2)
    (same : ∀ t, P t → ∀ s, I s →
      (Prod.map id proj <$> (source t).run s) =ᵈ (target t).run (proj s))
    (s : σ) (initial : I s) :
    (Prod.map id proj <$> (simulateQ source p).run s) =ᵈ (simulateQ target p).run (proj s) := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t k ih =>
    obtain ⟨allowed, next⟩ := (allQueriesSatisfy_query_bind_iff t k P).mp queries
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    refine (OracleComp.EvalDistEq.bind_congr_of_support ((source t).run s) (fun z hz =>
      ih z.1 (next z.1) z.2 (preserves t allowed s initial z hz))).trans ?_
    have eq := (same t allowed s initial).bind_left
      (fun z => (simulateQ target (k z.1)).run z.2)
    simpa only [bind_map_left, Prod.map, id_eq] using eq

end OracleComp
