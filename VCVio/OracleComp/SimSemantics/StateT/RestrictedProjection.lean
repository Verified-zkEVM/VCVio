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
handlers in `StateT σ m` and `StateT τ m`, where `m` is a monad with a lawful measure semantics,
such as `ProbComp`. Suppose that, for every query `t` satisfying `P` and every state satisfying
an invariant `I`, the query of `source` preserves `I`, and its answer and projected final state
have the distribution of the query of `target` from the projected state. Then the run of `p`
under `source`, with the final state projected, has the same distribution as the run of `p` under
`target` from the projected initial state. The result covers both the output of `p` and the
final state.

`OracleComp.evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq` in
`VCVio/OracleComp/SimSemantics/StateT/StateProjection.lean` is the version that checks every
query from every state.
-/

public section

universe v

open OracleSpec

namespace OracleComp

/-- Suppose that every query of `p` satisfies `P` (`queries`). Suppose that, on states satisfying
`I`, every query `t` of `source` with `P t` preserves `I` (`preserves`). Suppose also that such a
query, with its final state projected by `proj`, has the distribution of the query of `target`
from the projected state (`same`). Then the run of `p` under `source` from a state satisfying `I`,
with the final state projected, has the distribution of the run of `p` under `target` from the
projected state. The handlers take values in any monad `m` with a lawful measure semantics, such
as `ProbComp` or `OracleComp spec'` with answer measures.

The case `m = OracleComp spec'` is evalDistEq_map_run_simulateQ_of_inv_dis in Google DeepMind's
code-verification repository at `808b4b7` (`Computational/Proofs/GameHop/StateSim.lean`). Its
hypothesis that `p` makes no query in `dis` is `AllQueriesSatisfy p (¬ dis ·)` here, by
`OracleComp.isQueryBoundP_zero_iff` and double negation. -/
theorem AllQueriesSatisfy.evalDist_map_run
    {ι σ τ α : Type} {spec : OracleSpec ι} {P : ι → Prop}
    {m : Type → Type v} [Monad m] [LawfulMonad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    [MonadAttach m] [WeaklyLawfulMonadAttach m]
    {p : OracleComp spec α} (queries : AllQueriesSatisfy p P)
    (source : QueryImpl spec (StateT σ m)) (target : QueryImpl spec (StateT τ m))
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
    let : MeasurableSpace (spec.Range t × σ) := ⊤
    have congr :
        ((source t).run s >>= fun z => Prod.map id proj <$> (simulateQ source (k z.1)).run z.2) =ᵈ
          ((source t).run s >>= fun z => (simulateQ target (k z.1)).run (proj z.2)) := by
      let : MeasurableSpace (α × τ) := ⊤
      exact EvalDistEq.of_evalDist_eq (evalDist_bind_congr_ae _ _ _ Measurable.of_discrete
        Measurable.of_discrete (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete
          fun z hz => (ih z.1 (next z.1) z.2 (preserves t allowed s initial z hz)).evalDist_eq))
    refine congr.trans ?_
    have eq := (same t allowed s initial).bind_left
      (fun z => (simulateQ target (k z.1)).run z.2)
    simpa only [bind_map_left, Prod.map, id_eq] using eq

end OracleComp
