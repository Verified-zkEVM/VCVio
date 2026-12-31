/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import VCVio.OracleComp.QueryTracking.ExpectedQueryCount

/-!
# A potential raised by a constant per charged query

`OracleComp.lintegral_run_le_add_mul_of_isQueryBoundP` bounds the expected final value of a
potential `V` on the state of a stateful implementation `so : QueryImpl spec (StateT σ m)`. Each
charged step raises the expected potential by at most `δ` and an uncharged step does not raise
it. Both conditions are assumed on states that satisfy an invariant `I n`, indexed by the
remaining budget `n` of charged queries. A computation making at most `n` charged queries from a
state satisfying `I n` then has expected final potential at most `V s + n * δ`. Expectations are
taken under the successful-output measure `𝒟` of `m` and written `∫⁻ r, r ∂𝒟[f <$> mx]`, as in
`VCVio/OracleComp/QueryTracking/ExpectedQueryCount.lean`. In `OracleComp spec'` with answer
measures, `OracleComp.ProgramLogic.wp_eq_lintegral_map` rewrites them as `wp`.

`OracleComp.lintegral_run_le_of_isQueryBoundP` is the bound for a potential that itself depends
on the remaining budget, without an invariant.

## Main statements

* `OracleComp.lintegral_run_le_add_mul_of_isQueryBoundP`: the expected final potential is at most
  its initial value plus `δ` per charged query of the budget.
-/

public section

open MeasureTheory OracleSpec
open scoped ENNReal

universe v

namespace OracleComp

variable {ι : Type} {spec : OracleSpec ι} {α σ : Type} {m : Type → Type v} [Monad m]
  [EvalDistSemantics m] [LawfulMonad m] [LawfulEvalDistSemantics m] [MonadAttach m]
  [WeaklyLawfulMonadAttach m]

variable (so : QueryImpl spec (StateT σ m)) (charged : spec.Domain → Prop)
  [DecidablePred charged]

/-- **A potential raised by at most `δ` per charged query.** Let `I n` be an invariant on the
state, indexed by a remaining budget `n` of charged queries, and `V` a potential on the state.
Suppose that a charged step from a state in `I (n + 1)` leads to states in `I n` and raises the
expected value of `V` by at most `δ`. Suppose also that an uncharged step from a state in `I n`
leads to states in `I n` and does not raise the expected value of `V`. Then a computation making
at most `n` charged queries, run from a state `s` in `I n`, has expected final potential at most
`V s + n * δ`.

The statement adapts wp_simulateQ_pot_le in Google DeepMind's code-verification repository at
`808b4b7` (`Computational/Proofs/GameHop/Fel.lean`). DeepMind states it for `ProbComp` handlers
with `wp`. Here the handler's monad `m` is any lawful monad with a measure semantics and a
`MonadAttach` instance that gives its support. The expectations are written
`∫⁻ r, r ∂𝒟[f <$> mx]`, which `OracleComp.ProgramLogic.wp_eq_lintegral_map` identifies with
`wp` in `OracleComp spec'`. -/
theorem lintegral_run_le_add_mul_of_isQueryBoundP (I : ℕ → σ → Prop) (V : σ → ℝ≥0∞) (δ : ℝ≥0∞)
    (hcharged : ∀ (t : spec.Domain) (n : ℕ) (s : σ), charged t → I (n + 1) s →
      (∀ z ∈ support ((so t).run s), I n z.2) ∧
        ∫⁻ r, r ∂𝒟[(fun z => V z.2) <$> (so t).run s] ≤ V s + δ)
    (hfree : ∀ (t : spec.Domain) (n : ℕ) (s : σ), ¬ charged t → I n s →
      (∀ z ∈ support ((so t).run s), I n z.2) ∧
        ∫⁻ r, r ∂𝒟[(fun z => V z.2) <$> (so t).run s] ≤ V s)
    (oa : OracleComp spec α) (n : ℕ) (hq : oa.IsQueryBoundP charged n) (s : σ) (hs : I n s) :
    ∫⁻ r, r ∂𝒟[(fun z => V z.2) <$> (simulateQ so oa).run s] ≤ V s + n * δ := by
  induction oa using OracleComp.inductionOn generalizing s n with
  | pure x => simp
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, lintegral_id_evalDist_map_bind]
    -- After a step that keeps `I j`, the rest of the run adds at most `j * δ`.
    have hrest (j : ℕ) (hj : ∀ u, (k u).IsQueryBoundP charged j)
        (hI : ∀ z ∈ support ((so t).run s), I j z.2) :=
      (lintegral_id_evalDist_map_mono_of_mem_support _ fun z hz =>
        ih z.1 j (hj z.1) z.2 (hI z hz)).trans
        ((lintegral_id_evalDist_map_add _ _ _).trans_le
          (add_le_add_right (lintegral_id_evalDist_map_le_of_le _ fun _ => le_rfl) _))
    by_cases ht : charged t
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.mpr (hq.1.resolve_left (not_not_intro ht))
      obtain ⟨hI, hV⟩ := hcharged t j s ht hs
      refine (hrest j (by simpa [ht] using hq.2) hI).trans ((add_le_add_left hV _).trans_eq ?_)
      push_cast
      ring
    · obtain ⟨hI, hV⟩ := hfree t n s ht hs
      exact (hrest n (by simpa [ht] using hq.2) hI).trans (add_le_add_left hV _)

end OracleComp
