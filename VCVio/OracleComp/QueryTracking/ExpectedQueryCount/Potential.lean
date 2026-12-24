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

The bound is a corollary of `OracleComp.lintegral_run_le_of_isQueryBoundP`, at the budgeted
potential `Φ n s = ⨅ k ≥ n, V s + k * δ` with the infimum over the budgets `k` with `I k s`.

## Main statements

* `OracleComp.lintegral_run_le_add_mul_of_isQueryBoundP`: the expected final potential is at most
  its initial value plus `δ` per charged query of the budget.
-/

public section

open MeasureTheory OracleSpec
open scoped ENNReal

universe v

namespace OracleComp

variable {ι : Type} {spec : OracleSpec ι} {α β σ : Type} {m : Type → Type v} [Monad m]
  [EvalDistSemantics m] [LawfulMonad m] [LawfulEvalDistSemantics m] [MonadAttach m]
  [WeaklyLawfulMonadAttach m]

/-- Two functions ordered on the support of `mx` are ordered in expectation. -/
private lemma lintegral_id_evalDist_map_mono_of_mem_support (mx : m β) {f g : β → ℝ≥0∞}
    (h : ∀ x ∈ support mx, f x ≤ g x) : ∫⁻ r, r ∂𝒟[f <$> mx] ≤ ∫⁻ r, r ∂𝒟[g <$> mx] := by
  conv_lhs => rw [← WeaklyLawfulMonadAttach.map_attach (x := mx), Functor.map_map]
  conv_rhs => rw [← WeaklyLawfulMonadAttach.map_attach (x := mx), Functor.map_map]
  exact lintegral_id_evalDist_map_mono _ fun x => h x.1 x.2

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
  -- The budgeted potential: the least bound `V s + k * δ` over the budgets `k ≥ n` with `I k s`.
  let Φ : ℕ → σ → ℝ≥0∞ := fun n s => ⨅ (k : ℕ) (_ : n ≤ k) (_ : I k s), V s + k * δ
  have hΦ_le : ∀ {n k : ℕ} {s : σ}, n ≤ k → I k s → Φ n s ≤ V s + k * δ := fun hnk hk =>
    iInf_le_of_le _ (iInf_le_of_le hnk (iInf_le_of_le hk le_rfl))
  have hV_le : ∀ (n : ℕ) (s : σ), V s ≤ Φ n s := fun _ _ =>
    le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_self_add
  have hmono : ∀ s, Monotone fun n => Φ n s := fun _ _ _ hab =>
    le_iInf fun _ => le_iInf fun hbk => le_iInf fun hk => hΦ_le (hab.trans hbk) hk
  -- One step from `s` at a budget `j ≥ n` whose invariant holds after the step.
  have hstep_of : ∀ (t : spec.Domain) (s : σ) (n j : ℕ) (c : ℝ≥0∞), n ≤ j →
      (∀ z ∈ support ((so t).run s), I j z.2) →
      ∫⁻ r, r ∂𝒟[(fun z => V z.2) <$> (so t).run s] ≤ V s + c →
      ∫⁻ r, r ∂𝒟[(fun z => Φ n z.2) <$> (so t).run s] ≤ V s + c + j * δ := by
    intro t s n j c hnj hI hV
    calc ∫⁻ r, r ∂𝒟[(fun z => Φ n z.2) <$> (so t).run s]
        ≤ ∫⁻ r, r ∂𝒟[(fun z => V z.2 + j * δ) <$> (so t).run s] :=
          lintegral_id_evalDist_map_mono_of_mem_support _ fun z hz => hΦ_le hnj (hI z hz)
      _ = ∫⁻ r, r ∂𝒟[(fun z => V z.2) <$> (so t).run s] +
            ∫⁻ r, r ∂𝒟[(fun _ => (j : ℝ≥0∞) * δ) <$> (so t).run s] :=
          lintegral_id_evalDist_map_add _ _ _
      _ ≤ V s + c + j * δ :=
          add_le_add hV (lintegral_id_evalDist_map_le_of_le _ fun _ => le_rfl)
  have hstep : ∀ (t : spec.Domain) (s : σ) (n : ℕ),
      ∫⁻ r, r ∂𝒟[(fun z => Φ n z.2) <$> (so t).run s] ≤
        Φ (n + if charged t then 1 else 0) s := by
    intro t s n
    refine le_iInf fun k => le_iInf fun hk => le_iInf fun hIk => ?_
    split_ifs at hk with ht
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      obtain ⟨hI, hV⟩ := hcharged t j s ht hIk
      refine (hstep_of t s n j δ (by omega) hI hV).trans_eq ?_
      push_cast
      ring
    · obtain ⟨hI, hV⟩ := hfree t k s ht hIk
      simpa using hstep_of t s n k 0 (by omega) hI (by simpa using hV)
  calc ∫⁻ r, r ∂𝒟[(fun z => V z.2) <$> (simulateQ so oa).run s]
      ≤ ∫⁻ r, r ∂𝒟[(fun z => Φ 0 z.2) <$> (simulateQ so oa).run s] :=
        lintegral_id_evalDist_map_mono _ fun z => hV_le 0 z.2
    _ ≤ Φ n s := lintegral_run_le_of_isQueryBoundP so charged Φ hmono hstep oa n hq s
    _ ≤ V s + n * δ := hΦ_le le_rfl hs

end OracleComp
