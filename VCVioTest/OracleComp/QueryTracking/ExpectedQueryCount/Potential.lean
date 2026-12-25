/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import VCVio.OracleComp.QueryTracking.ExpectedQueryCount.Potential
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Checks for the potential raised by a constant per charged query

Checks of `OracleComp.lintegral_run_le_add_mul_of_isQueryBoundP`
(`VCVio/OracleComp/QueryTracking/ExpectedQueryCount/Potential.lean`).

* **A coin with a sticky flag.** Each query raises the expected value of the flag by `1 / 2`. The
  bound `n / 2` is attained at one query, so the raise `δ` cannot be lowered.
* **A counter with a threshold.** A step adds `1` to the state below a threshold `N` and `2` from
  `N` on. With the invariant `s + n ≤ N` on the state and the remaining budget, the raise is
  `δ = 1`. One step from `N` adds `2`, so the invariant cannot be dropped.
* **No charged query.** At `n = 0` the raise `δ = ⊤` is allowed and the bound is the initial
  potential, since `0 * ⊤ = 0`.
-/

public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace VCVioTest.ExpectedQueryCountPotential

/-! ## A coin with a sticky flag

These checks fail if the bound gains a hypothesis that the coin does not satisfy, or if it states
a larger bound than `V s + n * δ`: `lintegral_flagValue_coin_le` then no longer gives `n / 2`. The
last example shows that `n / 2` is attained at one query. -/

/-- A coin oracle: each query draws a uniform `Bool`, returns it, and sets the flag if it is
`true`. -/
def coinImpl : QueryImpl (Unit →ₒ Bool) (StateT Bool ProbComp) where
  toFun _ := StateT.mk fun s => (fun b => (b, s || b)) <$> ($ᵗ Bool)

/-- The potential: `1` once the flag is set, `0` before. -/
noncomputable def flagValue (s : Bool) : ℝ≥0∞ := if s then 1 else 0

/-- From an unset flag, one query sets it with probability `1 / 2`. -/
theorem lintegral_coin_step_false :
    ∫⁻ r, r ∂𝒟[(fun z => flagValue z.2) <$> (coinImpl ()).run false] = 2⁻¹ := by
  let _ : MeasurableSpace Bool := ⊤
  rw [show (coinImpl ()).run false = (fun b => (b, b)) <$> ($ᵗ Bool) from rfl,
    Functor.map_map, lintegral_id_evalDist_map, lintegral_fintype]
  simp [flagValue, SampleableType.evalDist_uniformSample_singleton]

/-- One query raises the expected flag value by at most `1 / 2`. -/
theorem lintegral_coin_step_le (t : Unit) (s : Bool) :
    ∫⁻ r, r ∂𝒟[(fun z => flagValue z.2) <$> (coinImpl t).run s] ≤ flagValue s + 2⁻¹ := by
  cases t
  cases s with
  | false =>
    rw [lintegral_coin_step_false]
    simp [flagValue]
  | true =>
    refine (lintegral_id_evalDist_map_le_of_le _ fun z => ?_).trans
      (le_self_add : flagValue true ≤ flagValue true + 2⁻¹)
    unfold flagValue
    split_ifs <;> simp_all

/-- A computation making at most `n` queries sets the flag with expected value at most
`flagValue s + n / 2`. -/
theorem lintegral_flagValue_coin_le {α : Type} (oa : OracleComp (Unit →ₒ Bool) α) (n : ℕ)
    (hq : oa.IsQueryBoundP (fun _ => True) n) (s : Bool) :
    ∫⁻ r, r ∂𝒟[(fun z => flagValue z.2) <$> (simulateQ coinImpl oa).run s] ≤
      flagValue s + n * 2⁻¹ :=
  lintegral_run_le_add_mul_of_isQueryBoundP coinImpl (fun _ => True) (fun _ _ => True) flagValue
    2⁻¹ (fun t _ s _ _ => ⟨fun _ _ => trivial, lintegral_coin_step_le t s⟩)
    (fun _ _ _ h _ => absurd trivial h) oa n hq s trivial

/-- At one query from an unset flag, the expected flag value equals the bound
`flagValue false + 1 * 2⁻¹` of `lintegral_flagValue_coin_le`. -/
example : ∫⁻ r, r ∂𝒟[(fun z => flagValue z.2) <$> (simulateQ coinImpl
      (liftM ((Unit →ₒ Bool).query ()) : OracleComp (Unit →ₒ Bool) Bool)).run false] =
    flagValue false + ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ := by
  rw [simulateQ_spec_query, lintegral_coin_step_false]
  simp [flagValue]

/-! ## A counter with a threshold

The invariant indexed by the remaining budget is needed: these checks fail if the bound drops
the invariant from the charged-step hypothesis, since the step from `N` raises the potential by
`2`. -/

/-- A counter: each query adds `1` to the state below `N` and `2` from `N` on. -/
def counterImpl (N : ℕ) : QueryImpl (Unit →ₒ Unit) (StateT ℕ ProbComp) where
  toFun _ := StateT.mk fun s => pure ((), if s < N then s + 1 else s + 2)

/-- From a state `s` with `s + n ≤ N`, at most `n` queries raise the expected counter to at most
`s + n`. -/
theorem lintegral_counter_le (N : ℕ) {α : Type} (oa : OracleComp (Unit →ₒ Unit) α) (n : ℕ)
    (hq : oa.IsQueryBoundP (fun _ => True) n) (s : ℕ) (hs : s + n ≤ N) :
    ∫⁻ r, r ∂𝒟[(fun z => (z.2 : ℝ≥0∞)) <$> (simulateQ (counterImpl N) oa).run s] ≤
      s + n * 1 :=
  lintegral_run_le_add_mul_of_isQueryBoundP (counterImpl N) (fun _ => True)
    (fun n s => s + n ≤ N) (fun s => (s : ℝ≥0∞)) 1
    (fun _ k s _ hk => by
      have hlt : s < N := by omega
      refine ⟨fun z hz => ?_, lintegral_id_evalDist_map_le_of_le_of_mem_support _ fun z hz => ?_⟩
      · simp only [counterImpl, StateT.run_mk, hlt, ↓reduceIte, support_pure,
          Set.mem_singleton_iff] at hz
        subst hz
        dsimp only
        omega
      · simp only [counterImpl, StateT.run_mk, hlt, ↓reduceIte, support_pure,
          Set.mem_singleton_iff] at hz
        subst hz
        simp)
    (fun _ _ _ h _ => absurd trivial h) oa n hq s hs

/-- One query from `N` raises the counter by `2`, above `N + 1 * 1`. -/
example (N : ℕ) : ∫⁻ r, r ∂𝒟[(fun z => (z.2 : ℝ≥0∞)) <$> (simulateQ (counterImpl N)
      (liftM ((Unit →ₒ Unit).query ()) : OracleComp (Unit →ₒ Unit) Unit)).run N] =
    (N : ℝ≥0∞) + 2 := by
  rw [simulateQ_spec_query]
  simp [counterImpl, lintegral_dirac]

/-! ## No charged query

This check fails if the conclusion is stated in a form that is `⊤` at `n = 0` and `δ = ⊤`. -/

/-- A computation making no charged query does not raise the expected potential when the
uncharged steps do not raise it, whatever the charged steps do. -/
example {ι σ α : Type} {spec : OracleSpec ι} (so : QueryImpl spec (StateT σ ProbComp))
    (charged : spec.Domain → Prop) [DecidablePred charged] (V : σ → ℝ≥0∞)
    (hfree : ∀ (t : spec.Domain) (s : σ), ¬ charged t →
      ∫⁻ r, r ∂𝒟[(fun z => V z.2) <$> (so t).run s] ≤ V s)
    (oa : OracleComp spec α) (hq : oa.IsQueryBoundP charged 0) (s : σ) :
    ∫⁻ r, r ∂𝒟[(fun z => V z.2) <$> (simulateQ so oa).run s] ≤ V s := by
  simpa using lintegral_run_le_add_mul_of_isQueryBoundP so charged (fun _ _ => True) V ⊤
    (fun _ _ _ _ _ => ⟨fun _ _ => trivial, by simp⟩)
    (fun t _ s ht _ => ⟨fun _ _ => trivial, hfree t s ht⟩) oa 0 hq s trivial

end VCVioTest.ExpectedQueryCountPotential
