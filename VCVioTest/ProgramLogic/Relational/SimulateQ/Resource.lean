/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import VCVio.ProgramLogic.Relational.SimulateQ.Resource
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Checks for the bad-event bound on a set of states

Checks of `QueryImpl.withBadEntry` (`VCVio/OracleComp/SimSemantics/StateT/Basic.lean`) and of
`OracleComp.ProgramLogic.Relational.prEvent_bad_simulateQ_run_le_expectedQuerySlack_withBadEntry`
(`VCVio/ProgramLogic/Relational/SimulateQ/Resource.lean`).

The handler answers each query with a uniform `Bool` and stores it as its state, and `bad` is
the set `{true}`. A step leaves `bad` with probability `1 / 2`, so `bad` is not monotone. A step
from outside `bad` enters it with probability `1 / 2`, the nonzero slack of the bound. A check
from a state in `bad` shows that the bound needs a start outside `bad`. A last check derives
DeepMind's constant-slack form with an invariant from the bound.
-/

public section

open OracleComp OracleSpec OracleComp.ProgramLogic OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace VCVioTest.ResourceBadEntry

/-- The last coin: each query draws a uniform `Bool`, returns it and stores it as the state. -/
def lastCoinImpl : QueryImpl (Unit →ₒ Bool) (StateT Bool ProbComp) where
  toFun _ := StateT.mk fun _ => (fun b => (b, b)) <$> ($ᵗ Bool)

/-! ## The flag of `QueryImpl.withBadEntry`

These checks fail if the lifted handler computes a different flag: one that reads only the new
state, or forgets a set flag. -/

/-- From a state in `bad`, the step leaves the flag unset, whatever the new state. -/
example : (lastCoinImpl.withBadEntry (· = true) ()).run (true, false) =
    (fun b => (b, b, false)) <$> ($ᵗ Bool) := by
  simp [lastCoinImpl, Functor.map_map]

/-- From a state outside `bad`, the flag records whether the step enters `bad`. -/
example : (lastCoinImpl.withBadEntry (· = true) ()).run (false, false) =
    (fun b => (b, b, b)) <$> ($ᵗ Bool) := by
  simp [lastCoinImpl, Functor.map_map]

/-- A set flag stays set. -/
example : (lastCoinImpl.withBadEntry (· = true) ()).run (false, true) =
    (fun b => (b, b, true)) <$> ($ᵗ Bool) := by
  simp [lastCoinImpl, Functor.map_map]

/-! ## A witness for the hypotheses

These checks fail if the bound gains a hypothesis that a non-monotone `bad` or a nonzero slack
violates, or if it states a larger bound than `expectedQuerySlack`: `prEvent_lastCoin_le` then no
longer gives `q / 2`. The last example shows that `q / 2` is attained at one query. -/

/-- Every step ends in `bad` with probability `1 / 2`. -/
theorem prEvent_lastCoin_step (t : Unit) (s : Bool) :
    Pr{let z ← (lastCoinImpl t).run s}[z.2 = true] = 2⁻¹ := by
  rw [show (lastCoinImpl t).run s = (fun b => (b, b)) <$> ($ᵗ Bool) from rfl, prEvent_map]
  simpa using SampleableType.prEvent_uniformSample_eq_singleton true

/-- `bad` is not monotone: a step from `true` can store `false`. -/
example : ((false, false) : Bool × Bool) ∈ support ((lastCoinImpl ()).run true) := by
  simp [lastCoinImpl]

/-- A computation making at most `q` queries ends with the last coin `true` with probability at
most `q / 2`. -/
theorem prEvent_lastCoin_le {α : Type} (oa : OracleComp (Unit →ₒ Bool) α) (q : ℕ)
    (hq : oa.IsQueryBoundP (fun _ => True) q) :
    Pr{let z ← (simulateQ lastCoinImpl oa).run false}[z.2 = true] ≤ q * 2⁻¹ := by
  refine (prEvent_bad_simulateQ_run_le_expectedQuerySlack_withBadEntry lastCoinImpl (· = true)
    (fun _ => True) (fun _ => 1) 2⁻¹
    (fun t s _ _ => (prEvent_lastCoin_step t s).trans_le (by simp))
    (fun _ _ h _ => absurd trivial h) oa hq false (by simp)).trans ?_
  simpa using expectedQuerySlack_const_le_queryBudget_mul (lastCoinImpl.withBadEntry (· = true))
    (fun _ => True) 2⁻¹ oa hq (false, false)

/-- At one query the probability equals the bound `1 * 2⁻¹` of `prEvent_lastCoin_le`. -/
example : Pr{let z ← (simulateQ lastCoinImpl
      (liftM ((Unit →ₒ Bool).query ()) : OracleComp (Unit →ₒ Bool) Bool)).run false}[z.2 = true] =
    ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ := by
  rw [simulateQ_spec_query, prEvent_lastCoin_step, Nat.cast_one, one_mul]

/-! ## A start in `bad`

The bound needs the hypothesis that the run starts outside `bad`: without it, the example below is
a counterexample. -/

/-- From a state in `bad`, a run without queries ends in `bad` with probability `1`, while the
slack is `0`. -/
example (q : ℕ) :
    ¬ Pr{let z ← (simulateQ lastCoinImpl (pure ())).run true}[z.2 = true] ≤
      expectedQuerySlack (lastCoinImpl.withBadEntry (· = true)) (fun _ => True)
        (fun _ => 1 * 2⁻¹) (pure () : OracleComp (Unit →ₒ Bool) Unit) q (true, false) := by
  simp

/-! ## The constant-slack case with an invariant

The docstring of the bound names DeepMind's form with an invariant `I` that does not depend on
the budget as its constant-slack case for the set `fun s => bad s ∨ ¬ I s`. This check fails if
the bound needs a hypothesis that DeepMind's form does not provide. It assumes no monotonicity of
`bad`. -/

example {ι σ α : Type} {spec : OracleSpec ι} (impl : QueryImpl spec (StateT σ ProbComp))
    (charged : ι → Prop) [DecidablePred charged] (bad I : σ → Prop) [DecidablePred bad]
    (δ : ℝ≥0∞)
    (hcharged : ∀ t s, charged t → ¬ bad s → I s →
      (∀ z ∈ support ((impl t).run s), ¬ bad z.2 → I z.2) ∧
        Pr{let z ← (impl t).run s}[bad z.2] ≤ δ)
    (hfree : ∀ t s, ¬ charged t → ¬ bad s → I s →
      (∀ z ∈ support ((impl t).run s), ¬ bad z.2 → I z.2) ∧
        Pr{let z ← (impl t).run s}[bad z.2] = 0)
    (oa : OracleComp spec α) (q : ℕ) (hq : oa.IsQueryBoundP charged q) (s₀ : σ)
    (hb₀ : ¬ bad s₀) (hI₀ : I s₀) :
    Pr{let z ← (simulateQ impl oa).run s₀}[bad z.2] ≤ q * δ := by
  classical
  -- From a state outside `bad` in `I`, a step ends in `bad ∨ ¬ I` exactly when it ends in `bad`.
  have hcongr : ∀ t s, ¬ bad s → I s →
      (∀ z ∈ support ((impl t).run s), ¬ bad z.2 → I z.2) →
      Pr{let z ← (impl t).run s}[bad z.2 ∨ ¬ I z.2] = Pr{let z ← (impl t).run s}[bad z.2] :=
    fun t s _ _ hpres => prEvent_congr_of_support _ _ _ fun z hz => by
      by_cases hb : bad z.2
      · simp [hb]
      · simp [hb, hpres z hz hb]
  refine (prEvent_mono_of_support _ _ _ fun z _ hz => Or.inl hz).trans
    ((prEvent_bad_simulateQ_run_le_expectedQuerySlack_withBadEntry impl (fun s => bad s ∨ ¬ I s)
      charged (fun _ => 1) δ (fun t s ht hs => ?_) (fun t s ht hs => ?_) oa hq s₀
      (by simp [hb₀, hI₀])).trans ?_)
  · obtain ⟨hbs, hIs⟩ := not_or.mp hs
    obtain ⟨hpres, hpr⟩ := hcharged t s ht hbs (not_not.mp hIs)
    rw [hcongr t s hbs (not_not.mp hIs) hpres, one_mul]
    exact hpr
  · obtain ⟨hbs, hIs⟩ := not_or.mp hs
    obtain ⟨hpres, hpr⟩ := hfree t s ht hbs (not_not.mp hIs)
    rw [hcongr t s hbs (not_not.mp hIs) hpres, hpr]
  · simpa using expectedQuerySlack_const_le_queryBudget_mul
      (impl.withBadEntry fun s => bad s ∨ ¬ I s) charged δ oa hq (s₀, false)

end VCVioTest.ResourceBadEntry
