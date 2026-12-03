/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Tactics
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.Constructions.UniformFinMeasure

/-!
# North star, tier 2: one sample

Facts about a single uniform draw: the mass of one outcome, a fair coin, total mass, and a
uniform draw pushed through a bijection (a one-time pad).

| | `pvcgen` alone | with a hint | gap |
|---|---|---|---|
| One sample | 2 | 0 | 9 |

The fractional equalities and upper bounds share one gap. `pvcgen` rewrites
`Pr{let x ← $ᵗ α}[p x] = c` to raw `wp` and applies the `wpStepRules` entry for `$ᵗ`, which gives
`∫⁻ y, y ∂𝒟[(fun x => 𝟙⟦p x⟧) <$> $ᵗ α] = c`; neither the finish nor `simp` evaluates that
integral. A lower bound `c ≤ Pr{…}[…]` goes to core `vcgen` instead, whose exact rule gives the
average `(∑' x, 𝟙⟦p x⟧) / Nat.card α`, and closes when the arithmetic does. Missing: the averaged
form for `=` and `≤` goals too (`OracleComp.Lower.wp_uniformSample_eq_tsum`, or the closed forms
`SampleableType.prEvent_uniformSample` and `ProbComp.prEvent_uniformFin` before lowering), and
counting of singleton and bijective-image filters in the finish.
-/

public section

open OracleSpec OracleComp OracleComp.ProgramLogic ENNReal
open scoped OracleComp.ProgramLogic

namespace VCVioTest.ProgramLogic.NorthStar.OneSample

/-! ## Total mass and a lower bound -/

example {α : Type} [SampleableType α] : Pr{let _ ← $ᵗ α}[True] = 1 := by
  pvcgen

example : (2⁻¹ : ℝ≥0∞) ≤ Pr{let b ← $ᵗ Bool}[b = true] := by
  pvcgen

/- gap(pvcgen, 2026-12-02): an opaque computation is left as `Triple 1 oa fun _ => 1`. The
constant rule `ExpectationWP.Lower.wp_const_of_oracle` is a `simp` lemma, but the finish does not
reach it through the triple. Missing: closing a triple whose postcondition is the constant
precondition. -/
example {α : Type} (oa : ProbComp α) : Pr{let _ ← oa}[True] = 1 := by
  fail_if_success (pvcgen; done)
  exact prEvent_true_eq_one oa

/-! ## The mass of one outcome

gap(pvcgen, 2026-12-02), for the section: the integral form of the module docstring. -/

example {α : Type} [SampleableType α] [Fintype α] (a : α) :
    Pr{let x ← $ᵗ α}[x = a] = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  fail_if_success (pvcgen; done)
  exact SampleableType.prEvent_uniformSample_eq_singleton a

example : Pr{let b ← $ᵗ Bool}[b = true] = 2⁻¹ := by
  fail_if_success (pvcgen; done)
  simp [Finset.filter_eq']

example : Pr{let b ← $ᵗ Bool}[b = true] ≤ 2⁻¹ := by
  fail_if_success (pvcgen; done)
  simp [Finset.filter_eq']

example (n : ℕ) (j : Fin (n + 1)) : Pr{let i ← $[0..n]}[i = j] = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  fail_if_success (pvcgen; done)
  rw [ProbComp.prEvent_uniformFin]
  simp [Finset.filter_eq']

example {ι : Type} {spec : OracleSpec ι} [spec.UniformAnswerMeasure] (t : ι)
    [Fintype (spec t)] [DecidableEq (spec t)] (u : spec t) :
    Pr{let v ← (query t : OracleComp spec _)}[v = u] = (Fintype.card (spec t) : ℝ≥0∞)⁻¹ := by
  fail_if_success (pvcgen; done)
  rw [prEvent_query_eq_card_div]
  simp [Finset.filter_eq']

example {α : Type} [SampleableType α] [Fintype α] [DecidableEq α] (a : α) :
    Pr{let x ← $ᵗ α}[x ≠ a] = 1 - (Fintype.card α : ℝ≥0∞)⁻¹ := by
  fail_if_success (pvcgen; done)
  rw [prEvent_not_eq_one_sub, SampleableType.prEvent_uniformSample_eq_singleton]

/-! ## A one-time pad

`m ^^^ k` is uniform when `k` is, because `k ↦ m ^^^ k` is a bijection. -/

/- gap(pvcgen, 2026-12-02): the integral form of the module docstring; the reader's hint is the
bijection, which `SampleableType.prEvent_uniformSample_comp_of_bijective` takes. Missing: a
transport step for an event of a uniform draw along a bijection. -/
example (n : ℕ) (m c : BitVec n) :
    Pr{let k ← $ᵗ BitVec n}[m ^^^ k = c] = (2 ^ n : ℝ≥0∞)⁻¹ := by
  fail_if_success (pvcgen; done)
  rw [SampleableType.prEvent_uniformSample_comp_of_bijective (f := (m ^^^ ·))
    ⟨fun a b h => by simpa using h, fun b => ⟨m ^^^ b, by simp⟩⟩ (· = c)]
  simp [Finset.filter_eq']

/- gap(rvcgen, 2026-12-02): `pvcgen` takes no `=ᵈ` goal, and `rvcgen using (m ^^^ ·)` stops at
`⟪(m ^^^ ·) <$> $ᵗ BitVec n ~ $ᵗ BitVec n | EqRel _⟫`: the bijection coupling
`relTriple_uniformSample_bij` needs a draw on each side, and the `map` on the left is not moved
into the postcondition first. Missing: a relational rule for `f <$> oa` against `ob`. -/
example (n : ℕ) (m : BitVec n) :
    ((m ^^^ ·) <$> ($ᵗ BitVec n : ProbComp _)) =ᵈ ($ᵗ BitVec n : ProbComp _) := by
  fail_if_success (rvcgen using (m ^^^ ·); done)
  exact SampleableType.map_uniformSample_evalDistEq_of_bijective
    ⟨fun a b h => by simpa using h, fun b => ⟨m ^^^ b, by simp⟩⟩

end VCVioTest.ProgramLogic.NorthStar.OneSample
