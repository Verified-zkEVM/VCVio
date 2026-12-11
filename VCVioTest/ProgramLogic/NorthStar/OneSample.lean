/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Tactics
public import VCVio.OracleComp.Constructions.UniformFinMeasure

/-!
# North star, tier 2: one sample

Facts about a single uniform draw: the mass of one outcome, a fair coin, total mass, and a
uniform draw pushed through a bijection (a one-time pad).

| | `pvcgen` alone | with a hint | gap |
|---|---|---|---|
| One sample | 12 | 0 | 0 |

An event of one draw is an expectation, which `pvcgen` evaluates as the finite average of the
draw (`wp_query_uniform`, `wp_uniformFin`, `OracleComp.Lower.wp_uniformSample_eq_tsum`), and the
finish counts the singleton filters and evaluates a filter of the outputs `{true, false}` of a
`Bool` draw. In a one-time pad, the average over `k` of an event of `m ^^^ k` is the average over
`k` of the same event of `k`: the finish reindexes the sum along the bijection `k ↦ m ^^^ k`,
which it finds in the body (`reindexTsum`).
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

/-- An event read off an `Option`. The default simp set counts the draw as
`{x ∈ {true, false} | …}.card`, a filter that the finish must evaluate element by element. -/
example : (2⁻¹ : ℝ≥0∞) ≤
    Pr{let b ← $ᵗ Bool}[(if b = false then none else some ()).elim False fun _ => True] := by
  pvcgen

example {α : Type} (oa : ProbComp α) : Pr{let _ ← oa}[True] = 1 := by
  pvcgen

/-! ## The mass of one outcome -/

example {α : Type} [SampleableType α] [Fintype α] (a : α) :
    Pr{let x ← $ᵗ α}[x = a] = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  pvcgen

example : Pr{let b ← $ᵗ Bool}[b = true] = 2⁻¹ := by
  pvcgen

example : Pr{let b ← $ᵗ Bool}[b = true] ≤ 2⁻¹ := by
  pvcgen

example (n : ℕ) (j : Fin (n + 1)) : Pr{let i ← $[0..n]}[i = j] = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  pvcgen

example {ι : Type} {spec : OracleSpec ι} [spec.UniformAnswerMeasure] (t : ι)
    [Fintype (spec t)] [DecidableEq (spec t)] (u : spec t) :
    Pr{let v ← (query t : OracleComp spec _)}[v = u] = (Fintype.card (spec t) : ℝ≥0∞)⁻¹ := by
  pvcgen

example {α : Type} [SampleableType α] [Fintype α] [DecidableEq α] (a : α) :
    Pr{let x ← $ᵗ α}[x ≠ a] = 1 - (Fintype.card α : ℝ≥0∞)⁻¹ := by
  pvcgen

/-! ## A one-time pad

`m ^^^ k` is uniform when `k` is, because `k ↦ m ^^^ k` is a bijection. -/

example (n : ℕ) (m c : BitVec n) :
    Pr{let k ← $ᵗ BitVec n}[m ^^^ k = c] = (2 ^ n : ℝ≥0∞)⁻¹ := by
  pvcgen

/- The pad stated as an equality in distribution. gap(rvcgen, 2026-12-02): `rvcgen using (m ^^^ ·)`
stops at `⟪(m ^^^ ·) <$> $ᵗ BitVec n ~ $ᵗ BitVec n | EqRel _⟫`: the bijection coupling
`relTriple_uniformSample_bij` needs a draw on each side, and the `map` on the left is not moved
into the postcondition first. Missing: a relational rule for `f <$> oa` against `ob`. -/
example (n : ℕ) (m : BitVec n) :
    ((m ^^^ ·) <$> ($ᵗ BitVec n : ProbComp _)) =ᵈ ($ᵗ BitVec n : ProbComp _) := by
  fail_if_success (rvcgen using (m ^^^ ·); done)
  pvcgen

end VCVioTest.ProgramLogic.NorthStar.OneSample
