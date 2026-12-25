/-
Copyright (c) 2026 Quang Dao, Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Devon Tuma
-/

module
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Order.CompleteLatticeIntervals

/-!
# Probabilities as a complete lattice

This file defines `Prob`, the closed interval `[0, 1]` of `ℝ≥0∞`, as the subtype
`Set.Iic (1 : ℝ≥0∞)`. It has the order of `ℝ≥0∞` and the complete lattice structure that Mathlib
gives to `Set.Iic`. `Prob` is the value type of the probability-bounded weakest preconditions
`OracleComp.Probabilistic.instWP_prob` and `ExpectationWP.Probabilistic.instWP`: there a
postcondition takes values in `[0, 1]`, and so does its weakest precondition.

## Main definitions

* `Prob`: the interval `[0, 1]` of `ℝ≥0∞`.
* `Prob.val`: the underlying value in `ℝ≥0∞`, also available as a coercion.
* `Prob.indicator p`: `1` when the decidable proposition `p` holds and `0` otherwise.
-/

public section

open ENNReal

/-! ## The type `Prob`

`Prob` is the closed interval `[0, 1]` of `ℝ≥0∞`, ordered as in `ℝ≥0∞`. It is a complete lattice.
The supremum of a set is its supremum in `ℝ≥0∞`, which is at most `1` because every element is.
The infimum of a set is its infimum in `ℝ≥0∞` capped at `1`. The infimum of the empty set is `1`.
-/

/-- The closed interval `[0, 1]` as a subtype of `ℝ≥0∞`.

It is the value type of the probability-bounded weakest preconditions of `OracleComp`
(`OracleComp.Probabilistic.instWP_prob`). The coercion to `ℝ≥0∞` is the subtype projection. A
statement about `Prob` values becomes a statement in `ℝ≥0∞` by taking values, as in
`OracleComp.Probabilistic.wp_val_eq_wp`. -/
abbrev Prob : Type := Set.Iic (1 : ℝ≥0∞)

namespace Prob

/-- Underlying `ℝ≥0∞` value. -/
@[expose, coe] def val (p : Prob) : ℝ≥0∞ := Subtype.val p

instance : Coe Prob ℝ≥0∞ := ⟨val⟩

@[ext] theorem ext {p q : Prob} (h : p.val = q.val) : p = q := Subtype.ext h

/-- The `≤ 1` witness for any `Prob`. -/
theorem val_le_one (p : Prob) : p.val ≤ 1 := p.property

instance : Zero Prob := ⟨⟨(0 : ℝ≥0∞), show (0 : ℝ≥0∞) ≤ 1 from zero_le_one⟩⟩
instance : One Prob := ⟨⟨(1 : ℝ≥0∞), show (1 : ℝ≥0∞) ≤ 1 from le_rfl⟩⟩

@[simp] theorem val_zero : (0 : Prob).val = 0 := rfl
@[simp] theorem val_one : (1 : Prob).val = 1 := rfl

/-- The indicator of a decidable proposition as a `Prob`: `1` if `p` holds and `0` otherwise.
It turns a postcondition `α → Prop` into a postcondition `α → Prob`, as in
`OracleComp.WP.Coherence.wp_qual_iff_wp_prob_indicator_val_eq_one`. -/
@[expose] def indicator (p : Prop) [Decidable p] : Prob :=
  ⟨if p then 1 else 0, by split_ifs <;> simp⟩

@[simp] theorem val_indicator (p : Prop) [Decidable p] :
    (indicator p).val = if p then 1 else 0 := rfl

end Prob
