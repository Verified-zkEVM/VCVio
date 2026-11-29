/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Finite sums over `Function.update` and scaled indicators

Rewriting `∑ i, Function.update f j v i` in terms of `∑ i, f i`, the filtered variants, and
`Finset.sum_boole'` for a scaled indicator. `Finset.sum_sum_erase` counts the members of a set
summed over the others, and `Finset.sum_filter_weight_le` bounds a weighted sum of that shape over
the accepted values of a finite type.
-/

public section

open Finset in
/-- Updating one coordinate by `+1` increases the total sum by exactly one. -/
lemma sum_update_succ_count {ι : Type} [Fintype ι] [DecidableEq ι]
    (counts : ι → ℕ) (i : ι) :
    ∑ j : ι, Function.update counts i (counts i + 1) j =
      (∑ j : ι, counts j) + 1 := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    Finset.sdiff_singleton_eq_erase]
  omega

/-- Updating one coordinate of a `ℕ`-valued function by `-1` at a positive-valued coordinate
decreases the total sum by exactly one. -/
lemma sum_update_pred {ι : Type*} [Fintype ι] [DecidableEq ι]
    {qc : ι → ℕ} {t : ι} (ht : 0 < qc t) :
    ∑ i, Function.update qc t (qc t - 1) i = (∑ i, qc i) - 1 := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ t), ← Finset.sum_erase_add _ _ (Finset.mem_univ t),
    Finset.sdiff_singleton_eq_erase]
  omega

/-- Filtered sum after updating a `ℕ`-valued function by `-1` at a positive-valued coordinate
inside the filter. -/
lemma sum_filter_update_of_pred_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → Prop} [DecidablePred p] {qc : ι → ℕ} {t : ι} (hpt : p t) (hqt : 0 < qc t) :
    ∑ i ∈ Finset.univ.filter p, Function.update qc t (qc t - 1) i =
      (∑ i ∈ Finset.univ.filter p, qc i) - 1 := by
  have htmem : t ∈ Finset.univ.filter p :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ t, hpt⟩
  rw [Finset.sum_update_of_mem htmem, ← Finset.sum_erase_add _ _ htmem,
    Finset.sdiff_singleton_eq_erase]
  omega

/-- Updating a `ℕ`-valued function at an index outside the filter leaves the filtered sum
unchanged. -/
lemma sum_filter_update_of_not_pred {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → Prop} [DecidablePred p] {qc : ι → ℕ} {t : ι} (hpt : ¬ p t) :
    ∑ i ∈ Finset.univ.filter p, Function.update qc t (qc t - 1) i =
      ∑ i ∈ Finset.univ.filter p, qc i := by
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hit : i ≠ t := fun heq => hpt (heq ▸ (Finset.mem_filter.mp hi).2)
  rw [Function.update_of_ne hit]

open ENNReal

@[simp] lemma Finset.sum_boole' {ι β : Type*} [AddCommMonoid β] (r : β)
    (p) [DecidablePred p] (s : Finset ι) :
    (∑ x ∈ s, if p x then r else 0 : β) = (s.filter p).card • r :=
calc (∑ x ∈ s, if p x then r else 0 : β) = (∑ x ∈ s, if p x then 1 else 0 : ℕ) • r :=
    by simp only [← Finset.sum_nsmul_assoc, ite_smul, one_smul, zero_smul]
  _ = (s.filter p).card • r := by simp only [sum_boole, Nat.cast_id]

/-- Summing, over the members `x` of `A`, the values at the other members counts each member
`A.card - 1` times. -/
theorem Finset.sum_sum_erase {α M : Type*} [DecidableEq α] [AddCommMonoid M] (A : Finset α)
    (a : α → M) : ∑ x ∈ A, ∑ y ∈ A.erase x, a y = (A.card - 1) • ∑ y ∈ A, a y := by
  rw [Finset.sum_comm' (t' := A) (s' := fun y => A.erase y) fun x y => by
    simp only [Finset.mem_erase]; tauto, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.sum_const, Finset.card_erase_of_mem hy]

open scoped NNReal in
/-- **A weighted count over the members of a set.** Let `A` be the values that satisfy `p`, with
`H = |A|`. For each `x ∈ A`, weigh the other members of `A` by `R / (H - 1)` and the values outside
`A` by `R / H`. Summed over `A`, these weights total at most `R` times the total weight. A search
that inspects every other accepted value with probability `R / (H - 1)` and every rejected one with
probability `R / H` has this expected weight (`CoordinateWise.sum_accept_column_weight_le`). -/
theorem Finset.sum_filter_weight_le {α : Type*} [Fintype α] [DecidableEq α] (p : α → Prop)
    [DecidablePred p] (a : α → ℝ≥0) (R : ℝ≥0) :
    ∑ x ∈ Finset.univ.filter p,
        (R / (((Finset.univ.filter p).card - 1 : ℕ) : ℝ≥0) *
            ∑ y ∈ (Finset.univ.filter p).erase x, a y +
          R / ((Finset.univ.filter p).card : ℝ≥0) * ∑ y ∈ Finset.univ.filter (¬ p ·), a y)
      ≤ R * ∑ y, a y := by
  set A := Finset.univ.filter p
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sum_erase, nsmul_eq_mul,
    Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter_add_sum_filter_not Finset.univ p, mul_add]
  have key : ∀ R n : ℝ≥0, R / n * n ≤ R := fun R n => by
    rcases eq_or_ne n 0 with h | h
    · simp [h]
    · rw [div_mul_cancel₀ R h]
  refine add_le_add ?_ ?_
  · rw [← mul_assoc]
    exact mul_le_mul_left (key R _) _
  · calc (A.card : ℝ≥0) * (R / (A.card : ℝ≥0) * ∑ y ∈ Finset.univ.filter (¬ p ·), a y)
        = R / (A.card : ℝ≥0) * (A.card : ℝ≥0) * ∑ y ∈ Finset.univ.filter (¬ p ·), a y := by ring
      _ ≤ R * ∑ y ∈ Finset.univ.filter (¬ p ·), a y := mul_le_mul_left (key R _) _
