/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Probability.Distributions.Uniform

/-!
# Arithmetic of failure probabilities in `ℝ≥0∞`

Identities and inequalities for complements `1 - x`, truncated subtraction, Gauss sums and
averages in the extended nonnegative reals.

## Contents

- `ENNReal.one_sub_one_sub_mul_one_sub` — the identity `1 - (1-x)(1-y) = x + y - xy`
  used when combining two bounded failure probabilities.
- `ENNReal.one_sub_add_le_one_sub_mul_one_sub` — `1 - (x + y) ≤ (1 - x)(1 - y)`: the complement
  of a sum of two failure probabilities is below the product of their complements.
- `ENNReal.one_sub_one_sub_mul_one_sub_eq_add_one_sub_mul` and `ENNReal.one_sub_add_one_sub_mul` —
  `1 - (1 - a)(1 - b) = a + (1 - a) b` and its complement form, the algebra of affine error
  recursions such as the rewinding threshold finder's.
- `ENNReal.one_sub_prod_one_sub_le_sum` — `1 - ∏ (1 - aᵢ) ≤ ∑ aᵢ` over a finite set: the union
  bound for a product of complements.
- `ENNReal.toReal_sub_le_abs_toReal_sub` — real-valued bridge for truncated subtraction.
- `ENNReal.gauss_sum_inv_le` and `ENNReal.gauss_sum_inv_eq` — the Gauss sum
  `∑_{k<n} k/N ≤ n²/(2N)` (and its equality variant), the arithmetic core of the
  birthday bound.
- `ENNReal.add_div_two_mul_nat` — a nat-cast identity pairing `a/(2N)` with `b/N` over
  the common denominator `2N`.
- `ENNReal.add_one_sub_mul_le_add_one_sub_mul` — `a ↦ a + (1 - a) b` is monotone for `b ≤ 1`.
- `ENNReal.average_affine` — the average of affine estimates `b + d p c` over a nonempty finite
  type is the affine estimate of the average.
-/

@[expose] public section

namespace ENNReal

lemma one_sub_one_sub_mul_one_sub {x y : ℝ≥0∞} (hx : x ≤ 1) (hy : y ≤ 1) :
    1 - (1 - x) * (1 - y) = x + y - x * y := by
  have hxy : x * y ≠ ⊤ := ne_top_of_le_ne_top one_ne_top (mul_le_of_le_one_of_le hx hy)
  have h : x + y = x + (1 - x) * y + x * y := by
    rw [add_assoc, ← add_mul, tsub_add_cancel_of_le hx, one_mul]
  rw [ENNReal.sub_eq_of_eq_add hxy h]
  refine ENNReal.sub_eq_of_eq_add' one_ne_top ?_
  rw [add_assoc, ← mul_add, add_tsub_cancel_of_le hy, mul_one, add_tsub_cancel_of_le hx]

/-- The complement of a sum of two failure probabilities is at most the product of their
complements. Neither side needs `x, y ≤ 1`: once `x + y ≥ 1` the left side is zero. -/
lemma one_sub_add_le_one_sub_mul_one_sub (x y : ℝ≥0∞) :
    1 - (x + y) ≤ (1 - x) * (1 - y) := by
  rw [← tsub_tsub, ENNReal.mul_sub (by finiteness), mul_one]
  exact tsub_le_tsub_left (mul_le_of_le_one_left' tsub_le_self) _

/-- The union-error identity for two numbers between zero and one, in the form
`1 - (1 - a)(1 - b) = a + (1 - a) b` used by affine error recursions. -/
lemma one_sub_one_sub_mul_one_sub_eq_add_one_sub_mul {a b : ℝ≥0∞} (ha : a ≤ 1) (hb : b ≤ 1) :
    1 - (1 - a) * (1 - b) = a + (1 - a) * b := by
  refine ENNReal.sub_eq_of_eq_add' one_ne_top ?_
  rw [add_assoc, ← mul_add, add_tsub_cancel_of_le hb, mul_one, add_tsub_cancel_of_le ha]

/-- The complement of the union error `a + (1 - a) * b` is the product of the two complements. -/
lemma one_sub_add_one_sub_mul (a b : ℝ≥0∞) :
    1 - (a + (1 - a) * b) = (1 - a) * (1 - b) := by
  rw [← tsub_tsub, ENNReal.mul_sub (by finiteness), mul_one]

/-- The affine error bound `a + (1 - a) b` is monotone in the error `a` when `b ≤ 1`. -/
lemma add_one_sub_mul_le_add_one_sub_mul {a a' b : ℝ≥0∞} (h : a ≤ a') (hb : b ≤ 1) :
    a + (1 - a) * b ≤ a' + (1 - a') * b :=
  calc a + (1 - a) * b ≤ a + (1 - a' + (a' - a)) * b := by
        gcongr
        exact tsub_le_tsub_add_tsub
    _ ≤ a + ((1 - a') * b + (a' - a)) := by
        rw [add_mul]
        gcongr
        exact mul_le_of_le_one_right' hb
    _ = a' + (1 - a') * b := by
        rw [add_left_comm, add_tsub_cancel_of_le h, add_comm]

/-- The union bound for a product of complements: `1 - ∏ r ∈ s, (1 - a r) ≤ ∑ r ∈ s, a r`. -/
lemma one_sub_prod_one_sub_le_sum {R : Type*} (s : Finset R) (a : R → ℝ≥0∞) :
    1 - ∏ r ∈ s, (1 - a r) ≤ ∑ r ∈ s, a r := by
  classical
  rw [tsub_le_iff_tsub_le]
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (one_sub_add_le_one_sub_mul_one_sub _ _).trans (by gcongr)

/-- Real bridge for truncated `ENNReal` subtraction:
`(a - b).toReal` is bounded by `|a.toReal - b.toReal|`. -/
lemma toReal_sub_le_abs_toReal_sub (a b : ℝ≥0∞) :
    (a - b).toReal ≤ |a.toReal - b.toReal| := by
  rcases le_total a b with h | h
  · simp [tsub_eq_zero_of_le h]
  rcases eq_or_ne a ⊤ with rfl | ha
  · rcases eq_or_ne b ⊤ with rfl | hb <;> simp [*]
  · exact (toReal_sub_of_le h ha).trans_le (le_abs_self _)

open Finset in
/-- Tight Gauss sum: `∑_{k=0}^{n-1} k/N = n*(n-1)/(2N)`. -/
lemma gauss_sum_inv_eq (n : ℕ) (N : ℝ≥0∞) :
    ∑ k ∈ range n, ((k : ℕ) : ℝ≥0∞) * N⁻¹ =
      ((n * (n - 1) : ℕ) : ℝ≥0∞) / (2 * N) := by
  rw [← Finset.sum_mul, ← Finset.sum_range_id_mul_two, mul_comm _ 2, Nat.cast_mul, Nat.cast_ofNat,
    ENNReal.mul_div_mul_left _ _ two_ne_zero ofNat_ne_top, Nat.cast_sum, div_eq_mul_inv]

open Finset in
/-- The Gauss sum `∑_{k=0}^{n-1} k/N ≤ n²/(2N)`, the arithmetic core of the birthday bound. -/
lemma gauss_sum_inv_le (n : ℕ) (N : ℝ≥0∞) :
    ∑ k ∈ range n, ((k : ℕ) : ℝ≥0∞) * N⁻¹ ≤
      (n ^ 2 : ℝ≥0∞) / (2 * N) := by
  rw [gauss_sum_inv_eq]
  gcongr
  exact_mod_cast (Nat.mul_le_mul_left n (n.sub_le 1)).trans_eq (sq n).symm

/-- `a/(2N) + b/N = (a + 2b)/(2N)` for natural-number casts to `ℝ≥0∞`. -/
lemma add_div_two_mul_nat (a b N : ℕ) :
    ((a : ℕ) : ℝ≥0∞) / (2 * N) +
      ((b : ℕ) : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ =
    ((a + 2 * b : ℕ) : ℝ≥0∞) / (2 * N) := by
  rw [← div_eq_mul_inv, ← ENNReal.mul_div_mul_left (b : ℝ≥0∞) N two_ne_zero ofNat_ne_top,
    ENNReal.div_add_div_same]
  norm_cast

/-- The average of affine estimates `b + d p c` over a nonempty finite type is the affine estimate
of the average. -/
theorem average_affine {C : Type*} [Fintype C] [Nonempty C] (b d : ℝ≥0∞) (p : C → ℝ≥0∞) :
    (∑ c, (b + d * p c)) / Fintype.card C = b + d * ((∑ c, p c) / Fintype.card C) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    ENNReal.add_div, mul_div_assoc d, mul_comm _ b,
    ENNReal.mul_div_cancel_right (by simp) (by finiteness)]

end ENNReal
