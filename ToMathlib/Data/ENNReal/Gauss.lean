/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Probability.Distributions.Uniform

/-!
# Heavy ENNReal Arithmetic Lemmas

Extended-nonnegative-real arithmetic identities whose proofs bridge through `ENNReal.toReal`
and invoke `push_cast`, `ring`, `nlinarith`, or `aesop`. These proofs are several times more
expensive to elaborate than the general-purpose helpers in `ToMathlib.General`, so they live
in a separate module that only the files that need them pull in.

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
  have hxy : x * y ≤ x + y := by
    have hxy_le_x : x * y ≤ x := mul_le_of_le_one_right' hy
    have hxy_le_y : x * y ≤ y := by
      apply mul_le_of_le_one_left (by positivity) hx;
    exact le_trans hxy_le_x ( le_add_of_nonneg_right <| by positivity )
  have hxy' : (1 - x) * (1 - y) ≤ 1 := by
    calc (1 - x) * (1 - y) ≤ 1 * 1 :=
          mul_le_mul' (tsub_le_self) (tsub_le_self)
        _ = 1 := one_mul 1
  rw [← ENNReal.toReal_eq_toReal_iff' (by aesop) (by aesop),
    ENNReal.toReal_sub_of_le, ENNReal.toReal_mul, ENNReal.toReal_sub_of_le,
    ENNReal.toReal_sub_of_le, ENNReal.toReal_sub_of_le, ENNReal.toReal_add, ENNReal.toReal_mul]
  · simp
    linarith
  all_goals aesop

/-- The complement of a sum of two failure probabilities is at most the product of their
complements. Neither side needs `x, y ≤ 1`: once `x + y ≥ 1` the left side is zero. -/
lemma one_sub_add_le_one_sub_mul_one_sub (x y : ℝ≥0∞) :
    1 - (x + y) ≤ (1 - x) * (1 - y) := by
  by_cases hx : x ≤ 1
  · by_cases hy : y ≤ 1
    · rw [tsub_le_iff_right]
      calc (1 : ℝ≥0∞) = (1 - x) * ((1 - y) + y) + x := by
            rw [tsub_add_cancel_of_le hy, mul_one, tsub_add_cancel_of_le hx]
        _ = (1 - x) * (1 - y) + (1 - x) * y + x := by rw [mul_add]
        _ ≤ (1 - x) * (1 - y) + 1 * y + x := by gcongr; exact tsub_le_self
        _ = (1 - x) * (1 - y) + (x + y) := by rw [one_mul, add_assoc, add_comm y]
    · simp [tsub_eq_zero_of_le ((le_of_not_ge hy).trans le_add_self)]
  · simp [tsub_eq_zero_of_le ((le_of_not_ge hx).trans le_self_add)]

/-- The union-error identity for two numbers between zero and one, in the form
`1 - (1 - a)(1 - b) = a + (1 - a) b` used by affine error recursions. -/
lemma one_sub_one_sub_mul_one_sub_eq_add_one_sub_mul {a b : ℝ≥0∞} (ha : a ≤ 1) (hb : b ≤ 1) :
    1 - (1 - a) * (1 - b) = a + (1 - a) * b := by
  apply ENNReal.sub_eq_of_eq_add' (by finiteness)
  symm
  calc
    _ = a + (1 - a) * (b + (1 - b)) := by ring
    _ = 1 := by rw [add_tsub_cancel_of_le hb, mul_one, add_tsub_cancel_of_le ha]

/-- The complement of the union error `a + (1 - a) * b` is the product of the two complements. -/
lemma one_sub_add_one_sub_mul {a b : ℝ≥0∞} (ha : a ≤ 1) (hb : b ≤ 1) :
    1 - (a + (1 - a) * b) = (1 - a) * (1 - b) := by
  rw [← one_sub_one_sub_mul_one_sub_eq_add_one_sub_mul ha hb]
  apply ENNReal.sub_sub_cancel (by finiteness)
  calc
    _ ≤ (1 : ℝ≥0∞) * 1 :=
      mul_le_mul' (show 1 - a ≤ 1 from tsub_le_self) (show 1 - b ≤ 1 from tsub_le_self)
    _ = 1 := one_mul 1

/-- The affine error bound `a + (1 - a) b` is monotone in the error `a` when `b ≤ 1`. -/
lemma add_one_sub_mul_le_add_one_sub_mul {a a' b : ℝ≥0∞} (h : a ≤ a') (hb : b ≤ 1) :
    a + (1 - a) * b ≤ a' + (1 - a') * b := by
  by_cases ha' : a' ≤ 1
  · rw [← one_sub_one_sub_mul_one_sub_eq_add_one_sub_mul (h.trans ha') hb,
      ← one_sub_one_sub_mul_one_sub_eq_add_one_sub_mul ha' hb]
    exact tsub_le_tsub_left (mul_le_mul' (tsub_le_tsub_left h 1) le_rfl) 1
  · push Not at ha'
    rw [tsub_eq_zero_of_le ha'.le, zero_mul, add_zero]
    by_cases ha : a ≤ 1
    · rw [← one_sub_one_sub_mul_one_sub_eq_add_one_sub_mul ha hb]
      exact tsub_le_self.trans ha'.le
    · push Not at ha
      rw [tsub_eq_zero_of_le ha.le, zero_mul, add_zero]
      exact h

/-- The union bound for a product of complements: `1 - ∏ r ∈ s, (1 - a r) ≤ ∑ r ∈ s, a r`. -/
lemma one_sub_prod_one_sub_le_sum {R : Type*} (s : Finset R) (a : R → ℝ≥0∞) :
    1 - ∏ r ∈ s, (1 - a r) ≤ ∑ r ∈ s, a r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      by_cases ha : 1 ≤ a j
      · rw [tsub_eq_zero_of_le ha, zero_mul, tsub_zero]
        exact le_add_right ha
      · have ha' : a j ≤ 1 := (not_le.mp ha).le
        have hP : ∏ r ∈ s, (1 - a r) ≤ 1 := Finset.prod_le_one fun r _ => tsub_le_self
        rw [tsub_le_iff_right]
        calc 1 ≤ ∑ r ∈ s, a r + ∏ r ∈ s, (1 - a r) := tsub_le_iff_right.mp ih
          _ = ∑ r ∈ s, a r + ((1 - a j) * ∏ r ∈ s, (1 - a r) + a j * ∏ r ∈ s, (1 - a r)) := by
              rw [← add_mul, tsub_add_cancel_of_le ha', one_mul]
          _ ≤ ∑ r ∈ s, a r + ((1 - a j) * ∏ r ∈ s, (1 - a r) + a j) := by
              gcongr
              exact mul_le_of_le_one_right zero_le hP
          _ = a j + ∑ r ∈ s, a r + (1 - a j) * ∏ r ∈ s, (1 - a r) := by ring

/-- Real bridge for truncated `ENNReal` subtraction:
`(a - b).toReal` is bounded by `|a.toReal - b.toReal|`. -/
lemma toReal_sub_le_abs_toReal_sub (a b : ℝ≥0∞) :
    (a - b).toReal ≤ |a.toReal - b.toReal| := by
  by_cases ha : a = ⊤
  · by_cases hb : b = ⊤
    · simp [ha, hb]
    · simp [ha, hb]
  · by_cases h : b ≤ a
    · rw [ENNReal.toReal_sub_of_le h ha]
      exact le_abs_self _
    · have h' : a ≤ b := le_of_not_ge h
      rw [tsub_eq_zero_of_le h']
      exact abs_nonneg _

open Finset in
/-- Tight Gauss sum: `∑_{k=0}^{n-1} k/N = n*(n-1)/(2N)`. -/
lemma gauss_sum_inv_eq (n : ℕ) (N : ℝ≥0∞) :
    ∑ k ∈ range n, ((k : ℕ) : ℝ≥0∞) * N⁻¹ =
      ((n * (n - 1) : ℕ) : ℝ≥0∞) / (2 * N) := by
  rw [← Finset.sum_mul]
  have hnat : (∑ k ∈ range n, k) * 2 = n * (n - 1) :=
    Finset.sum_range_id_mul_two n
  have henn : 2 * (∑ k ∈ range n, (k : ℝ≥0∞)) = ((n * (n - 1) : ℕ) : ℝ≥0∞) := by
    have hcast : (∑ k ∈ range n, (k : ℝ≥0∞)) = ((∑ k ∈ range n, k : ℕ) : ℝ≥0∞) := by
      simp [Nat.cast_sum]
    rw [hcast, show (2 : ℝ≥0∞) = ((2 : ℕ) : ℝ≥0∞) from by norm_num, ← Nat.cast_mul]
    congr 1; omega
  have heq : (∑ k ∈ range n, (k : ℝ≥0∞)) = ((n * (n - 1) : ℕ) : ℝ≥0∞) / 2 := by
    rw [ENNReal.eq_div_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    exact henn
  calc (∑ k ∈ range n, (k : ℝ≥0∞)) * N⁻¹
      = ((n * (n - 1) : ℕ) : ℝ≥0∞) / 2 * N⁻¹ := by rw [heq]
    _ = ((n * (n - 1) : ℕ) : ℝ≥0∞) / (2 * N) := by
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          ENNReal.mul_inv (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ 0))
            (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))]
        ring

open Finset in
/-- The Gauss sum `∑_{k=0}^{n-1} k/N ≤ n²/(2N)`, the arithmetic core of the birthday bound. -/
lemma gauss_sum_inv_le (n : ℕ) (N : ℝ≥0∞) :
    ∑ k ∈ range n, ((k : ℕ) : ℝ≥0∞) * N⁻¹ ≤
      (n ^ 2 : ℝ≥0∞) / (2 * N) := by
  rw [gauss_sum_inv_eq]
  gcongr
  have h : n * (n - 1) ≤ n ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  exact_mod_cast h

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
  have hN : (Fintype.card C : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, div_eq_mul_inv, add_mul]
  rw [mul_comm (Fintype.card C : ℝ≥0∞) b, mul_assoc b,
    ENNReal.mul_inv_cancel hN (by finiteness), mul_one, mul_assoc]

end ENNReal
