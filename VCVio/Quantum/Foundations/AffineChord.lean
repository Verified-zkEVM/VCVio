/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Affine comparisons of two terminal outcomes

The two histories may have different surviving masses. A one-sided
bound on the difference of these masses and one squared chord bound
suffice to compare acceptance probabilities. Free positive weights
allow the comparison to be tuned to the price of reference acceptance.
-/

public section

namespace Quantum

/-- A weighted square gives a supporting line for the squared root difference. -/
theorem rootGap_support {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) :
    (1 - t⁻¹) * x + (1 - t) * y ≤ (√x - √y) ^ 2 := by
  calc
    _ = (√x - √y) ^ 2 - (√x - t * √y) ^ 2 / t := by
      have htx := Real.sq_sqrt hx
      have hty := Real.sq_sqrt hy
      field_simp
      nlinarith only [congrArg (fun z => (t - 1) * z) htx,
        congrArg (fun z => (t ^ 2 - t) * z) hty]
    _ ≤ _ := sub_le_self _ (div_nonneg (sq_nonneg _) ht.le)

/-- The intercept scales with the actual mass budget `m`. This allows summing
over subnormalized branches without paying a unit intercept per branch. -/
theorem affine_chord_le_of_mass {m u v p r b c t w : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (ht : v + r ≤ m) (hs : v + r ≤ u + p + b)
    (hd : (√u - √v) ^ 2 + (√p - √r) ^ 2 ≤ c)
    (ht₁ : 1 ≤ t) (hw : 0 < w) :
    (t - w⁻¹) * r ≤ c + (w - t⁻¹) * p + (1 - t⁻¹) * b + (t + t⁻¹ - 2) * m := by
  have ht₀ : 0 < t := zero_lt_one.trans_le ht₁
  have h₁ : 0 ≤ 1 - t⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ ht₁)
  have h₂ : 0 ≤ t + t⁻¹ - 2 := by
    apply nonneg_of_mul_nonneg_left _ ht₀
    nlinarith only [sq_nonneg (t - 1), inv_mul_cancel₀ ht₀.ne']
  have he : (√r - √p) ^ 2 = (√p - √r) ^ 2 := by ring
  linarith only [rootGap_support hu hv ht₀, rootGap_support hr hp hw, hd, he,
    mul_le_mul_of_nonneg_left hs h₁, mul_le_mul_of_nonneg_left ht h₂]

/-- Let `u,p` be reference rejection and acceptance and `v,r` their counterparts
in the actual execution. The mass gap is at most `b`, and `c` bounds the sum
of squared root differences. For any fixed weights the resulting inequality
is affine in all four of `r,p,b,c` and survives averaging. -/
theorem affine_chord_le {u v p r b c t w : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (ht : v + r ≤ 1) (hs : v + r ≤ u + p + b)
    (hd : (√u - √v) ^ 2 + (√p - √r) ^ 2 ≤ c)
    (ht₁ : 1 ≤ t) (hw : 0 < w) :
    (t - w⁻¹) * r ≤ c + (w - t⁻¹) * p + (1 - t⁻¹) * b + (t + t⁻¹ - 2) := by
  simpa only [mul_one] using affine_chord_le_of_mass hu hv hp hr ht hs hd ht₁ hw

/-- Aggregate disjoint subnormalized branches at common weights. Only their
total mass enters the intercept. The caller supplies the chord and survival
bounds on each branch, without a division by the branch probability. -/
theorem sum_affine_chord_le {ι : Type*} (S : Finset ι) (m u v p r b c : ι → ℝ)
    {t w : ℝ} (ht : 1 ≤ t) (hw : 0 < w)
    (h : ∀ i ∈ S, 0 ≤ u i ∧ 0 ≤ v i ∧ 0 ≤ p i ∧ 0 ≤ r i ∧
      v i + r i ≤ m i ∧ v i + r i ≤ u i + p i + b i ∧
      (√(u i) - √(v i)) ^ 2 + (√(p i) - √(r i)) ^ 2 ≤ c i) :
    (t - w⁻¹) * (∑ i ∈ S, r i) ≤ (∑ i ∈ S, c i) + (w - t⁻¹) * (∑ i ∈ S, p i) +
      (1 - t⁻¹) * (∑ i ∈ S, b i) + (t + t⁻¹ - 2) * (∑ i ∈ S, m i) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨hu, hv, hp, hr, hm, hs, hd⟩ := h i hi
  exact affine_chord_le_of_mass hu hv hp hr hm hs hd ht hw

end Quantum
