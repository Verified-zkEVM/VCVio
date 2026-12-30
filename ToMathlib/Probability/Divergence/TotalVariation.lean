/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import ToMathlib.Data.ENNReal.AbsDiff
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Total variation against the Hellinger affinity

For two densities against a common measure, this is the inequality `TV² ≤ 1 - BC²`, where `BC` is
the Hellinger affinity (the Bhattacharyya coefficient in the discrete case). It is one of the two
halves of the Renyi-to-total-variation bound; the other is log-convexity of the Renyi moment
generating function, in `ToMathlib.Probability.Divergence.Renyi`.

## The argument

Writing `m = ∫ min f g` and `M = ∫ max f g`, the two pointwise identities `min + max = f + g` and
`|f - g| + 2·min f g = f + g` give `m + M = 2` and `TV + m = 1`, hence `M = 1 + TV`. Since
`min · max = f · g`, Cauchy-Schwarz — Hölder at exponents `1/2` and `1/2`, so the *same*
`ENNReal.lintegral_mul_norm_pow_le` that powers the log-convexity step — bounds
`BC ≤ m^{1/2} M^{1/2}`, whence `BC² ≤ m·M`. The two identities also give `m·M + TV² = 1`, and
truncated subtraction appears only when these are combined.

Stating it for a pair of densities rather than a pair of measures keeps it free of
Radon-Nikodym bookkeeping. The bound for measures, in
`ToMathlib.Probability.Divergence.RenyiTotalVariation`, takes the densities `μ.rnDeriv ν` and `1`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace InformationTheory

variable {α : Type*} [MeasurableSpace α]

/-- **Total variation is controlled by the Hellinger affinity**, for two densities against a
common measure. -/
theorem lintegral_absDiff_div_two_rpow_two_le (μ : Measure α) {f g : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hf1 : ∫⁻ x, f x ∂μ = 1) (hg1 : ∫⁻ x, g x ∂μ = 1) :
    ((∫⁻ x, ENNReal.absDiff (f x) (g x) ∂μ) / 2) ^ (2:ℝ)
      ≤ 1 - (∫⁻ x, (f x * g x) ^ (1/2:ℝ) ∂μ) ^ (2:ℝ) := by
  set m := ∫⁻ x, f x ⊓ g x ∂μ with hm
  set M := ∫⁻ x, f x ⊔ g x ∂μ with hM
  set T := (∫⁻ x, ENNReal.absDiff (f x) (g x) ∂μ) / 2 with hT
  set B := ∫⁻ x, (f x * g x) ^ (1/2:ℝ) ∂μ with hB
  have hmin : AEMeasurable (fun x => f x ⊓ g x) μ := hf.inf hg
  have habs : AEMeasurable (fun x => ENNReal.absDiff (f x) (g x)) μ :=
    (hf.sub hg).add (hg.sub hf)
  have hmM : m + M = 2 := by
    rw [hm, hM, ← lintegral_add_left' hmin, lintegral_congr fun x => min_add_max (f x) (g x),
      lintegral_add_left' hf, hf1, hg1, one_add_one_eq_two]
  have hTm : T + m = 1 := by
    have h : ∫⁻ x, ENNReal.absDiff (f x) (g x) ∂μ + m * 2 = 2 := by
      rw [mul_comm, hm, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, ← lintegral_add_left' habs,
        lintegral_congr fun x => ENNReal.absDiff_add_two_mul_min (f x) (g x),
        lintegral_add_left' hf, hf1, hg1, one_add_one_eq_two]
    rw [hT, ← ENNReal.mul_div_cancel_right (a := m) two_ne_zero ENNReal.ofNat_ne_top,
      ← ENNReal.add_div, h, ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top]
  have hmtop : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hTm ▸ le_add_self)
  have hMT : M = 1 + T := by
    refine (ENNReal.add_right_inj hmtop).1 ?_
    rw [hmM, add_left_comm, add_comm m, hTm, one_add_one_eq_two]
  have hCS : B ^ (2:ℝ) ≤ m * M := by
    rw [← ENNReal.le_rpow_inv_iff two_pos, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← one_div]
    refine le_of_eq_of_le (lintegral_congr fun x => ?_) (ENNReal.lintegral_mul_norm_pow_le
      (g := fun x => f x ⊔ g x) hmin (hf.sup hg) one_half_pos.le one_half_pos.le (add_halves 1))
    rw [← ENNReal.mul_rpow_of_nonneg _ _ one_half_pos.le, min_mul_max]
  have hsum : m * M + T ^ (2:ℝ) = 1 := by
    rw [hMT, ENNReal.rpow_two, sq, mul_add, mul_one, add_assoc, ← add_mul, add_comm m T, hTm,
      one_mul, add_comm, hTm]
  have hmM' : m * M ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hsum ▸ le_self_add)
  exact (ENNReal.le_sub_of_add_le_left hmM' hsum.le).trans (tsub_le_tsub_left hCS 1)

end InformationTheory
