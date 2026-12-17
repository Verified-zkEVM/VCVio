/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Foundations.Hybrid
public import QuantumFoundations.MatrixMap.Comparison
public import QuantumFoundations.SubInstrument
import VCVio.Quantum.Foundations.ProjectedDisagreement

/-!
# Root comparisons through adaptive quantum continuations

A continuation accepts with a mass depending on its input operator. The
comparison below is stable under a preceding trace-decreasing quantum
channel. Consequently it composes through instruments whose outcome selects
the continuation, even when each outcome has a different output register.
-/

public section
open scoped ENNReal ComplexOrder
namespace Quantum

variable {A B : Type} [Fintype A] [Fintype B]

/-- Replacing one input operator before an arbitrary common quantum prefix
changes the square root of the terminal mass by at most the square root of
the difference weight surviving that prefix. -/
@[expose] def RootComparison (f : Matrix A A ℂ → ℝ≥0∞) : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] (Φ : MatrixMap Y A),
    Φ.IsCP → Φ.IsTNI → ∀ {ρ : Matrix X X ℂ}, ρ.PosSemidef → ∀ K L : Matrix Y X ℂ,
      f (Φ (MatrixMap.conj K ρ)) ^ (2⁻¹ : ℝ) ≤ f (Φ (MatrixMap.conj L ρ)) ^ (2⁻¹ : ℝ) +
        ENNReal.ofReal (Φ (MatrixMap.conj (L - K) ρ)).trace.re ^ (2⁻¹ : ℝ)

namespace RootComparison

variable {f : Matrix A A ℂ → ℝ≥0∞}

/-- Direct comparison at the start of the continuation. -/
theorem apply (hf : RootComparison f) {ρ : Matrix B B ℂ} (hp : ρ.PosSemidef)
    (K L : Matrix A B ℂ) :
    f (MatrixMap.conj K ρ) ^ (2⁻¹ : ℝ) ≤ f (MatrixMap.conj L ρ) ^ (2⁻¹ : ℝ) +
      ENNReal.ofReal (MatrixMap.conj (L - K) ρ).trace.re ^ (2⁻¹ : ℝ) :=
  hf _ _ LinearMap.id MatrixMap.IsCP.id MatrixMap.IsTNI.id hp K L

/-- A trace-decreasing quantum test satisfies the comparison. -/
theorem trace {T : MatrixMap A B} (cp : T.IsCP) (tni : T.IsTNI) :
    RootComparison (fun σ => ENNReal.ofReal (T σ).trace.re) := by
  intro X Y _ _ Φ hΦ ht ρ hp K L
  have b := (cp.comp hΦ).finish_triangle (tni.comp ht hΦ) hp L (-(L - K))
  rw [show L + -(L - K) = K by abel, MatrixMap.conj_neg] at b
  exact b.trans (add_le_add le_rfl (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
    (tni _ (hΦ.posSemidef ((MatrixMap.isCP_conj _).posSemidef hp)))) (by norm_num)))

/-- A common trace-decreasing channel can precede the continuation. -/
theorem comp (hf : RootComparison f) {T : MatrixMap B A} (cp : T.IsCP) (tni : T.IsTNI) :
    RootComparison (fun σ => f (T σ)) := by
  intro X Y _ _ Φ hΦ ht ρ hp K L
  exact (hf _ _ (T ∘ₗ Φ) (cp.comp hΦ) (tni.comp ht hΦ) hp K L).trans
    (add_le_add le_rfl (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
      (tni _ (hΦ.posSemidef ((MatrixMap.isCP_conj _).posSemidef hp)))) (by norm_num)))

/-- An adaptive measurement shares a single difference charge over all outcomes. -/
theorem instrument {ι : Type} {U : ι → Type} [∀ i, Fintype (U i)]
    (op : DSubInstrument A ι U) {g : ∀ i, Matrix (U i) (U i) ℂ → ℝ≥0∞}
    (hg : ∀ i, RootComparison (g i)) :
    RootComparison (fun σ => ∑' i, g i (op.branch i σ)) := by
  intro X Y _ _ Φ hΦ ht ρ hp K L
  have b (i : ι) := hg i _ _ (op.branch i ∘ₗ Φ) ((op.isCP_branch i).comp hΦ)
    (MatrixMap.IsTNI.comp (fun _ h => op.trace_re_branch_apply_le i h) ht hΦ) hp K L
  simp only [LinearMap.comp_apply] at b
  exact (rpow_inv_two_tsum_le_of_le_add b).trans (add_le_add le_rfl (ENNReal.rpow_le_rpow
    (op.isCPTNIFamily.tsum_ofReal_trace_re_le
      (hΦ.posSemidef ((MatrixMap.isCP_conj _).posSemidef hp))) (by norm_num)))

end RootComparison

/-- One new squared discrepancy and the remaining depth share a Cauchy–Schwarz bound. -/
theorem root_step_le (d a b : ℝ≥0∞) :
    (d * b) ^ (2⁻¹ : ℝ) + a ^ (2⁻¹ : ℝ) ≤
      ((d + 1) * (a + b)) ^ (2⁻¹ : ℝ) := by
  have h := ENNReal.inner_le_Lp_mul_Lq Finset.univ
    (fun i : Bool => (if i then d else 1) ^ (2⁻¹ : ℝ))
    (fun i : Bool => (if i then b else a) ^ (2⁻¹ : ℝ)) Real.HolderConjugate.two_two
  simpa only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_div, rpow_inv_two_rpow_two,
    ENNReal.one_rpow, one_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹),
    add_comm b a] using h

end Quantum
