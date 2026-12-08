/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import QuantumFoundations.DSubInstrument

/-!
# Weighted output states of a dependent subinstrument

`Quantum.DSubInstrument.branchWeight` sums a nonnegative weight over the output states of a
dependent subinstrument. A returned value contributes only its own branch, and an additive
weight distributes across the first instrument of a bind.
-/

public section

open Matrix
open scoped ENNReal ComplexOrder

namespace Quantum.DSubInstrument

variable {A : Type*} [Fintype A] {B C : Type*} {S : B → Type*} {T : C → Type*}
  [∀ b, Fintype (S b)] [∀ c, Fintype (T c)]

/-- Sum a nonnegative weight over the output states of an instrument. -/
noncomputable def branchWeight (p : DSubInstrument A B S)
    (w : ∀ b, Matrix (S b) (S b) ℂ → ℝ≥0∞) (ρ : Matrix A A ℂ) : ℝ≥0∞ :=
  ∑' b, w b (p.branch b ρ)

/-- The weight is the sum of the weights at each instrument output. -/
theorem branchWeight_eq_tsum (p : DSubInstrument A B S)
    (w : ∀ b, Matrix (S b) (S b) ℂ → ℝ≥0∞) (ρ : Matrix A A ℂ) :
    p.branchWeight w ρ = ∑' b, w b (p.branch b ρ) := by rw [branchWeight]

/-- Only the returned branch contributes when the weight vanishes at zero. -/
theorem branchWeight_ret (b : B)
    (w : ∀ b, Matrix (S b) (S b) ℂ → ℝ≥0∞) (zero : ∀ b, w b 0 = 0)
    (ρ : Matrix (S b) (S b) ℂ) :
    branchWeight (DSubInstrument.ret S b) w ρ = w b ρ := by
  rw [branchWeight, tsum_eq_single b]
  · rw [branch_ret_self, LinearMap.id_apply]
  · intro c hc
    rw [branch_ret_of_ne _ hc, LinearMap.zero_apply, zero]

/-- Additive output weights distribute across the first instrument of a bind. -/
theorem branchWeight_bind (p : DSubInstrument A B S)
    (q : ∀ b, DSubInstrument (S b) C T)
    (w : ∀ c, Matrix (T c) (T c) ℂ → ℝ≥0∞)
    (additive : ∀ c (g : B → Matrix (T c) (T c) ℂ), Summable g →
      (∀ b, (g b).PosSemidef) → w c (∑' b, g b) = ∑' b, w c (g b))
    {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) :
    branchWeight (p.bind q) w ρ = ∑' b, branchWeight (q b) w (p.branch b ρ) := by
  simp only [branchWeight, branch_bind_apply]
  rw [tsum_comm]
  refine tsum_congr fun c => additive c _ ?_ ?_
  · exact (p.isCPTNIFamily.comp_eval (fun b => (q b).isCPTNIFamily) c).summable_apply ρ
  · exact fun b => (q b).posSemidef_branch_apply c (p.posSemidef_branch_apply b hρ)

end Quantum.DSubInstrument
