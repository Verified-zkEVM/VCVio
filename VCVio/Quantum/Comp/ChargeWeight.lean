/-
Copyright (c) 2026 Quang Dao, Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Alexander Hicks
-/

module
public import VCVio.Quantum.Comp.RoundBound

/-!
# Query weights under pathwise port charges

A pathwise port-charge budget `QuantumComp.IsQueryChargeBound` bounds the sum of all query
weights whenever a call's weight is at most its charge times its input trace. The proof follows
the residual budget along adaptive branches, preserving arbitrary mixed or subnormalized states
and trace loss.

For batches, charging the width gives a total-point bound without adding per-port maxima.
Zero-width calls may occur without consuming points; their bounded query weight is zero.
-/

public section

open IPFunctor Matrix
open scoped ENNReal ComplexOrder

universe u v u₁ v₁ w

namespace Quantum

namespace QuantumRuntime

variable {L : LocalSig.{u, v}} {spec : QuantumOracleSpec.{u₁, v₁}}
  (R : QuantumRuntime spec) (I : L.Interp) {W : QReg → Type w} {A : QReg}

/-- A pathwise port-charge budget bounds all call weights by budget times input trace.
The estimate uses the charge of each actual call and permits zero-charge calls. -/
theorem totalWeight_le_of_isQueryChargeBound (c : spec.Port → ℕ)
    {w : ∀ i, Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ → ℝ≥0∞}
    (hw : ∀ i σ, σ.PosSemidef → w i σ ≤ c i * ENNReal.ofReal σ.trace.re)
    {x : QuantumComp L spec W A} {n : ℕ} (hx : x.IsQueryChargeBound c n)
    {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρ : ρ.PosSemidef) :
    R.totalWeight I w x ρ ≤ n * ENNReal.ofReal ρ.trace.re := by
  induction x using QuantumComp.inductionOn generalizing n with
  | pure _ _ => simp
  | primBind _ o next ih =>
    rw [QuantumComp.isQueryChargeBound_primBind_iff] at hx
    rw [totalWeight_primBind]
    refine (tsum_le_tsum fun b ↦
      ih b (hx b) (((I o).frame R.D).posSemidef_branch_apply b hρ)).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul le_rfl
      (((I o).frame R.D).isCPTNIFamily.tsum_ofReal_trace_re_le hρ) bot_le bot_le
  | queryBind _ i E e next ih =>
    rw [QuantumComp.isQueryChargeBound_queryBind_iff] at hx
    rw [totalWeight_queryBind]
    refine (add_le_add (hw i _ (posSemidef_callInput e hρ))
      (tsum_le_tsum fun r ↦
        ih r (hx.2 r) ((R.queryStep i E e).posSemidef_branch_apply r hρ))).trans ?_
    rw [trace_callInput, ENNReal.tsum_mul_left]
    calc
      _ ≤ (c i : ℝ≥0∞) * ENNReal.ofReal ρ.trace.re +
          (n - c i : ℕ) * ENNReal.ofReal ρ.trace.re := by
        gcongr
        exact (R.queryStep i E e).isCPTNIFamily.tsum_ofReal_trace_re_le hρ
      _ = _ := by rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hx.1]

/-- A total-point budget bounds all weights of an adaptive batch program when a width-`k`
call has weight at most `k` times its input trace. -/
theorem totalWeight_le_of_isPointBound {P : Type*} {In : P → QReg}
    (R : QuantumRuntime (uBatchSpec P In))
    {w : ∀ i, Matrix ((uBatchSpec P In).In i × R.D)
      ((uBatchSpec P In).In i × R.D) ℂ → ℝ≥0∞}
    (hw : ∀ i σ, σ.PosSemidef → w i σ ≤ i.2 * ENNReal.ofReal σ.trace.re)
    {x : QuantumComp L (uBatchSpec P In) W A} {n : ℕ} (hx : x.IsPointBound n)
    {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρ : ρ.PosSemidef) :
    R.totalWeight I w x ρ ≤ n * ENNReal.ofReal ρ.trace.re :=
  R.totalWeight_le_of_isQueryChargeBound I (fun ik ↦ ik.2) hw
    ((QuantumComp.isQueryChargeBound_width_iff x n).mpr hx) hρ

end QuantumRuntime
end Quantum
