/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsSigning
public import VCVio.Quantum.Oracle.Compressed.BatchTransition
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Occupancy
import all VCVio.Quantum.Oracle.Compressed.PhaseBatch
import all VCVio.Quantum.Foundations.TraceComparison

/-!
# Active occupancy reserve in a response Fourier block

An inactive address retains its occupied mass exactly. Each remaining
address costs at most one unit of mass. Disjoint masks can consequently
share the same batch width budget with the good-projector transition.
-/

public section
open Quantum Quantum.PhaseBatch Matrix
open scoped ENNReal Kronecker ComplexOrder
namespace SLHDSA.SHAKE128s.AdaptiveFors.Batch
open QuantumRuntime

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [AddCommGroup Y] (s : Finset X)
local notation "D" => Database X Y
local notation "B" => X × Y

private theorem inactive_mass (χ : X → AddChar Y ℂ) (x : X) (hx : χ x = 0)
    (v : D → ℂ) :
    ∑ d, (if (d x).isSome then (1:ℝ) else 0) * ‖(action χ *ᵥ v) d‖ ^ 2 =
      ∑ d, (if (d x).isSome then (1:ℝ) else 0) * ‖v d‖ ^ 2 := by
  let w := fun d : D => if (d x).isSome then v d else 0
  have eq (d : D) : (action χ *ᵥ w) d = if (d x).isSome then (action χ *ᵥ v) d else 0 := by
    split
    · next hd =>
      have z := PhaseBatch.fixed χ x hx (w - v) («D» := d)
        (fun e he => by simp [w, he, hd])
      rwa [mulVec_sub, Pi.sub_apply, sub_eq_zero] at z
    · next hd => exact PhaseBatch.fixed χ x hx w («D» := d) (fun e he => by simp [w, he, hd])
  have b := mass_action χ w
  simp only [mass, eq] at b
  simpa only [w, apply_ite norm, norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0),
    ite_mul, one_mul, zero_mul] using b

private theorem occupancy_action (χ : X → AddChar Y ℂ) (v : D → ℂ) :
    ∑ d, occupiedCount s d * ‖(action χ *ᵥ v) d‖ ^ 2 ≤
      (∑ d, occupiedCount s d * ‖v d‖ ^ 2) + (active s χ).card * mass v := by
  classical
  simp only [occupiedCount, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := s)
    (f := fun d x => (if (d x).isSome then (1:ℝ) else 0) * ‖v d‖ ^ 2)]
  have count : (active s χ).card * mass v =
      ∑ x ∈ s, if χ x ≠ 0 then mass v else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [count, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : χ x = 0
  · rw [inactive_mass χ x hx, ite_eq_right (not_not.mpr hx), add_zero]
  rw [ite_eq_left hx]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [← mass_action χ v, mass]
  exact Finset.sum_le_sum fun d _ => by split <;> simp

omit [AddCommGroup Y] in
private theorem factor_weight {k : ℕ} (v : (Fin k → B) × D → ℂ) :
    ∑ j, ‖(((1 : Matrix (Fin k → B) (Fin k → B) ℂ) ⊗ₖ occupancyFactor s) *ᵥ v) j‖ ^ 2 =
      ∑ j, occupiedCount s j.2 * ‖v j‖ ^ 2 := by
  rw [occupancyFactor, ← diagonal_one, diagonal_kronecker_diagonal]
  refine Finset.sum_congr rfl fun j _ => ?_
  have nn : 0 ≤ occupiedCount s j.2 := by unfold occupiedCount; positivity
  rw [mulVec_diagonal, one_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt nn]

/-- The batch increases the occupancy potential of mask `s` by at most `activeWeight s ρ`. Only
distinct addresses with nonzero net character contribute. -/
theorem occupancy_active_le {k : ℕ}
    {ρ : Matrix ((Fin k → B) × D) ((Fin k → B) × D) ℂ} (hp : ρ.PosSemidef) :
    potential (occupancyFactor s) (((compressedRuntime X Y).batch.step ((), k)).branch () ρ) ≤
      potential (occupancyFactor s) ρ + ENNReal.ofReal (activeWeight s ρ) := by
  erw [potential, potential, branch_batch, MatrixMap.amplifyLeft_conj,
    ← LinearMap.comp_apply, ← MatrixMap.conj_mul]
  refine MatrixMap.trace_conj_le_add_of_mulVec _ _ (activeFactor s k) (fun v => ?_) hp
  rw [← mulVec_mulVec, factor_weight, factor_weight, ← transform_weight (occupiedCount s),
    ← transform_weight (occupiedCount s) v, activeFactor_norm,
    Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  simp_rw [fun d => congrFun (sequence_fibre (List.finRange k) p v) d]
  exact occupancy_action s _ _

private theorem active_union {t : Finset X} (dis : Disjoint s t) {k : ℕ}
    {ρ : Matrix ((Fin k → B) × D) ((Fin k → B) × D) ℂ} (hp : ρ.PosSemidef) :
    activeWeight (s ∪ t) ρ = activeWeight s ρ + activeWeight t ρ := by
  obtain ⟨ket, eq⟩ := MatrixMap.exists_eq_sum_vecMulVec hp
  unfold activeWeight
  simp only [eq, map_sum, Matrix.trace_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [MatrixMap.conj_apply, Matrix.trace_mul_vecMulVec_mul_conjTranspose_re,
    activeFactor_norm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have add : activeCount (s ∪ t) p = activeCount s p + activeCount t p := by
    unfold activeCount active
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (dis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  rw [add, Nat.cast_add, add_mul]

/-- Two disjoint masks share a single point budget, including an arbitrary
spectator register in the caller's workspace. -/
theorem joint_active_le {t : Finset X} (dis : Disjoint s t) {k : ℕ} {A : QReg}
    (E : QReg) (ports : A ≃ (Fin k → B) × E)
    {ρ : Matrix (A × D) (A × D) ℂ} (hp : ρ.PosSemidef) :
    let σ := callInput ports D ρ
    ENNReal.ofReal (activeWeight s σ) + ENNReal.ofReal (activeWeight t σ) ≤
      k * ENNReal.ofReal ρ.trace.re := by
  intro σ
  have pos := posSemidef_callInput ports hp
  have nn (m : Finset X) : 0 ≤ activeWeight m σ := by
    unfold activeWeight
    rw [MatrixMap.conj_apply]
    exact (pos.mul_mul_conjTranspose_same _).trace_re_nonneg
  rw [← ENNReal.ofReal_add (nn s) (nn t), ← active_union s dis pos]
  have h := activeWeight_le (s ∪ t) pos
  rw [trace_callInput] at h
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

end SLHDSA.SHAKE128s.AdaptiveFors.Batch
