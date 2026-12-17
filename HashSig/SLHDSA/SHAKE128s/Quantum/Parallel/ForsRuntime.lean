/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsBatch
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.QueryState
public import VCVio.Quantum.Oracle.Compressed.BatchFourier
import VCVio.Quantum.Foundations.TraceComparison
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.UnionQuery
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.QueryState

/-!
# Direct batches in the FORS coverage comparison

The mixed-state estimate applies to the additive oracle in the actual
compressed runtime. All lanes may be entangled with each other, the
database and the caller's private workspace.
-/

public section

namespace SLHDSA.SHAKE128s.AdaptiveFors.Batch
open Quantum Quantum.PhaseBatch Matrix ForsCoverage
open scoped ENNReal ComplexOrder Kronecker
noncomputable section

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  {κ : ℝ} (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures) (s : Finset X)

local notation "C" => X × AddChar Y ℂ
local notation "D" => Database X Y
local notation "B" => X × Y

/-- The Fourier blocks add in squared norm even when the addresses are in superposition. -/
theorem vector_active_le (hκ : κ ∈ Set.Icc 0 1) (k : ℕ) (v : (Fin k → B) × D → ℂ) :
    let w := kappaDatabaseScore κ parse τ n d s
    √(∑ j, w j.2 * ‖(sequence X Y (List.finRange k) *ᵥ v) j‖ ^ 2) ≤
      √(∑ j, w j.2 * ‖v j‖ ^ 2) +
      √(6 * (1 + κ) * meanCandidatePotential parse n d * ∑ j, ‖(activeFactor s k *ᵥ v) j‖ ^ 2) := by
  intro w
  let rate := 6 * (1 + κ) * meanCandidatePotential parse n d
  have hr : 0 ≤ rate := kappaRate_nonneg hκ parse n d
  have nn (j) : 0 ≤ w j := (kappaDatabaseScore_mem_Icc hκ ..).1
  rw [← transform_weight w, ← transform_weight w v,
    activeFactor_norm,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine sqrt_sum_le _ _ _
    (fun p => Finset.sum_nonneg fun j _ => mul_nonneg (nn _) (sq_nonneg _))
    (fun p => Finset.sum_nonneg fun j _ => mul_nonneg (nn _) (sq_nonneg _))
    (fun p => mul_nonneg hr (by positivity)) ?_
  intro p
  let slots := (List.finRange k).reverse.map p
  let z := fun j => (transform (Fin k) X Y *ᵥ v) (p,j)
  have e (j) := congrFun (sequence_fibre (List.finRange k) p v) j
  simp_rw [e]
  rw [mul_left_comm (6 * (1 + κ) * meanCandidatePotential parse n d)]
  exact score_le parse s (batchCharacter slots) z hκ τ n d

/-- The joint score on any mixed input charges only active eligible cells. -/
theorem liveScore_active_le (hκ : κ ∈ Set.Icc 0 1) (k : ℕ)
    {ρ : Matrix ((Fin k → B) × D) ((Fin k → B) × D) ℂ} (hp : ρ.PosSemidef) :
    let K := kappaDatabaseScoreFactor κ parse τ n d s
    (QuantumRuntime.potential K (((compressedRuntime X Y).batch.step ((), k)).branch () ρ)
      ) ^ (2⁻¹ : ℝ) ≤ (QuantumRuntime.potential K ρ) ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal (6 * (1 + κ) * meanCandidatePotential parse n d * activeWeight s ρ)
          ) ^ (2⁻¹ : ℝ) := by
  intro K
  let M := (1 : Matrix (Fin k → B) (Fin k → B) ℂ) ⊗ₖ K
  have nn db : 0 ≤ kappaDatabaseScore κ parse τ n d s db :=
    (kappaDatabaseScore_mem_Icc hκ ..).1
  have eval (v : (Fin k → B) × D → ℂ) :=
    sum_norm_sq_diagonal_mulVec _ nn v
  have b := MatrixMap.rpow_inv_two_trace_conj_le_add_of_mulVec
    (M * sequence X Y (List.finRange k)) M (activeFactor s k) _
    (kappaRate_nonneg hκ parse n d) (fun v => by
        rw [← mulVec_mulVec]
        unfold M K kappaDatabaseScoreFactor
        rw [eval, eval]
        exact vector_active_le parse τ n d s hκ k v) hp
  unfold QuantumRuntime.potential
  rw [branch_batch, MatrixMap.amplifyLeft_conj]
  rw [MatrixMap.conj_mul, LinearMap.comp_apply] at b
  exact b

/-- The joint score on any mixed input pays one ledger rate per slot in squared cost. -/
theorem liveScore_batch_le (hκ : κ ∈ Set.Icc 0 1) (k : ℕ)
    {ρ : Matrix ((Fin k → B) × D) ((Fin k → B) × D) ℂ} (hp : ρ.PosSemidef) :
    let K := kappaDatabaseScoreFactor κ parse τ n d s
    (QuantumRuntime.potential K (((compressedRuntime X Y).batch.step ((), k)).branch () ρ)
      ) ^ (2⁻¹ : ℝ) ≤ (QuantumRuntime.potential K ρ) ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal (6 * (1 + κ) * meanCandidatePotential parse n d * k * ρ.trace.re)
          ) ^ (2⁻¹ : ℝ) := by
  intro K
  refine (liveScore_active_le parse τ n d s hκ k hp).trans (add_le_add le_rfl ?_)
  rw [mul_assoc (6 * (1 + κ) * meanCandidatePotential parse n d) (k : ℝ)]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (activeWeight_le s hp) (kappaRate_nonneg hκ parse n d)))
      (by norm_num)

/-- Spectator registers and a caller-selected layout preserve the batch rate. -/
theorem liveScore_queryStep_le (hκ : κ ∈ Set.Icc 0 1) (k : ℕ) {A : QReg}
    (E : QReg) (ports : A ≃ (Fin k → B) × E)
    {ρ : Matrix (A × D) (A × D) ℂ} (hp : ρ.PosSemidef) :
    let K := kappaDatabaseScoreFactor κ parse τ n d s
    (QuantumRuntime.potential K
      (((compressedRuntime X Y).batch.queryStep ((), k) E ports).branch () ρ)) ^ (2⁻¹ : ℝ) ≤
      (QuantumRuntime.potential K ρ) ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal (6 * (1 + κ) * meanCandidatePotential parse n d * k * ρ.trace.re)
          ) ^ (2⁻¹ : ℝ) := by
  intro K
  apply (congrArg (fun t : ℝ≥0∞ => t ^ (2⁻¹ : ℝ))
    (QuantumRuntime.potential_queryStep (compressedRuntime X Y).batch K
      ((), k) E ports () ρ)).le.trans
  have b := liveScore_batch_le parse τ n d s hκ k (QuantumRuntime.posSemidef_callInput ports hp)
  dsimp only at b
  rw [QuantumRuntime.potential_callInput, QuantumRuntime.trace_callInput] at b
  exact b

end
end SLHDSA.SHAKE128s.AdaptiveFors.Batch
