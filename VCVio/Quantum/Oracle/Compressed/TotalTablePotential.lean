/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.TotalTableProjector
import all VCVio.Quantum.Oracle.Compressed.TotalTable

/-!
# Uniform answer potential on a compressed total table

The range of the total-table isometry lies in the orthogonal complement of
the uniform answer direction at every cell, even beside an arbitrary register.
-/

public section

open Matrix
open scoped Kronecker
namespace Quantum

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]

/-- The uniform answer projector annihilates the compression of every total function. -/
theorem uniformAt_mul_compressAll_basisMatrix (x : X) :
    uniformAt Y x * (compressAll X Y * basisMatrix (Database.ofFun : (X → Y) → Database X Y)) =
      0 := by
  let V := compressAll X Y * basisMatrix (Database.ofFun : (X → Y) → Database X Y)
  have h : uniformAt Y x * (V * Vᴴ) = 0 := by
    unfold V
    rw [compressAll_mul_basisMatrix_ofFun_mul_conjTranspose, uniformAt, piKron_mul]
    ext i j
    rw [piKron_apply, Matrix.zero_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ x)
    simp only [Pi.mulSingle_eq_same, Matrix.mul_sub, Matrix.mul_one,
      isStarProjection_cellUniformProjector.isIdempotentElem.eq, sub_self, Matrix.zero_apply]
  have e : Vᴴ * V = 1 := conjTranspose_compressAll_mul_basisMatrix_mul_self
  exact calc
    uniformAt Y x * V = uniformAt Y x * (V * Vᴴ) * V := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc V, e, Matrix.mul_one]
    _ = 0 := by rw [h, Matrix.zero_mul]

/-- No uniform answer potential remains on any cell of a compressed total table. -/
theorem CompressedTotalTable.potential_uniformAt_eq_zero {A : Type*} [Fintype A]
    {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ} (h : CompressedTotalTable ρ) (x : X) :
    QuantumRuntime.potential (uniformAt Y x) ρ = 0 := by
  classical
  obtain ⟨σ, rfl⟩ := compressedTotalTable_iff.mp h
  rw [QuantumRuntime.potential, compressTotalTable, MatrixMap.amplifyLeft_conj,
    MatrixMap.amplifyLeft_conj, ← LinearMap.comp_apply, ← MatrixMap.conj_mul,
    ← mul_kronecker_mul, uniformAt_mul_compressAll_basisMatrix, kronecker_zero,
    MatrixMap.conj_apply, Matrix.zero_mul, Matrix.zero_mul, trace_zero, Complex.zero_re,
    ENNReal.ofReal_zero]

end Quantum
