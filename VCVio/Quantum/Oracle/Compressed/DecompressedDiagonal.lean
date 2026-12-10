/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.BasisRead
public import VCVio.Quantum.Oracle.Compressed.ReadoutDiagonal
public import VCVio.Quantum.Oracle.Compressed.TargetDatabase

/-!
# Diagonal operators in the decompressed basis

A weight `φ` on databases gives the operator `decompressedDiagonal φ = C · diag φ · C` on the
database register, where `C = compressAll` decompresses every cell. These operators commute with
one another and multiply pointwise (`decompressedDiagonal_mul`).

A query of the compressed oracle is diagonal in the decompressed basis: it commutes with every
`1 ⊗ decompressedDiagonal φ` (`commute_compressedOracle_decompressedDiagonal`). The good projector
of a target family commutes with `decompressedDiagonal φ` whenever `φ` reads only cells without a
target (`commute_goodProjector_decompressedDiagonal`). A basis read of one cell is itself a
decompressed-basis projector (`compressedBasisReadBlock_eq_decompressedDiagonal`).

Conjugating a joint state by `1 ⊗ decompressedDiagonal φ` scales the decompressed weight
`readoutDiag` of each database `f` by `‖φ f‖²` (`readoutDiag_conj_decompressedDiagonal`).
-/

public section

open Matrix
open scoped Kronecker

namespace Quantum

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The decompressed-basis diagonal operator of a weight on databases. -/
@[expose]
noncomputable def decompressedDiagonal (φ : Database X Y → ℂ) :
    Matrix (Database X Y) (Database X Y) ℂ :=
  compressAll X Y * diagonal φ * compressAll X Y

/-- Decompressed-basis diagonal operators multiply pointwise. -/
theorem decompressedDiagonal_mul [Nonempty Y] (ψ φ : Database X Y → ℂ) :
    decompressedDiagonal ψ * decompressedDiagonal φ = decompressedDiagonal (ψ * φ) := by
  have hC : compressAll X Y * compressAll X Y = 1 := compressAll_mul_self X Y
  simp only [decompressedDiagonal]
  calc compressAll X Y * diagonal ψ * compressAll X Y * (compressAll X Y * diagonal φ *
        compressAll X Y) = compressAll X Y * (diagonal ψ * (compressAll X Y * compressAll X Y) *
          diagonal φ) * compressAll X Y := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hC, Matrix.mul_one, diagonal_mul_diagonal]; rfl

/-- Decompressed-basis diagonal operators commute. -/
theorem commute_decompressedDiagonal [Nonempty Y] (ψ φ : Database X Y → ℂ) :
    Commute (decompressedDiagonal ψ) (decompressedDiagonal φ) := by
  rw [Commute, SemiconjBy, decompressedDiagonal_mul, decompressedDiagonal_mul, mul_comm]

private theorem commute_standardOracle_one_kronecker_diagonal [AddCommGroup Y]
    (φ : Database X Y → ℂ) :
    Commute (standardOracle X Y) ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ diagonal φ) := by
  rw [one_kronecker_diagonal, Commute, SemiconjBy]
  ext p p'
  rw [mul_diagonal, diagonal_mul, standardOracle_apply]
  split_ifs with h
  · subst h
    obtain ⟨m, D⟩ := p'
    simp only [standardOracleEquiv_apply, mul_one, one_mul]
  · simp

/-- **A query is diagonal in the decompressed basis.** The compressed oracle commutes with every
decompressed-basis diagonal operator on the database. -/
theorem commute_compressedOracle_decompressedDiagonal [AddCommGroup Y] [Nonempty Y]
    (φ : Database X Y → ℂ) :
    Commute (compressedOracle X Y)
      ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ decompressedDiagonal φ) := by
  set C := (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ compressAll X Y
  have hC : C * C = 1 := one_kronecker_compressAll_mul_self
  have hd : (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ decompressedDiagonal φ =
      C * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ diagonal φ) * C := by
    simp only [C, decompressedDiagonal, ← mul_kronecker_mul, Matrix.one_mul]
  have hs := commute_standardOracle_one_kronecker_diagonal (X := X) φ
  rw [hd, compressedOracle, Commute, SemiconjBy]
  change C * standardOracle X Y * C * (C * _ * C) = C * _ * C * (C * standardOracle X Y * C)
  calc C * standardOracle X Y * C * (C * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ diagonal φ) * C)
      = C * (standardOracle X Y * (C * C) * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ diagonal φ)) * C :=
        by simp only [Matrix.mul_assoc]
    _ = C * (((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ diagonal φ) * (C * C) * standardOracle X Y) * C :=
        by rw [hC, Matrix.mul_one, Matrix.mul_one, hs.eq]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- **The good projector is diagonal in the decompressed basis off its targets.** It commutes with
the decompressed-basis diagonal operator of a weight that reads only cells without a target. -/
theorem commute_goodProjector_decompressedDiagonal [Nonempty Y] (T : X → Option (Finset Y))
    (φ : Database X Y → ℂ) (hφ : ∀ D D' : Database X Y, (∀ j, T j = none → D j = D' j) →
      φ D = φ D') :
    Commute (goodProjector T) (decompressedDiagonal φ) := by
  set C := compressAll X Y
  have hC : C * C = 1 := compressAll_mul_self X Y
  set N := C * goodProjector T * C
  have hN : Commute N (diagonal φ) := by
    have hNe : N = piKron fun j => cellCompress Y * goodCell (T j) * cellCompress Y := by
      simp only [N, C, compressAll, goodProjector, piKron_mul]
    rw [Commute, SemiconjBy]
    ext D D'
    rw [mul_diagonal, diagonal_mul]
    by_cases h : ∀ j, T j = none → D j = D' j
    · rw [hφ D D' h, mul_comm]
    · push Not at h
      obtain ⟨j, hj, hne⟩ := h
      have hzero : N D D' = 0 := by
        rw [hNe, piKron_apply]
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        rw [hj, goodCell_none, Matrix.mul_one, cellCompress_mul_self, Matrix.one_apply_ne hne]
      rw [hzero, zero_mul, mul_zero]
  have hG : goodProjector T = C * N * C := by
    simp only [N, ← Matrix.mul_assoc, hC, Matrix.one_mul]
    rw [Matrix.mul_assoc, hC, Matrix.mul_one]
  rw [Commute, SemiconjBy, hG, decompressedDiagonal]
  change C * N * C * (C * diagonal φ * C) = C * diagonal φ * C * (C * N * C)
  calc C * N * C * (C * diagonal φ * C) = C * (N * (C * C) * diagonal φ) * C := by
        simp only [Matrix.mul_assoc]
    _ = C * (diagonal φ * (C * C) * N) * C := by rw [hC, Matrix.mul_one, Matrix.mul_one, hN.eq]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- **A basis read is a decompressed-basis projector.** The block of a basis read of cell `x` with
answer `y` is the decompressed-basis indicator of the databases whose value at `x` (absent read as
`0`) is `y`. -/
theorem compressedBasisReadBlock_eq_decompressedDiagonal [AddCommGroup Y] [Nonempty Y]
    (x : X) (y : Y) :
    compressedBasisReadBlock x y =
      decompressedDiagonal (fun D : Database X Y => if (D x).getD 0 = y then 1 else 0) := by
  have hC : compressAll X Y * compressAll X Y = 1 := compressAll_mul_self X Y
  have hinner : compressAll X Y * compressedBasisReadBlock x y * compressAll X Y =
      diagonal (fun D : Database X Y => if (D x).getD 0 = y then 1 else 0) := by
    rw [compressedBasisReadBlock_eq_piKron, compressAll, piKron_mul, piKron_mul,
      ← piKron_mulSingle_diagonal x (fun a : Option Y => if a.getD 0 = y then (1 : ℂ) else 0)]
    congr 1
    funext j
    by_cases hj : j = x
    · subst hj
      simp only [Pi.mulSingle_eq_same, ← Matrix.mul_assoc, cellCompress_mul_self,
        Matrix.one_mul]
      rw [Matrix.mul_assoc, cellCompress_mul_self, Matrix.mul_one]
    · simp [Pi.mulSingle_eq_of_ne hj, cellCompress_mul_self]
  rw [decompressedDiagonal, ← hinner]
  simp only [← Matrix.mul_assoc, hC, Matrix.one_mul]
  rw [Matrix.mul_assoc, hC, Matrix.mul_one]

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- **Conjugation scales the decompressed weights.** Conjugating a joint state by
`1 ⊗ decompressedDiagonal φ` multiplies the decompressed weight of each database `f` by
`‖φ f‖²`. -/
theorem readoutDiag_conj_decompressedDiagonal [Nonempty Y] (φ : Database X Y → ℂ)
    (ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ) (f : Database X Y) :
    readoutDiag (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ decompressedDiagonal φ) ρ) f =
      Complex.normSq (φ f) * readoutDiag ρ f := by
  set C := (1 : Matrix A A ℂ) ⊗ₖ compressAll X Y
  set M := MatrixMap.conj C ρ
  set K := (1 : Matrix A A ℂ) ⊗ₖ decompressedDiagonal φ
  have hmul : C * K = diagonal (fun i : A × Database X Y => φ i.2) * C := by
    simp only [C, K, ← one_kronecker_diagonal, ← mul_kronecker_mul, Matrix.one_mul]
    congr 1
    rw [decompressedDiagonal, ← Matrix.mul_assoc, ← Matrix.mul_assoc, compressAll_mul_self,
      Matrix.one_mul]
  have hconj : MatrixMap.conj C (MatrixMap.conj K ρ) =
      diagonal (fun i : A × Database X Y => φ i.2) * M *
        (diagonal (fun i : A × Database X Y => φ i.2))ᴴ := by
    have hre : C * (K * ρ * Kᴴ) * Cᴴ = (C * K) * ρ * (C * K)ᴴ := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [MatrixMap.conj_apply, MatrixMap.conj_apply, hre, hmul, conjTranspose_mul]
    simp only [M, MatrixMap.conj_apply, Matrix.mul_assoc]
  rw [readoutDiag, hconj, readoutDiag, Complex.re_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul]
  simp only [Pi.star_apply, RCLike.star_def]
  rw [mul_comm (φ f), mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
    Complex.sq_norm, Complex.re_mul_ofReal, mul_comm]

/-- **A decompressed-basis indicator reads the decompressed weights.** The trace of a joint state
conjugated by the decompressed-basis indicator of a predicate `p` is the total decompressed weight
of the databases satisfying `p`. -/
theorem re_trace_conj_decompressedDiagonal_indicator [Nonempty Y] (p : Database X Y → Prop)
    [DecidablePred p] (ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ) :
    (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ
        decompressedDiagonal (fun f => if p f then 1 else 0)) ρ).trace.re =
      ∑ f, if p f then readoutDiag ρ f else 0 := by
  rw [← re_trace_conj_readoutKraus_eq_sum]
  have hK : (1 : Matrix A A ℂ) ⊗ₖ decompressedDiagonal (fun f => if p f then 1 else 0) =
      ((1 : Matrix A A ℂ) ⊗ₖ compressAll X Y) * ((1 : Matrix A A ℂ) ⊗ₖ readoutKraus p) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, decompressedDiagonal, readoutKraus,
      Matrix.mul_assoc]
  have hU : ((1 : Matrix A A ℂ) ⊗ₖ compressAll X Y)ᴴ * ((1 : Matrix A A ℂ) ⊗ₖ compressAll X Y) =
      1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_compressAll,
      ← mul_kronecker_mul, Matrix.one_mul, compressAll_mul_self, one_kronecker_one]
  set U := (1 : Matrix A A ℂ) ⊗ₖ compressAll X Y
  set K := (1 : Matrix A A ℂ) ⊗ₖ readoutKraus p
  have hsplit : (U * K) * ρ * (U * K)ᴴ = U * (K * ρ * Kᴴ) * Uᴴ := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [hK, MatrixMap.conj_apply, MatrixMap.conj_apply, hsplit, trace_mul_comm,
    ← Matrix.mul_assoc, hU, Matrix.one_mul]

end Quantum
