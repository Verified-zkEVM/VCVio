/-
Copyright (c) 2026 Edgars Nemše, playfaculty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: playfaculty, Edgars Nemše
-/

module

public import VCVio.Quantum.Oracle.Model
import VCVio.Quantum.Comp.Potential
import VCVio.Quantum.Oracle.Compressed.Equivalence

/-!
# Multi-target QROM preimage bound via the compressed oracle

This Lean module proves a concrete multi-target preimage bound for `q`-query quantum
random-oracle adversaries. For any finite target set `S : Finset Y`, outputting an input `a : X`
with `H a ∈ S` under a uniform random function `H : X → Y` has probability at most
`8 * |S| * (q + 1) ^ 2 / |Y|` (`Quantum.qromEvalDistMap₂_preimage_le`).

The proof proceeds in three stages:
1. One-cell positive-semidefinite bounds control both the decompression leak onto `S` and the
   cell-compression commutator by `2 * |S| / |Y|`.
2. Lifting the cell commutator through `compressedOracle_eq_controlled` yields an operator bound
   of `8 * |S| / |Y|` on the squared commutator of the database target projector with the
   compressed oracle.
3. Combining `QuantumRuntime.rpow_inv_two_eventWeight_le_commutators` across `q` queries with
   `VCVio.Quantum.Oracle.Compressed.Equivalence` and Minkowski addition gives the quadratic bound.

## References

* M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum Indifferentiability*,
  CRYPTO 2019 (IACR ePrint 2018/276).
-/

public section

open MeasureTheory Matrix Quantum
open scoped ENNReal Kronecker ComplexOrder

namespace QromPreimageBound

/-! ## Elementary PSD and block-matrix helpers -/

private theorem posSemidef_one_kronecker {M N : Type*} [DecidableEq M]
    {A : Matrix N N ℂ} (hA : A.PosSemidef) :
    ((1 : Matrix M M ℂ) ⊗ₖ A).PosSemidef := by
  have h : (1 : Matrix M M ℂ) ⊗ₖ A =
      (blockDiagonal fun _ : M ↦ A).submatrix Prod.swap Prod.swap := by
    ext ⟨m, n⟩ ⟨m', n'⟩
    by_cases hm : m = m' <;> simp [blockDiagonal_apply, hm]
  rw [h]
  exact (posSemidef_blockDiagonal fun _ ↦ hA).submatrix Prod.swap

private theorem posSemidef_two_mul_add_sub_add {J O : Type*} [Fintype O]
    (A B : Matrix O J ℂ) :
    ((2 : ℝ) • (Aᴴ * A + Bᴴ * B) - (A + B)ᴴ * (A + B)).PosSemidef := by
  have h : (2 : ℝ) • (Aᴴ * A + Bᴴ * B) - (A + B)ᴴ * (A + B) = (A - B)ᴴ * (A - B) := by
    simp only [conjTranspose_add, conjTranspose_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, two_smul]
    abel
  rw [h]
  exact posSemidef_conjTranspose_mul_self (A - B)

private theorem one_sub_proj_eq_gram {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hH : Pᴴ = P) (hI : P * P = P) :
    (1 : Matrix n n ℂ) - P = (1 - P)ᴴ * (1 - P) := by
  simp only [conjTranspose_sub, conjTranspose_one, hH, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, hI, sub_self, sub_zero]

private theorem proj_comp_sum {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hH : Pᴴ = P) (hI : P * P = P) :
    (1 - P)ᴴ * (1 - P) + Pᴴ * P = 1 := by
  rw [← one_sub_proj_eq_gram hH hI, hH, hI, sub_add_cancel]

private theorem posSemidef_sub_conj_proj_compl {n : Type*} [Fintype n] [DecidableEq n]
    {P A : Matrix n n ℂ} {r : ℝ} (hr : 0 ≤ r) (hH : Pᴴ = P) (hI : P * P = P)
    (hA : (r • (1 : Matrix n n ℂ) - A).PosSemidef) :
    (r • (1 : Matrix n n ℂ) - (1 - P)ᴴ * A * (1 - P)).PosSemidef := by
  have h1 := hA.conjTranspose_mul_mul_same (1 - P)
  have h2 : (r • (Pᴴ * P)).PosSemidef := (posSemidef_conjTranspose_mul_self P).smul hr
  have heq : (1 - P)ᴴ * (r • (1 : Matrix n n ℂ) - A) * (1 - P) + r • (Pᴴ * P) =
      r • (1 : Matrix n n ℂ) - (1 - P)ᴴ * A * (1 - P) := by
    have hcomp : r • ((1 - P)ᴴ * (1 - P)) + r • (Pᴴ * P) = r • (1 : Matrix n n ℂ) := by
      rw [← smul_add, proj_comp_sum hH hI]
    rw [Matrix.mul_sub (1 - P)ᴴ, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      ← hcomp]
    abel
  rw [← heq]
  exact h1.add h2

private theorem one_kronecker_sub {M N : Type*} [DecidableEq M]
    (A B : Matrix N N ℂ) :
    (1 : Matrix M M ℂ) ⊗ₖ (A - B) = (1 ⊗ₖ A) - (1 ⊗ₖ B) := by
  ext ⟨m, n⟩ ⟨m', n'⟩
  simp [kroneckerMap_apply, mul_sub]

private def liftBlocks {J M B : Type*} [DecidableEq B] (e : J ≃ M × B)
    (A : B → Matrix M M ℂ) : Matrix J J ℂ :=
  (blockDiagonal A).submatrix e e

private theorem liftBlocks_sub {J M B : Type*} [DecidableEq B] (e : J ≃ M × B)
    (A C : B → Matrix M M ℂ) :
    liftBlocks e (A - C) = liftBlocks e A - liftBlocks e C := by
  simp only [liftBlocks, blockDiagonal_sub, submatrix_sub]
  rfl

private theorem liftBlocks_smul {J M B : Type*} [DecidableEq B] (e : J ≃ M × B) (r : ℝ)
    (A : B → Matrix M M ℂ) :
    liftBlocks e (r • A) = r • liftBlocks e A := by
  simp only [liftBlocks, blockDiagonal_smul, submatrix_smul]
  rfl

private theorem liftBlocks_mul {J M B : Type*} [Fintype J] [Fintype M] [Finite B] [DecidableEq B]
    (e : J ≃ M × B) (A C : B → Matrix M M ℂ) :
    liftBlocks e (A * C) = liftBlocks e A * liftBlocks e C := by
  let := Fintype.ofFinite B
  change (blockDiagonal (fun b ↦ A b * C b)).submatrix e e = _
  rw [blockDiagonal_mul, submatrix_mul _ _ e e e e.bijective]
  rfl

private theorem liftBlocks_one {J M B : Type*} [DecidableEq J] [DecidableEq M] [DecidableEq B]
    (e : J ≃ M × B) : liftBlocks e 1 = 1 := by
  simp only [liftBlocks, blockDiagonal_one, submatrix_one_equiv]

private theorem liftBlocks_adjoint {J M B : Type*} [DecidableEq B] (e : J ≃ M × B)
    (A : B → Matrix M M ℂ) :
    liftBlocks e (fun b ↦ (A b)ᴴ) = (liftBlocks e A)ᴴ := by
  simp only [liftBlocks, ← blockDiagonal_conjTranspose, conjTranspose_submatrix]

private theorem posSemidef_liftBlocks {J M B : Type*} [DecidableEq B] (e : J ≃ M × B)
    {A : B → Matrix M M ℂ} (hA : ∀ b, (A b).PosSemidef) : (liftBlocks e A).PosSemidef :=
  (posSemidef_blockDiagonal hA).submatrix e

private theorem posSemidef_smul_one_sub_of_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) {c μ : ℝ} (hμ : 0 < μ) (hcμ : c ≤ μ)
    (hsq : M * M = c • M) :
    (μ • (1 : Matrix n n ℂ) - M).PosSemidef := by
  have hMH : Mᴴ = M := hM.isHermitian
  have heq : μ • (1 : Matrix n n ℂ) - M =
      μ⁻¹ • ((μ • (1 : Matrix n n ℂ) - M)ᴴ * (μ • 1 - M)) + ((μ - c) / μ) • M := by
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hMH,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, hsq]
    simp only [Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
      star_trivial]
    have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
    push_cast
    field_simp [hμc]
    ring
  rw [heq]
  exact ((posSemidef_conjTranspose_mul_self _).smul (inv_nonneg.mpr hμ.le)).add
    (hM.smul (div_nonneg (sub_nonneg.mpr hcμ) hμ.le))

/-! ## One-cell compression bounds for a target set `S` -/

section OneCell

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

private noncomputable def cellDelta (Y : Type*) [Fintype Y] : Option Y → ℂ
  | none => 1
  | some _ => -cellAmp Y

omit [DecidableEq Y] in
private theorem star_cellDelta (u : Option Y) : star (cellDelta Y u) = cellDelta Y u := by
  cases u with
  | none => simp [cellDelta]
  | some _ => simp [cellDelta]

private noncomputable def cellRankOne (Y : Type*) [Fintype Y] : Matrix (Option Y) (Option Y) ℂ :=
  Matrix.vecMulVec (cellDelta Y) (cellDelta Y)

private theorem cellCompress_eq_one_sub_cellRankOne :
    cellCompress Y = 1 - cellRankOne Y := by
  ext u v
  rcases u with _ | y <;> rcases v with _ | y' <;>
    simp [cellRankOne, cellDelta, Matrix.vecMulVec_apply, Matrix.one_apply, cellAmp_mul_self]

private noncomputable def cellTargetProj (S : Finset Y) : Matrix (Option Y) (Option Y) ℂ :=
  diagonal fun u ↦ if ∃ y ∈ S, u = some y then 1 else 0

omit [Fintype Y] in
private theorem conjTranspose_cellTargetProj (S : Finset Y) :
    (cellTargetProj S)ᴴ = cellTargetProj S := by
  rw [cellTargetProj, diagonal_conjTranspose]
  congr 1
  funext u
  simp only [Pi.star_apply]
  split_ifs <;> simp

private theorem cellTargetProj_mul_self (S : Finset Y) :
    cellTargetProj S * cellTargetProj S = cellTargetProj S := by
  rw [cellTargetProj, diagonal_mul_diagonal]
  congr 1
  funext u
  split_ifs <;> simp

private noncomputable def cellDeltaIn (S : Finset Y) : Option Y → ℂ :=
  fun u ↦ if ∃ y ∈ S, u = some y then cellDelta Y u else 0

private noncomputable def cellDeltaOut (S : Finset Y) : Option Y → ℂ :=
  fun u ↦ if ∃ y ∈ S, u = some y then 0 else cellDelta Y u

private theorem star_cellDeltaIn (S : Finset Y) (u : Option Y) :
    star (cellDeltaIn S u) = cellDeltaIn S u := by
  unfold cellDeltaIn
  split_ifs <;> simp [star_cellDelta]

private theorem star_cellDeltaOut (S : Finset Y) (u : Option Y) :
    star (cellDeltaOut S u) = cellDeltaOut S u := by
  unfold cellDeltaOut
  split_ifs <;> simp [star_cellDelta]

private theorem sum_cellDeltaIn_mul_cellDeltaOut (S : Finset Y) :
    ∑ u : Option Y, cellDeltaIn S u * cellDeltaOut S u = 0 := by
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  unfold cellDeltaIn cellDeltaOut
  split_ifs <;> simp

private theorem sum_cellDeltaIn_sq (S : Finset Y) :
    ∑ u : Option Y, cellDeltaIn S u * cellDeltaIn S u =
      ((S.card : ℝ) / (Fintype.card Y : ℝ) : ℂ) := by
  rw [Fintype.sum_option]
  have hnone : cellDeltaIn S none = 0 := by simp [cellDeltaIn]
  rw [hnone, zero_mul, zero_add]
  have hterm (y : Y) : cellDeltaIn S (some y) * cellDeltaIn S (some y) =
      if y ∈ S then (Fintype.card Y : ℂ)⁻¹ else 0 := by
    by_cases hy : y ∈ S
    · simp [cellDeltaIn, hy, cellDelta, cellAmp_mul_self]
    · simp [cellDeltaIn, hy]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  push_cast
  ring

private theorem sum_cellDeltaOut_sq [Nonempty Y] (S : Finset Y) :
    ∑ u : Option Y, cellDeltaOut S u * cellDeltaOut S u =
      (((2 : ℝ) - (S.card : ℝ) / (Fintype.card Y : ℝ)) : ℂ) := by
  have hN : (Fintype.card Y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htot : ∑ u : Option Y, cellDelta Y u * cellDelta Y u = 2 := by
    rw [Fintype.sum_option]
    simp only [cellDelta, mul_one, neg_mul_neg, cellAmp_mul_self, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hN]
    norm_num
  have hsplit : ∀ u : Option Y,
      cellDelta Y u * cellDelta Y u =
        cellDeltaIn S u * cellDeltaIn S u + cellDeltaOut S u * cellDeltaOut S u := by
    intro u
    unfold cellDeltaIn cellDeltaOut
    split_ifs <;> simp
  have hsum : ∑ u : Option Y, cellDelta Y u * cellDelta Y u =
      (∑ u : Option Y, cellDeltaIn S u * cellDeltaIn S u) +
        (∑ u : Option Y, cellDeltaOut S u * cellDeltaOut S u) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ hsplit u
  rw [htot, sum_cellDeltaIn_sq] at hsum
  push_cast at hsum ⊢
  linear_combination -hsum

private theorem cellTargetProj_mul_cellCompress_mul_compl (S : Finset Y) :
    cellTargetProj S * cellCompress Y * (1 - cellTargetProj S) =
      -Matrix.vecMulVec (cellDeltaIn S) (cellDeltaOut S) := by
  rw [cellCompress_eq_one_sub_cellRankOne, Matrix.mul_sub (cellTargetProj S), Matrix.mul_one,
    Matrix.sub_mul]
  have h0 : cellTargetProj S * (1 - cellTargetProj S) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, cellTargetProj_mul_self, sub_self]
  rw [h0, zero_sub]
  congr 1
  ext u v
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, cellTargetProj, diagonal_mul, mul_diagonal]
  simp only [cellRankOne, Matrix.vecMulVec_apply, cellDeltaIn, cellDeltaOut]
  by_cases hu : ∃ y ∈ S, u = some y <;> by_cases hv : ∃ y ∈ S, v = some y <;>
    simp [hu, hv, Matrix.vecMulVec_apply]

private theorem commutator_cellTargetProj_cellCompress (S : Finset Y) :
    cellTargetProj S * cellCompress Y - cellCompress Y * cellTargetProj S =
      Matrix.vecMulVec (cellDeltaOut S) (cellDeltaIn S) -
        Matrix.vecMulVec (cellDeltaIn S) (cellDeltaOut S) := by
  rw [cellCompress_eq_one_sub_cellRankOne, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul]
  have hsub : cellTargetProj S - cellTargetProj S * cellRankOne Y -
      (cellTargetProj S - cellRankOne Y * cellTargetProj S) =
      cellRankOne Y * cellTargetProj S - cellTargetProj S * cellRankOne Y := by abel
  rw [hsub]
  ext u v
  rw [Matrix.sub_apply, Matrix.sub_apply, cellTargetProj, mul_diagonal, diagonal_mul]
  simp only [cellRankOne, Matrix.vecMulVec_apply, cellDeltaIn, cellDeltaOut]
  by_cases hu : ∃ y ∈ S, u = some y <;> by_cases hv : ∃ y ∈ S, v = some y <;> simp [hu, hv]

private theorem gram_vecMulVec_real {n : Type*} [Fintype n] (a b : n → ℂ)
    (ha : ∀ i, star (a i) = a i) (hb : ∀ i, star (b i) = b i) :
    (Matrix.vecMulVec a b)ᴴ * Matrix.vecMulVec a b =
      (∑ i, a i * a i) • Matrix.vecMulVec b b := by
  ext u v
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
    star_mul', ha, hb, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  ring

private theorem mul_vecMulVec_real {n : Type*} [Fintype n] (a b c d : n → ℂ) :
    Matrix.vecMulVec a b * Matrix.vecMulVec c d =
      (∑ i, b i * c i) • Matrix.vecMulVec a d := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  ring

private theorem posSemidef_cell_decompress [Nonempty Y] (S : Finset Y) :
    (((2 : ℝ) * S.card / Fintype.card Y) • (1 : Matrix (Option Y) (Option Y) ℂ) -
      (cellTargetProj S * cellCompress Y * (1 - cellTargetProj S))ᴴ *
        (cellTargetProj S * cellCompress Y * (1 - cellTargetProj S))).PosSemidef := by
  rw [cellTargetProj_mul_cellCompress_mul_compl, conjTranspose_neg, neg_mul_neg,
    gram_vecMulVec_real _ _ (star_cellDeltaIn S) (star_cellDeltaOut S), sum_cellDeltaIn_sq]
  let G₀ : Matrix (Option Y) (Option Y) ℂ := Matrix.vecMulVec (cellDeltaOut S) (cellDeltaOut S)
  have hG₀_psd : G₀.PosSemidef := by
    have heq : G₀ = Matrix.vecMulVec (cellDeltaOut S) (star (cellDeltaOut S)) := by
      dsimp only [G₀]; congr 1; funext u; exact (star_cellDeltaOut S u).symm
    rw [heq]
    exact posSemidef_vecMulVec_self_star _
  have hcard_le : (S.card : ℝ) / Fintype.card Y ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
    exact_mod_cast Finset.card_le_univ S
  have hc_nonneg : 0 ≤ (2 : ℝ) - (S.card : ℝ) / Fintype.card Y := by linarith
  have hc_le : (2 : ℝ) - (S.card : ℝ) / Fintype.card Y ≤ 2 := by
    have : (0 : ℝ) ≤ (S.card : ℝ) / Fintype.card Y := by positivity
    linarith
  have hG₀_sq : G₀ * G₀ = ((2 : ℝ) - (S.card : ℝ) / Fintype.card Y) • G₀ := by
    dsimp only [G₀]
    rw [mul_vecMulVec_real, sum_cellDeltaOut_sq]
    ext u v
    simp [Complex.real_smul]
  have h2G₀ : ((2 : ℝ) • (1 : Matrix (Option Y) (Option Y) ℂ) - G₀).PosSemidef :=
    posSemidef_smul_one_sub_of_mul_self hG₀_psd (by norm_num) hc_le hG₀_sq
  have hscaled := h2G₀.smul (show (0 : ℝ) ≤ (S.card : ℝ) / Fintype.card Y by positivity)
  convert hscaled using 1
  rw [smul_sub, smul_smul]
  congr 1
  · congr 1; ring
  · ext u v; simp [G₀, Complex.real_smul]

private theorem posSemidef_cell_commutator [Nonempty Y] (S : Finset Y) :
    (((2 : ℝ) * S.card / Fintype.card Y) • (1 : Matrix (Option Y) (Option Y) ℂ) -
      (cellTargetProj S * cellCompress Y - cellCompress Y * cellTargetProj S)ᴴ *
        (cellTargetProj S * cellCompress Y - cellCompress Y * cellTargetProj S)).PosSemidef := by
  by_cases hS : S.card = 0
  · have hSe : S = ∅ := Finset.card_eq_zero.mp hS
    subst hSe
    have hP0 : cellTargetProj (∅ : Finset Y) = 0 := by
      rw [cellTargetProj, diagonal_eq_zero]
      funext u
      simp
    simp [hP0, PosSemidef.zero]
  · have hNpos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
    have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
    set b : ℝ := (S.card : ℝ) / Fintype.card Y
    set c : ℝ := 2 - b
    have hb_pos : 0 < b := div_pos hSpos hNpos
    have hb_le : b ≤ 1 := by
      rw [div_le_one hNpos]
      exact_mod_cast Finset.card_le_univ S
    have hc_nonneg : 0 ≤ c := by linarith
    have hc_le : c ≤ 2 := by linarith
    let K := cellTargetProj S * cellCompress Y - cellCompress Y * cellTargetProj S
    let G₁ := Matrix.vecMulVec (cellDeltaIn S) (cellDeltaIn S)
    let G₀ := Matrix.vecMulVec (cellDeltaOut S) (cellDeltaOut S)
    have hgram : Kᴴ * K = c • G₁ + b • G₀ := by
      have hK := commutator_cellTargetProj_cellCompress S
      change K = Matrix.vecMulVec (cellDeltaOut S) (cellDeltaIn S) -
        Matrix.vecMulVec (cellDeltaIn S) (cellDeltaOut S) at hK
      have h10 : (Matrix.vecMulVec (cellDeltaOut S) (cellDeltaIn S))ᴴ *
          Matrix.vecMulVec (cellDeltaIn S) (cellDeltaOut S) = 0 := by
        ext u v
        simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.vecMulVec_apply,
          Matrix.zero_apply, star_mul', star_cellDeltaIn, star_cellDeltaOut]
        calc ∑ j : Option Y,
              cellDeltaOut S j * cellDeltaIn S u * (cellDeltaIn S j * cellDeltaOut S v)
            = (cellDeltaIn S u * cellDeltaOut S v) *
                ∑ w : Option Y, cellDeltaIn S w * cellDeltaOut S w := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              ring
          _ = 0 := by rw [sum_cellDeltaIn_mul_cellDeltaOut, mul_zero]
      have h01 : (Matrix.vecMulVec (cellDeltaIn S) (cellDeltaOut S))ᴴ *
          Matrix.vecMulVec (cellDeltaOut S) (cellDeltaIn S) = 0 := by
        have := congrArg Matrix.conjTranspose h10
        simpa [conjTranspose_mul] using this
      rw [hK, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        h10, h01, sub_zero, zero_sub, sub_neg_eq_add,
        gram_vecMulVec_real _ _ (star_cellDeltaOut S) (star_cellDeltaIn S),
        gram_vecMulVec_real _ _ (star_cellDeltaIn S) (star_cellDeltaOut S),
        sum_cellDeltaOut_sq, sum_cellDeltaIn_sq]
      ext u v
      simp [G₁, G₀, b, c, Complex.real_smul]
    have hG10 : G₁ * G₀ = 0 := by
      rw [mul_vecMulVec_real, sum_cellDeltaIn_mul_cellDeltaOut, zero_smul]
    have hG01 : G₀ * G₁ = 0 := by
      rw [mul_vecMulVec_real]
      have hsum : ∑ i : Option Y, cellDeltaOut S i * cellDeltaIn S i = 0 := by
        simpa only [mul_comm] using sum_cellDeltaIn_mul_cellDeltaOut S
      rw [hsum, zero_smul]
    have hG1_sq : G₁ * G₁ = b • G₁ := by
      dsimp only [G₁]
      rw [mul_vecMulVec_real, sum_cellDeltaIn_sq]
      ext u v; simp [b, Complex.real_smul]
    have hG0_sq : G₀ * G₀ = c • G₀ := by
      dsimp only [G₀]
      rw [mul_vecMulVec_real, sum_cellDeltaOut_sq]
      ext u v; simp [c, b, Complex.real_smul]
    have hsq : (Kᴴ * K) * (Kᴴ * K) = (c * b) • (Kᴴ * K) := by
      rw [hgram, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        hG10, hG01, hG1_sq, hG0_sq]
      simp only [smul_zero, add_zero, zero_add, smul_add, smul_smul]
      congr 1 <;> congr 1 <;> ring
    have hμ : (2 : ℝ) * S.card / Fintype.card Y = 2 * b := by dsimp only [b]; ring
    change (((2 : ℝ) * S.card / Fintype.card Y) • 1 - Kᴴ * K).PosSemidef
    rw [hμ]
    exact posSemidef_smul_one_sub_of_mul_self (posSemidef_conjTranspose_mul_self K)
      (by linarith) (by nlinarith) hsq

end OneCell

/-! ## Lifting commutator and decompression bounds to `Database X Y` -/

section DatabaseLift

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

private noncomputable def dbTargetProj (S : Finset Y) :
    Matrix (Database X Y) (Database X Y) ℂ :=
  diagonal fun D ↦ if ∃ x : X, ∃ y ∈ S, D x = some y then 1 else 0

private noncomputable def cellTargetDbProj (a : X) (S : Finset Y) :
    Matrix (Database X Y) (Database X Y) ℂ :=
  diagonal fun D ↦ if ∃ y ∈ S, D a = some y then 1 else 0

omit [DecidableEq X] [Fintype Y] in
private theorem conjTranspose_dbTargetProj (S : Finset Y) :
    (dbTargetProj (X := X) S)ᴴ = dbTargetProj S := by
  rw [dbTargetProj, diagonal_conjTranspose]
  congr 1; funext D; simp only [Pi.star_apply]; split_ifs <;> simp

private theorem dbTargetProj_mul_self (S : Finset Y) :
    dbTargetProj (X := X) S * dbTargetProj S = dbTargetProj S := by
  rw [dbTargetProj, diagonal_mul_diagonal]
  congr 1; funext D; split_ifs <;> simp

omit [DecidableEq X] [Fintype Y] in
private theorem conjTranspose_cellTargetDbProj (a : X) (S : Finset Y) :
    (cellTargetDbProj a S)ᴴ = cellTargetDbProj a S := by
  rw [cellTargetDbProj, diagonal_conjTranspose]
  congr 1; funext D; simp only [Pi.star_apply]; split_ifs <;> simp

private theorem cellTargetDbProj_mul_self (a : X) (S : Finset Y) :
    cellTargetDbProj a S * cellTargetDbProj a S = cellTargetDbProj a S := by
  rw [cellTargetDbProj, diagonal_mul_diagonal]
  congr 1; funext D; split_ifs <;> simp

private def dbCellSplit (a : X) :
    Database X Y ≃ Option Y × ({j : X // j ≠ a} → Option Y) where
  toFun D := (D a, fun j ↦ D j.val)
  invFun p x := if h : x = a then p.1 else p.2 ⟨x, h⟩
  left_inv D := by
    funext x
    by_cases h : x = a
    · subst h; simp
    · simp [h]
  right_inv p := by
    refine Prod.ext (by simp) ?_
    funext ⟨x, h⟩
    simp [h]

omit [Fintype Y] in
private theorem cellTargetDbProj_eq_sum_piKron (a : X) (S : Finset Y) :
    cellTargetDbProj a S =
      ∑ y ∈ S, piKron fun x : X ↦
        if x = a then Matrix.single (some y) (some y) (1 : ℂ) else 1 := by
  ext D D'
  rw [cellTargetDbProj, diagonal_apply, Matrix.sum_apply]
  by_cases hDD' : D = D'
  · subst D'
    simp only [↓reduceIte, piKron_apply]
    have hterm (y : Y) :
        (∏ x : X, (if x = a then Matrix.single (some y) (some y) (1 : ℂ) else 1) (D x) (D x)) =
          if D a = some y then (1 : ℂ) else 0 := by
      rw [Finset.prod_eq_single a]
      · simp only [↓reduceIte, Matrix.single_apply, and_self]
        congr 1; exact propext eq_comm
      · intro x _ hx; simp [hx]
      · simp
    simp_rw [hterm]
    by_cases hex : ∃ y ∈ S, D a = some y
    · obtain ⟨y₀, hy₀, hDa⟩ := hex
      rw [ite_eq_left ⟨y₀, hy₀, hDa⟩, Finset.sum_eq_single y₀]
      · simp [hDa]
      · intro y _ hy
        have : D a ≠ some y := by rw [hDa]; exact fun h ↦ hy (Option.some.inj h).symm
        simp [this]
      · intro h; exact absurd hy₀ h
    · rw [ite_eq_right hex]
      refine (Finset.sum_eq_zero fun y hy ↦ ?_).symm
      rw [ite_eq_right fun h ↦ hex ⟨y, hy, h⟩]
  · rw [ite_eq_right hDD']
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hDD'
    refine (Finset.sum_eq_zero fun y _ ↦ ?_).symm
    rw [piKron_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ x₀) ?_
    split_ifs
    · simp only [Matrix.single_apply]
      split_ifs with h
      · exact absurd (h.1.symm.trans h.2) hx₀
      · rfl
    · simp [hx₀]

private theorem compressAll_mul_cellTargetDbProj_mul_compressAll [Nonempty Y]
    (a : X) (S : Finset Y) :
    compressAll X Y * cellTargetDbProj a S * compressAll X Y =
      compressAt Y a * cellTargetDbProj a S * compressAt Y a := by
  rw [cellTargetDbProj_eq_sum_piKron, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [compressAll, compressAt, piKron_mul]
  congr 1
  funext x
  by_cases hx : x = a
  · subst hx; simp
  · simp [hx, cellCompress_mul_self]

omit [Fintype Y] in
private theorem cellTargetDbProj_eq_liftBlocks (a : X) (S : Finset Y) :
    cellTargetDbProj a S =
      liftBlocks (dbCellSplit (Y := Y) a) (fun _ ↦ cellTargetProj S) := by
  ext D D'
  rw [cellTargetDbProj, diagonal_apply, liftBlocks, submatrix_apply, blockDiagonal_apply]
  by_cases hDD' : D = D'
  · subst D'
    simp [dbCellSplit, cellTargetProj]
  · rw [ite_eq_right hDD']
    symm
    split_ifs with hrest
    · simp only [dbCellSplit, Equiv.coe_fn_mk, cellTargetProj, diagonal_apply]
      split_ifs with ha
      · exfalso
        apply hDD'
        funext x
        by_cases hx : x = a
        · subst hx; exact ha
        · exact congrFun hrest ⟨x, hx⟩
      · rfl
      · rfl
    · rfl

private theorem compressAt_eq_liftBlocks (a : X) :
    compressAt Y a =
      liftBlocks (dbCellSplit (Y := Y) a) (fun _ ↦ cellCompress Y) := by
  ext D D'
  rw [compressAt, piKron_apply, liftBlocks, submatrix_apply, blockDiagonal_apply]
  have hrest_iff : (dbCellSplit a D).2 = (dbCellSplit a D').2 ↔ ∀ x : X, x ≠ a → D x = D' x := by
    simp only [dbCellSplit, Equiv.coe_fn_mk, funext_iff, Subtype.forall]
  by_cases hrest : ∀ x : X, x ≠ a → D x = D' x
  · rw [ite_eq_left (hrest_iff.mpr hrest)]
    rw [Finset.prod_eq_single a]
    · simp [dbCellSplit]
    · intro x _ hx
      simp [Pi.mulSingle_eq_of_ne hx, hrest x hx]
    · simp
  · rw [ite_eq_right fun h ↦ hrest (hrest_iff.mp h)]
    push Not at hrest
    obtain ⟨x₀, hx₀, hne⟩ := hrest
    refine Finset.prod_eq_zero (Finset.mem_univ x₀) ?_
    simp [Pi.mulSingle_eq_of_ne hx₀, hne]

private theorem posSemidef_database_decompress [Nonempty Y] (a : X) (S : Finset Y) :
    let Phat := compressAll X Y * cellTargetDbProj a S * compressAll X Y
    let Q := dbTargetProj (X := X) S
    (((2 : ℝ) * S.card / Fintype.card Y) • (1 : Matrix (Database X Y) (Database X Y) ℂ) -
      (Phat * (1 - Q))ᴴ * (Phat * (1 - Q))).PosSemidef := by
  let e := dbCellSplit (Y := Y) a
  let Phat := compressAll X Y * cellTargetDbProj a S * compressAll X Y
  let Q := dbTargetProj (X := X) S
  have h1 : (((2 : ℝ) * S.card / Fintype.card Y) • (1 : Matrix (Database X Y) (Database X Y) ℂ) -
      (cellTargetDbProj a S * compressAt Y a * (1 - cellTargetDbProj a S))ᴴ *
        (cellTargetDbProj a S * compressAt Y a * (1 - cellTargetDbProj a S))).PosSemidef := by
    have hb := posSemidef_liftBlocks e (fun _ ↦ posSemidef_cell_decompress S)
    have hinner :
        liftBlocks e (fun _ ↦ cellTargetProj S * cellCompress Y * (1 - cellTargetProj S)) =
        cellTargetDbProj a S * compressAt Y a * (1 - cellTargetDbProj a S) := by
      change liftBlocks e ((fun _ ↦ cellTargetProj S) * (fun _ ↦ cellCompress Y) *
        (1 - fun _ ↦ cellTargetProj S)) = _
      rw [liftBlocks_mul, liftBlocks_mul, liftBlocks_sub, liftBlocks_one,
        ← cellTargetDbProj_eq_liftBlocks a S, ← compressAt_eq_liftBlocks a]
    have heq : liftBlocks e (fun _ ↦ ((2 : ℝ) * S.card / Fintype.card Y) • 1 -
        (cellTargetProj S * cellCompress Y * (1 - cellTargetProj S))ᴴ *
          (cellTargetProj S * cellCompress Y * (1 - cellTargetProj S))) =
        ((2 : ℝ) * S.card / Fintype.card Y) • 1 -
          (cellTargetDbProj a S * compressAt Y a * (1 - cellTargetDbProj a S))ᴴ *
            (cellTargetDbProj a S * compressAt Y a * (1 - cellTargetDbProj a S)) := by
      change liftBlocks e (((2 : ℝ) * S.card / Fintype.card Y) • 1 -
        (fun _ ↦ (cellTargetProj S * cellCompress Y * (1 - cellTargetProj S))ᴴ) *
          (fun _ ↦ cellTargetProj S * cellCompress Y * (1 - cellTargetProj S))) = _
      rw [liftBlocks_sub, liftBlocks_smul, liftBlocks_one, liftBlocks_mul, liftBlocks_adjoint,
        hinner]
    rwa [heq] at hb
  have hQ_sub : (1 - cellTargetDbProj a S) * (1 - Q) = 1 - Q := by
    ext D D'
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply]
    have hzero : (cellTargetDbProj a S * (1 - Q)) D D' = 0 := by
      rw [cellTargetDbProj, diagonal_mul]
      split_ifs with hex
      · obtain ⟨y, hy, hDa⟩ := hex
        have hex' : ∃ x : X, ∃ y ∈ S, D x = some y := ⟨a, y, hy, hDa⟩
        simp [Q, dbTargetProj, Matrix.sub_apply, Matrix.one_apply, diagonal_apply, hex']
      · simp
    simp [hzero]
  have hgram : (Phat * (1 - Q))ᴴ * (Phat * (1 - Q)) =
      (1 - Q)ᴴ * ((cellTargetDbProj a S * compressAt Y a * (1 - cellTargetDbProj a S))ᴴ *
        (cellTargetDbProj a S * compressAt Y a * (1 - cellTargetDbProj a S))) * (1 - Q) := by
    have hPhat : Phat = compressAt Y a * cellTargetDbProj a S * compressAt Y a :=
      compressAll_mul_cellTargetDbProj_mul_compressAll a S
    have hL : (Phat * (1 - Q))ᴴ * (Phat * (1 - Q)) =
        (1 - Q)ᴴ * (compressAt Y a * cellTargetDbProj a S * compressAt Y a) * (1 - Q) := by
      rw [hPhat, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
        conjTranspose_compressAt, conjTranspose_cellTargetDbProj]
      calc (1 - Q)ᴴ * (compressAt Y a * (cellTargetDbProj a S * compressAt Y a)) *
            (compressAt Y a * cellTargetDbProj a S * compressAt Y a * (1 - Q))
          = (1 - Q)ᴴ * compressAt Y a * cellTargetDbProj a S *
              (compressAt Y a * compressAt Y a) * cellTargetDbProj a S *
              compressAt Y a * (1 - Q) := by simp only [Matrix.mul_assoc]
        _ = (1 - Q)ᴴ * compressAt Y a * (cellTargetDbProj a S * cellTargetDbProj a S) *
              compressAt Y a * (1 - Q) := by
            rw [compressAt_mul_self, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [cellTargetDbProj_mul_self]; simp only [Matrix.mul_assoc]
    have hR : (1 - Q)ᴴ * ((cellTargetDbProj a S * compressAt Y a * (1 - cellTargetDbProj a S))ᴴ *
        (cellTargetDbProj a S * compressAt Y a * (1 - cellTargetDbProj a S))) * (1 - Q) =
        (1 - Q)ᴴ * (compressAt Y a * cellTargetDbProj a S * compressAt Y a) * (1 - Q) := by
      have hmid : (cellTargetDbProj a S * compressAt Y a * (1 - cellTargetDbProj a S)) * (1 - Q) =
          cellTargetDbProj a S * compressAt Y a * (1 - Q) := by
        rw [Matrix.mul_assoc, hQ_sub]
      calc (1 - Q)ᴴ * ((cellTargetDbProj a S * compressAt Y a * (1 - cellTargetDbProj a S))ᴴ *
              (cellTargetDbProj a S * compressAt Y a * (1 - cellTargetDbProj a S))) * (1 - Q)
          = ((cellTargetDbProj a S * compressAt Y a * (1 - cellTargetDbProj a S)) * (1 - Q))ᴴ *
              ((cellTargetDbProj a S * compressAt Y a * (1 - cellTargetDbProj a S)) * (1 - Q)) := by
            rw [conjTranspose_mul
              (cellTargetDbProj a S * compressAt Y a * (1 - cellTargetDbProj a S))
              (1 - Q)]
            simp only [Matrix.mul_assoc]
        _ = (cellTargetDbProj a S * compressAt Y a * (1 - Q))ᴴ *
              (cellTargetDbProj a S * compressAt Y a * (1 - Q)) := by rw [hmid]
        _ = (1 - Q)ᴴ * compressAt Y a * (cellTargetDbProj a S * cellTargetDbProj a S) *
              compressAt Y a * (1 - Q) := by
            rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_compressAt,
              conjTranspose_cellTargetDbProj]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [cellTargetDbProj_mul_self]; simp only [Matrix.mul_assoc]
    rw [hL, hR]
  change (((2 : ℝ) * S.card / Fintype.card Y) • 1 - (Phat * (1 - Q))ᴴ * (Phat * (1 - Q))).PosSemidef
  rw [hgram]
  exact posSemidef_sub_conj_proj_compl (by positivity)
    (conjTranspose_dbTargetProj S) (dbTargetProj_mul_self S) h1

private theorem rpow_trace_conj_cell_le [Nonempty Y] {B : QReg} (a : X) (S : Finset Y)
    {τ : Matrix (B × Database X Y) (B × Database X Y) ℂ} (hτ : τ.PosSemidef) :
    ENNReal.ofReal (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ
        (compressAll X Y * cellTargetDbProj a S * compressAll X Y)) τ).trace.re ^ (2⁻¹ : ℝ) ≤
      ENNReal.ofReal (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ
        dbTargetProj (X := X) S) τ).trace.re ^ (2⁻¹ : ℝ) +
      (ENNReal.ofReal ((2 : ℝ) * S.card / Fintype.card Y) *
        ENNReal.ofReal τ.trace.re) ^ (2⁻¹ : ℝ) := by
  let Phat := compressAll X Y * cellTargetDbProj a S * compressAll X Y
  let Q := dbTargetProj (X := X) S
  have hPhat_herm : Phatᴴ = Phat := by
    simp only [Phat, conjTranspose_mul, conjTranspose_compressAll, conjTranspose_cellTargetDbProj,
      Matrix.mul_assoc]
  have hPhat_idem : Phat * Phat = Phat := by
    calc Phat * Phat
        = compressAll X Y * cellTargetDbProj a S * (compressAll X Y * compressAll X Y) *
            cellTargetDbProj a S * compressAll X Y := by simp only [Phat, Matrix.mul_assoc]
      _ = compressAll X Y * (cellTargetDbProj a S * cellTargetDbProj a S) * compressAll X Y := by
          rw [compressAll_mul_self, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = Phat := by rw [cellTargetDbProj_mul_self]
  have hsum : (1 : Matrix B B ℂ) ⊗ₖ Phat =
      (1 : Matrix B B ℂ) ⊗ₖ (Phat * Q) + (1 : Matrix B B ℂ) ⊗ₖ (Phat * (1 - Q)) := by
    rw [← kronecker_add, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
  have htri := MatrixMap.ofReal_trace_conj_add_rpow_le hτ
    ((1 : Matrix B B ℂ) ⊗ₖ (Phat * Q)) ((1 : Matrix B B ℂ) ⊗ₖ (Phat * (1 - Q)))
  rw [← hsum] at htri
  have hterm1 : ENNReal.ofReal (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ (Phat * Q)) τ).trace.re ≤
      ENNReal.ofReal (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ Q) τ).trace.re := by
    apply ENNReal.ofReal_le_ofReal
    have h1P : ((1 : Matrix B B ℂ) ⊗ₖ (1 - Phat)).PosSemidef := by
      refine posSemidef_one_kronecker ?_
      rw [one_sub_proj_eq_gram hPhat_herm hPhat_idem]
      exact posSemidef_conjTranspose_mul_self _
    have hσQ : (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ Q) τ).PosSemidef :=
      hτ.mul_mul_conjTranspose_same _
    have hnn := h1P.trace_mul_re_nonneg hσQ
    have hsub : ((1 : Matrix B B ℂ) ⊗ₖ (1 - Phat)) *
        MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ Q) τ =
        MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ Q) τ -
          ((1 : Matrix B B ℂ) ⊗ₖ Phat) * MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ Q) τ := by
      rw [one_kronecker_sub, one_kronecker_one, Matrix.sub_mul, Matrix.one_mul]
    rw [hsub, Matrix.trace_sub, Complex.sub_re] at hnn
    have heq : (((1 : Matrix B B ℂ) ⊗ₖ Phat) *
        MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ Q) τ).trace =
        (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ (Phat * Q)) τ).trace := by
      rw [show (1 : Matrix B B ℂ) ⊗ₖ (Phat * Q) =
          ((1 : Matrix B B ℂ) ⊗ₖ Phat) * ((1 : Matrix B B ℂ) ⊗ₖ Q) by
        rw [← mul_kronecker_mul, Matrix.one_mul]]
      rw [MatrixMap.conj_mul, LinearMap.comp_apply, MatrixMap.trace_conj_apply,
        conjTranspose_kronecker, conjTranspose_one, hPhat_herm, ← mul_kronecker_mul,
        Matrix.one_mul, hPhat_idem]
    rw [heq] at hnn
    linarith
  have hterm2 :
      ENNReal.ofReal (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ (Phat * (1 - Q))) τ).trace.re ≤
      ENNReal.ofReal ((2 : ℝ) * S.card / Fintype.card Y) * ENNReal.ofReal τ.trace.re := by
    have hpsd : (((2 : ℝ) * S.card / Fintype.card Y) •
        (1 : Matrix (B × Database X Y) (B × Database X Y) ℂ) -
        ((1 : Matrix B B ℂ) ⊗ₖ (Phat * (1 - Q)))ᴴ *
          ((1 : Matrix B B ℂ) ⊗ₖ (Phat * (1 - Q)))).PosSemidef := by
      have h := posSemidef_one_kronecker (M := B) (posSemidef_database_decompress a S)
      convert h using 1
      rw [one_kronecker_sub, kronecker_smul, one_kronecker_one, conjTranspose_kronecker,
        conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    have hle := MatrixMap.ofReal_trace_conj_le
      ((1 : Matrix B B ℂ) ⊗ₖ (Phat * (1 - Q))) 1
      (r := (2 : ℝ) * S.card / Fintype.card Y) (by positivity) hpsd hτ
    simpa only [Matrix.one_mul] using hle
  refine htri.trans ?_
  gcongr

/-! ## Commutator bound for `compressedOracle X Y` with `dbTargetProj S` -/

private def queryCellSplit :
    (X × Y) × Database X Y ≃ Option Y × (Σ q : X × Y, {j : X // j ≠ q.1} → Option Y) where
  toFun m := (m.2 m.1.1, ⟨m.1, fun j ↦ m.2 j.val⟩)
  invFun a := (a.2.1, fun x ↦ if h : x = a.2.1.1 then a.1 else a.2.2 ⟨x, h⟩)
  left_inv m := by
    refine Prod.ext rfl ?_
    funext x
    by_cases h : x = m.1.1
    · subst h; simp
    · simp [h]
  right_inv a := by
    rcases a with ⟨u, q, r⟩
    refine Prod.ext (by simp) ?_
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext ⟨x, h⟩
    simp [h]

private theorem controlled_compressAt_eq_liftBlocks :
    controlled (Y := Y) (compressAt Y) =
      liftBlocks (queryCellSplit (X := X) (Y := Y)) (fun _ ↦ cellCompress Y) := by
  ext ⟨q', D'⟩ ⟨q, D⟩
  rw [controlled_apply, liftBlocks, submatrix_apply, blockDiagonal_apply]
  by_cases hq : q' = q
  · subst q'
    rw [ite_eq_left rfl, compressAt, piKron_apply]
    have hrest_iff : (queryCellSplit (q, D')).2 = (queryCellSplit (q, D)).2 ↔
        ∀ j : X, j ≠ q.1 → D' j = D j := by
      simp only [queryCellSplit, Equiv.coe_fn_mk, Sigma.mk.inj_iff, heq_eq_eq, true_and,
        funext_iff, Subtype.forall]
    by_cases hrest : ∀ j : X, j ≠ q.1 → D' j = D j
    · rw [ite_eq_left (hrest_iff.mpr hrest), Finset.prod_eq_single q.1]
      · simp [queryCellSplit]
      · intro j _ hj; simp [Pi.mulSingle_eq_of_ne hj, hrest j hj]
      · simp
    · rw [ite_eq_right fun h ↦ hrest (hrest_iff.mp h)]
      push Not at hrest
      obtain ⟨j₀, hj₀, hne⟩ := hrest
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      simp [Pi.mulSingle_eq_of_ne hj₀, hne]
  · rw [ite_eq_right hq]
    have hne : (queryCellSplit (q', D')).2 ≠ (queryCellSplit (q, D)).2 :=
      fun h ↦ hq (congrArg Sigma.fst h)
    rw [ite_eq_right hne]

omit [Fintype Y] in
private theorem one_kronecker_dbTargetProj_eq_liftBlocks (S : Finset Y) :
    (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ dbTargetProj S =
      liftBlocks (queryCellSplit (X := X) (Y := Y)) (fun ctx ↦
        if ∃ j : {j : X // j ≠ ctx.1.1}, ∃ y ∈ S, ctx.2 j = some y then
          (1 : Matrix (Option Y) (Option Y) ℂ)
        else cellTargetProj S) := by
  ext ⟨q', D'⟩ ⟨q, D⟩
  rw [kroneckerMap_apply, Matrix.one_apply, dbTargetProj, diagonal_apply,
    liftBlocks, submatrix_apply, blockDiagonal_apply]
  by_cases hq : q' = q
  · subst q'
    simp only [↓reduceIte, one_mul]
    by_cases hDD' : D' = D
    · subst D'
      simp only [↓reduceIte, queryCellSplit, Equiv.coe_fn_mk]
      by_cases hother : ∃ j : {j : X // j ≠ q.1}, ∃ y ∈ S, D j.val = some y
      · obtain ⟨⟨j, hj⟩, y, hy, hDj⟩ := hother
        have hex : ∃ x : X, ∃ y ∈ S, D x = some y := ⟨j, y, hy, hDj⟩
        simp [hex,
          show ∃ j : {j : X // j ≠ q.1}, ∃ y ∈ S, D j.val = some y from ⟨⟨j, hj⟩, y, hy, hDj⟩]
      · have hiff : (∃ x : X, ∃ y ∈ S, D x = some y) ↔ ∃ y ∈ S, D q.1 = some y := by
          constructor
          · rintro ⟨x, y, hy, hDx⟩
            by_cases hx : x = q.1
            · subst hx; exact ⟨y, hy, hDx⟩
            · exact absurd ⟨⟨x, hx⟩, y, hy, hDx⟩ hother
          · rintro ⟨y, hy, hDq⟩
            exact ⟨q.1, y, hy, hDq⟩
        simp [hother, cellTargetProj, hiff]
    · rw [ite_eq_right hDD']
      symm
      split_ifs with hrest hother
      · simp only [queryCellSplit, Equiv.coe_fn_mk, Matrix.one_apply]
        split_ifs with hq1
        · exfalso
          apply hDD'
          funext x
          by_cases hx : x = q.1
          · subst hx; exact hq1
          · have h2 : (fun j : {j : X // j ≠ q.1} ↦ D' j.val) = fun j ↦ D j.val := by
              simpa [queryCellSplit] using hrest
            exact congrFun h2 ⟨x, hx⟩
        · simp [hq1]
      · simp only [queryCellSplit, Equiv.coe_fn_mk, cellTargetProj, diagonal_apply]
        split_ifs with hq1
        · exfalso
          apply hDD'
          funext x
          by_cases hx : x = q.1
          · subst hx; exact hq1
          · have h2 : (fun j : {j : X // j ≠ q.1} ↦ D' j.val) = fun j ↦ D j.val := by
              simpa [queryCellSplit] using hrest
            exact congrFun h2 ⟨x, hx⟩
        · rfl
        · rfl
      · rfl
  · rw [ite_eq_right hq, zero_mul]
    have hne : (queryCellSplit (q', D')).2 ≠ (queryCellSplit (q, D)).2 :=
      fun h ↦ hq (congrArg Sigma.fst h)
    rw [ite_eq_right hne]

private theorem posSemidef_controlled_commutator [Nonempty Y] (S : Finset Y) :
    (((2 : ℝ) * S.card / Fintype.card Y) •
        (1 : Matrix ((X × Y) × Database X Y) ((X × Y) × Database X Y) ℂ) -
      (((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ dbTargetProj S) * controlled (Y := Y) (compressAt Y) -
        controlled (Y := Y) (compressAt Y) * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ dbTargetProj S))ᴴ *
      (((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ dbTargetProj S) * controlled (Y := Y) (compressAt Y) -
        controlled (Y := Y) (compressAt Y) *
          ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ dbTargetProj S))).PosSemidef := by
  let e := queryCellSplit (X := X) (Y := Y)
  let Qctx (ctx : Σ q : X × Y, {j : X // j ≠ q.1} → Option Y) : Matrix (Option Y) (Option Y) ℂ :=
    if ∃ j : {j : X // j ≠ ctx.1.1}, ∃ y ∈ S, ctx.2 j = some y then 1 else cellTargetProj S
  have hb : (liftBlocks e fun ctx ↦
      ((2 : ℝ) * S.card / Fintype.card Y) • (1 : Matrix (Option Y) (Option Y) ℂ) -
        (Qctx ctx * cellCompress Y - cellCompress Y * Qctx ctx)ᴴ *
          (Qctx ctx * cellCompress Y - cellCompress Y * Qctx ctx)).PosSemidef := by
    refine posSemidef_liftBlocks e fun ctx ↦ ?_
    dsimp only [Qctx]
    split_ifs
    · simp only [Matrix.one_mul, Matrix.mul_one, sub_self, conjTranspose_zero, Matrix.zero_mul,
        sub_zero]
      exact PosSemidef.one.smul (by positivity)
    · exact posSemidef_cell_commutator S
  have hcomm : liftBlocks e (fun ctx ↦ Qctx ctx * cellCompress Y - cellCompress Y * Qctx ctx) =
      ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ dbTargetProj S) * controlled (Y := Y) (compressAt Y) -
        controlled (Y := Y) (compressAt Y) *
          ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ dbTargetProj S) := by
    change liftBlocks e (Qctx * (fun _ ↦ cellCompress Y) - (fun _ ↦ cellCompress Y) * Qctx) = _
    rw [liftBlocks_sub, liftBlocks_mul, liftBlocks_mul,
      ← controlled_compressAt_eq_liftBlocks, ← one_kronecker_dbTargetProj_eq_liftBlocks S]
  have heq : liftBlocks e (fun ctx ↦
      ((2 : ℝ) * S.card / Fintype.card Y) • (1 : Matrix (Option Y) (Option Y) ℂ) -
        (Qctx ctx * cellCompress Y - cellCompress Y * Qctx ctx)ᴴ *
          (Qctx ctx * cellCompress Y - cellCompress Y * Qctx ctx)) =
      ((2 : ℝ) * S.card / Fintype.card Y) • 1 -
        (((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ dbTargetProj S) * controlled (Y := Y) (compressAt Y) -
          controlled (Y := Y) (compressAt Y) *
            ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ dbTargetProj S))ᴴ *
        (((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ dbTargetProj S) * controlled (Y := Y) (compressAt Y) -
          controlled (Y := Y) (compressAt Y) *
            ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ dbTargetProj S)) := by
    change liftBlocks e (((2 : ℝ) * S.card / Fintype.card Y) • 1 -
      (fun ctx ↦ (Qctx ctx * cellCompress Y - cellCompress Y * Qctx ctx)ᴴ) *
        (fun ctx ↦ Qctx ctx * cellCompress Y - cellCompress Y * Qctx ctx)) = _
    rw [liftBlocks_sub, liftBlocks_smul, liftBlocks_one, liftBlocks_mul, liftBlocks_adjoint, hcomm]
  rwa [heq] at hb

private theorem conjTranspose_controlled_compressAt_mul_self [Nonempty Y] :
    (controlled (Y := Y) (compressAt (X := X) Y))ᴴ * controlled (Y := Y) (compressAt Y) = 1 := by
  let e := queryCellSplit (X := X) (Y := Y)
  rw [controlled_compressAt_eq_liftBlocks, ← liftBlocks_adjoint, ← liftBlocks_mul]
  have h1 : (fun _ : (Σ q : X × Y, {j : X // j ≠ q.1} → Option Y) ↦
      (cellCompress Y)ᴴ) * (fun _ ↦ cellCompress Y) = 1 := by
    funext _
    change (cellCompress Y)ᴴ * cellCompress Y = 1
    rw [conjTranspose_cellCompress, cellCompress_mul_self]
  rw [h1, liftBlocks_one]

private theorem posSemidef_compressedOracle_commutator [AddCommGroup Y] (S : Finset Y) :
    (((8 : ℝ) * S.card / Fintype.card Y) •
        (1 : Matrix ((X × Y) × Database X Y) ((X × Y) × Database X Y) ℂ) -
      (((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ dbTargetProj S) * compressedOracle X Y -
        compressedOracle X Y * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ dbTargetProj S))ᴴ *
      (((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ dbTargetProj S) * compressedOracle X Y -
        compressedOracle X Y * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ dbTargetProj S))).PosSemidef := by
  let P := (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ dbTargetProj (X := X) S
  let C := controlled (Y := Y) (compressAt (X := X) Y)
  let StO := standardOracle X Y
  have hP_StO : P * StO = StO * P := by
    ext ⟨m, D⟩ ⟨m', D'⟩
    have hL : (P * StO) (m, D) (m', D') =
        (if ∃ x : X, ∃ y ∈ S, D x = some y then (1 : ℂ) else 0) * StO (m, D) (m', D') := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single m]
      · rw [Finset.sum_eq_single D]
        · simp [P, dbTargetProj]
        · intro D₁ _ hD₁; simp [P, dbTargetProj, Ne.symm hD₁]
        · simp
      · intro m₁ _ hm₁; refine Finset.sum_eq_zero fun D₁ _ ↦ ?_; simp [P, Ne.symm hm₁]
      · simp
    have hR : (StO * P) (m, D) (m', D') =
        StO (m, D) (m', D') * (if ∃ x : X, ∃ y ∈ S, D' x = some y then (1 : ℂ) else 0) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single m']
      · rw [Finset.sum_eq_single D']
        · simp [P, dbTargetProj]
        · intro D₁ _ hD₁; simp [P, dbTargetProj, hD₁]
        · simp
      · intro m₁ _ hm₁; refine Finset.sum_eq_zero fun D₁ _ ↦ ?_; simp [P, hm₁]
      · simp
    rw [hL, hR]
    by_cases hDD' : D = D'
    · subst hDD'; ring
    · have h0 : StO (m, D) (m', D') = 0 := by
        simp [StO, standardOracle, tableOracle_apply, hDD']
      simp [h0]
  have hsplit : P * compressedOracle X Y - compressedOracle X Y * P =
      (P * C - C * P) * (StO * C) + (C * StO) * (P * C - C * P) := by
    rw [compressedOracle_eq_controlled]
    change P * (C * StO * C) - C * StO * C * P = _
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    have hmid : C * (P * (StO * C)) = C * (StO * (P * C)) := by
      rw [← Matrix.mul_assoc P StO C, hP_StO, Matrix.mul_assoc]
    rw [hmid]
    abel
  have hC_unit : Cᴴ * C = 1 := conjTranspose_controlled_compressAt_mul_self
  have hStO_unit : StOᴴ * StO = 1 := conjTranspose_standardOracle_mul_self
  have hbase :
      (((2 : ℝ) * S.card / Fintype.card Y) • 1 - (P * C - C * P)ᴴ * (P * C - C * P)).PosSemidef :=
    posSemidef_controlled_commutator S
  have hM1 : (((2 : ℝ) * S.card / Fintype.card Y) • 1 -
      ((P * C - C * P) * (StO * C))ᴴ * ((P * C - C * P) * (StO * C))).PosSemidef := by
    have h := hbase.conjTranspose_mul_mul_same (StO * C)
    have hSC_unit : (StO * C)ᴴ * (StO * C) = 1 := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc StOᴴ StO C, hStO_unit,
        Matrix.one_mul, hC_unit]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hSC_unit] at h
    convert h using 1
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hM2 : (((2 : ℝ) * S.card / Fintype.card Y) • 1 -
      ((C * StO) * (P * C - C * P))ᴴ * ((C * StO) * (P * C - C * P))).PosSemidef := by
    have hCS_unit : (C * StO)ᴴ * (C * StO) = 1 := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Cᴴ C StO, hC_unit,
        Matrix.one_mul, hStO_unit]
    have heq : ((C * StO) * (P * C - C * P))ᴴ * ((C * StO) * (P * C - C * P)) =
        (P * C - C * P)ᴴ * (P * C - C * P) := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (C * StO)ᴴ (C * StO),
        hCS_unit, Matrix.one_mul]
    rwa [heq]
  have hpar := posSemidef_two_mul_add_sub_add
    ((P * C - C * P) * (StO * C)) ((C * StO) * (P * C - C * P))
  have hsum := ((hM1.add hM2).smul (by norm_num : (0 : ℝ) ≤ 2)).add hpar
  change (((8 : ℝ) * S.card / Fintype.card Y) • 1 -
    (P * compressedOracle X Y - compressedOracle X Y * P)ᴴ *
      (P * compressedOracle X Y - compressedOracle X Y * P)).PosSemidef
  rw [hsplit]
  convert hsum using 1
  simp only [smul_add, smul_sub, smul_smul]
  have h8 : (8 : ℝ) * S.card / Fintype.card Y =
      2 * ((2 : ℝ) * S.card / Fintype.card Y) + 2 * ((2 : ℝ) * S.card / Fintype.card Y) := by
    ring
  rw [h8, add_smul]
  abel

end DatabaseLift

/-! ## Bridging `qromEvalDistMap₂` to compressed joint post-states -/

section Bridge

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  {L : LocalSig} {W : QReg → Type*} {A : QReg}

private theorem jointPost_compressedRuntime_eq (I : L.Interp)
    (x : QuantumComp L (qromSpec X Y) W A) (ρ : SubState A) (p : Σ u, W u) :
    ((compressedRuntime X Y).jointPost I x ρ p).matrix =
      MatrixMap.conj ((1 : Matrix p.1 p.1 ℂ) ⊗ₖ
        (compressAll X Y * basisMatrix (Database.ofFun : (X → Y) → Database X Y)))
        ((purifiedRuntime X Y).jointPost I x ρ p).matrix := by
  let V := compressAll X Y * basisMatrix (Database.ofFun : (X → Y) → Database X Y)
  have hsim := QuantumRuntime.simulation (R₁ := purifiedRuntime X Y)
    (R₂ := compressedRuntime X Y) (V := MatrixMap.conj V) I (fun i r ↦ by
      change MatrixMap.conj (compressedOracle X Y) ∘ₗ (MatrixMap.conj V).amplifyLeft (X × Y) =
        (MatrixMap.conj V).amplifyLeft (X × Y) ∘ₗ
          MatrixMap.conj (tableOracle (id : (X → Y) → X → Y))
      rw [MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul, ← MatrixMap.conj_mul,
        compressedOracle_mul_one_kronecker_compressAll_mul_basisMatrix]) x p
  have h := LinearMap.congr_fun hsim (ρ.matrix ⊗ₖ (purifiedRuntime X Y).init.matrix)
  simp only [LinearMap.comp_apply, MatrixMap.amplifyLeft_kronecker] at h
  have hamp := LinearMap.congr_fun (MatrixMap.amplifyLeft_conj (A := p.1) V)
    ((purifiedRuntime X Y).jointPost I x ρ p).matrix
  change ((compressedRuntime X Y).run I x).branch p
      (ρ.matrix ⊗ₖ (SubState.basis Database.empty).matrix) =
    MatrixMap.conj ((1 : Matrix p.1 p.1 ℂ) ⊗ₖ V)
      ((purifiedRuntime X Y).jointPost I x ρ p).matrix
  rw [← conj_compressAll_mul_basisMatrix_uniformFunctionState]
  exact h.trans hamp

private theorem trace_jointPost_additiveOracleRuntime_eq (I : L.Interp)
    (x : QuantumComp L (qromSpec X Y) W A) (ρ : SubState A) (p : Σ u, W u) (H : X → Y) :
    ((Fintype.card Y : ℂ)⁻¹ ^ Fintype.card X) *
        ((additiveOracleRuntime H).jointPost I x ρ p).matrix.trace =
      ((MatrixMap.conj (evalRow H)).amplifyLeft p.1
        ((purifiedRuntime X Y).jointPost I x ρ p).matrix).trace := by
  have hsim := QuantumRuntime.simulation (R₁ := purifiedRuntime X Y)
    (R₂ := additiveOracleRuntime H) (V := MatrixMap.conj (evalRow H)) I (fun i r ↦ by
      change (MatrixMap.conj (oracleUnitary H)).amplify Unit ∘ₗ
          (MatrixMap.conj (evalRow H)).amplifyLeft (X × Y) =
        (MatrixMap.conj (evalRow H)).amplifyLeft (X × Y) ∘ₗ
          MatrixMap.conj (tableOracle (id : (X → Y) → X → Y))
      rw [MatrixMap.amplify_conj, MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul,
        ← MatrixMap.conj_mul, oracleUnitary_kronecker_one_mul_one_kronecker_evalRow]) x p
  have h' := LinearMap.congr_fun hsim (ρ.matrix ⊗ₖ (purifiedRuntime X Y).init.matrix)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, MatrixMap.amplifyLeft_kronecker] at h'
  have h : ((Fintype.card Y : ℂ)⁻¹ ^ Fintype.card X) •
      ((additiveOracleRuntime H).run I x).branch p (ρ.matrix ⊗ₖ (SubState.basis ()).matrix) =
      (MatrixMap.conj (evalRow H)).amplifyLeft p.1
        (((purifiedRuntime X Y).run I x).branch p
          (ρ.matrix ⊗ₖ (purifiedRuntime X Y).init.matrix)) := by
    refine Eq.trans ?_ h'
    rw [← map_smul]
    refine congrArg (((additiveOracleRuntime H).run I x).branch p) ?_
    have hk : ((Fintype.card Y : ℂ)⁻¹ ^ Fintype.card X) •
        (ρ.matrix ⊗ₖ (SubState.basis ()).matrix : Matrix (A × Unit) (A × Unit) ℂ) =
        ρ.matrix ⊗ₖ MatrixMap.conj (evalRow H) (uniformFunctionState X Y).matrix := by
      rw [conj_evalRow_uniformFunctionState, kronecker_smul]
    exact hk
  have ht := congrArg Matrix.trace h
  rw [Matrix.trace_smul, smul_eq_mul] at ht
  exact ht

private theorem sum_preimage_trace_eq_compressed (I : L.Interp)
    (x : QuantumComp L (qromSpec X Y) W A) (ρ : SubState A) (p : Σ u, W u)
    (a : X) (S : Finset Y) :
    ∑ H : X → Y, (if H a ∈ S then
        ((Fintype.card Y : ℝ≥0∞) ^ Fintype.card X)⁻¹ *
          ENNReal.ofReal ((additiveOracleRuntime H).jointPost I x ρ p).matrix.trace.re
      else 0) =
      ENNReal.ofReal (MatrixMap.conj ((1 : Matrix p.1 p.1 ℂ) ⊗ₖ
        (compressAll X Y * cellTargetDbProj a S * compressAll X Y))
        ((compressedRuntime X Y).jointPost I x ρ p).matrix).trace.re := by
  let σ : Matrix (p.1 × (X → Y)) (p.1 × (X → Y)) ℂ :=
    ((purifiedRuntime X Y).jointPost I x ρ p).matrix
  let E : Matrix (X → Y) (X → Y) ℂ := diagonal fun H ↦ if H a ∈ S then 1 else 0
  let V : Matrix (Database X Y) (X → Y) ℂ :=
    compressAll X Y * basisMatrix (Database.ofFun : (X → Y) → Database X Y)
  have hV_intertwine : (compressAll X Y * cellTargetDbProj a S * compressAll X Y) * V = V * E := by
    have hE : cellTargetDbProj a S * basisMatrix (Database.ofFun : (X → Y) → Database X Y) =
        basisMatrix (Database.ofFun : (X → Y) → Database X Y) * E := by
      ext D H
      rw [cellTargetDbProj, diagonal_mul, mul_diagonal]
      simp only [basisMatrix_apply]
      by_cases hD : D = Database.ofFun H
      · subst hD
        by_cases hH : H a ∈ S
        · simp [hH]
        · simp [hH]
      · simp [hD]
    dsimp only [V]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (compressAll X Y) (compressAll X Y), compressAll_mul_self,
      Matrix.one_mul, hE]
  have htr_comp : (MatrixMap.conj ((1 : Matrix p.1 p.1 ℂ) ⊗ₖ
      (compressAll X Y * cellTargetDbProj a S * compressAll X Y))
      ((compressedRuntime X Y).jointPost I x ρ p).matrix).trace =
      (MatrixMap.conj ((1 : Matrix p.1 p.1 ℂ) ⊗ₖ E) σ).trace := by
    rw [jointPost_compressedRuntime_eq]
    change (MatrixMap.conj ((1 : Matrix p.1 p.1 ℂ) ⊗ₖ
      (compressAll X Y * cellTargetDbProj a S * compressAll X Y))
      (MatrixMap.conj ((1 : Matrix p.1 p.1 ℂ) ⊗ₖ V) σ)).trace = _
    rw [← LinearMap.comp_apply, ← MatrixMap.conj_mul, ← mul_kronecker_mul, Matrix.one_mul,
      hV_intertwine, ← Matrix.one_mul (1 : Matrix p.1 p.1 ℂ), mul_kronecker_mul,
      MatrixMap.conj_mul, LinearMap.comp_apply, MatrixMap.trace_conj_apply,
      conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
      conjTranspose_compressAll_mul_basisMatrix_mul_self, one_kronecker_one, Matrix.one_mul]
  have htr_sum : (MatrixMap.conj ((1 : Matrix p.1 p.1 ℂ) ⊗ₖ E) σ).trace =
      ∑ H : X → Y, if H a ∈ S then
        ((Fintype.card Y : ℂ)⁻¹ ^ Fintype.card X) *
          ((additiveOracleRuntime H).jointPost I x ρ p).matrix.trace else 0 := by
    have hE_eq : (MatrixMap.conj ((1 : Matrix p.1 p.1 ℂ) ⊗ₖ E) σ).trace =
        ∑ H : X → Y, if H a ∈ S then
          ((MatrixMap.conj (evalRow H)).amplifyLeft p.1 σ).trace else 0 := by
      simp_rw [trace_amplifyLeft_conj_evalRow]
      rw [MatrixMap.trace_conj_apply, conjTranspose_kronecker, conjTranspose_one,
        ← mul_kronecker_mul, Matrix.one_mul]
      have hEE : Eᴴ * E = E := by
        rw [diagonal_conjTranspose, diagonal_mul_diagonal]
        congr 1; funext H; simp only [Pi.star_apply]; split_ifs <;> simp
      rw [hEE, Matrix.trace, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun H _ ↦ ?_
      by_cases hH : H a ∈ S
      · simp only [hH, ↓reduceIte]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single H]
          · simp [E, hH]
          · intro H' _ hH'; simp [E, Ne.symm hH']
          · simp
        · intro b' _ hb'; refine Finset.sum_eq_zero fun H' _ ↦ ?_; simp [Ne.symm hb']
        · simp
      · simp only [hH, ↓reduceIte]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun b' _ ↦ Finset.sum_eq_zero fun H' _ ↦ ?_
        simp [E, diagonal_apply, hH]
    rw [hE_eq]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    split_ifs
    · exact (trace_jointPost_additiveOracleRuntime_eq I x ρ p H).symm
    · rfl
  rw [htr_comp, htr_sum, Complex.re_sum]
  have hN : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hc : ((Fintype.card Y : ℂ)⁻¹ ^ Fintype.card X) =
      (((Fintype.card Y : ℝ)⁻¹ ^ Fintype.card X : ℝ) : ℂ) := by
    push_cast; rfl
  rw [ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun H _ ↦ ?_
    split_ifs
    · rw [hc, Complex.re_ofReal_mul,
        ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hN.le) _),
        ENNReal.ofReal_pow (inv_nonneg.mpr hN.le), ENNReal.ofReal_inv_of_pos hN,
        ENNReal.ofReal_natCast, ENNReal.inv_pow]
    · simp
  · intro H _
    split_ifs
    · rw [hc, Complex.re_ofReal_mul]
      exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hN.le) _) (SubState.trace_re_nonneg _)
    · simp

end Bridge

/-! ## Compressed-runtime preimage event weight bound -/

section EventWeight

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  {L : LocalSig} {W : QReg → Type*} {A : QReg}

private theorem rpow_eventWeight_preimage_compressedRuntime_le (I : L.Interp)
    (x : QuantumComp L (qromSpec X Y) W A) {q : ℕ} (hx : x.IsQueryBound (fun _ ↦ q))
    (ρ : SubState A) (S : Finset Y) :
    ((compressedRuntime X Y).eventWeight I (dbTargetProj (X := X) S) x
        (ρ.matrix ⊗ₖ (SubState.basis Database.empty).matrix)) ^ (2⁻¹ : ℝ) ≤
      (q : ℝ≥0∞) * ENNReal.ofReal ((8 : ℝ) * S.card / Fintype.card Y) ^ (2⁻¹ : ℝ) := by
  let Q := dbTargetProj (X := X) S
  let σ₀ := ρ.matrix ⊗ₖ (SubState.basis (Database.empty : Database X Y)).matrix
  have hσ₀ : σ₀.PosSemidef := (ρ.prod (SubState.basis Database.empty)).posSemidef
  have htr₀ : σ₀.trace.re ≤ 1 := (ρ.prod (SubState.basis Database.empty)).trace_re_le_one
  have hU : ∀ (i : Unit) (r : Unit),
      ((compressedRuntime X Y).step i).branch r = MatrixMap.conj (compressedOracle X Y) :=
    fun _ _ ↦ branch_compressedQuery_apply _
  have hρQ : MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ Q) σ₀ = 0 := by
    have hq0 : Q * (SubState.basis (Database.empty : Database X Y)).matrix = 0 := by
      ext D D'
      simp only [Q, dbTargetProj, SubState.matrix_basis, diagonal_mul, Matrix.single_apply,
        Matrix.zero_apply]
      by_cases hD : D = Database.empty
      · subst hD; simp
      · simp [Ne.symm hD]
    rw [MatrixMap.conj_apply]
    simp only [σ₀, ← mul_kronecker_mul, Matrix.one_mul, hq0, kronecker_zero, Matrix.zero_mul]
  have hcomm := QuantumRuntime.rpow_inv_two_eventWeight_le_commutators
    (s := (compressedRuntime X Y).step) (U := fun _ _ ↦ compressedOracle X Y) (Q := Q)
    I hU (conjTranspose_dbTargetProj S) (dbTargetProj_mul_self S)
    (SubState.basis Database.empty) x hσ₀ hρQ
  refine hcomm.trans ?_
  have hz : ∀ j ∉ Finset.range q, (compressedRuntime X Y).queryWeight I
      (QuantumRuntime.krausWeight fun (_ _ : Unit) ↦
        (1 ⊗ₖ Q) * compressedOracle X Y -
          compressedOracle X Y * (1 ⊗ₖ Q)) x σ₀ j ^ (2⁻¹ : ℝ) = 0 := by
    intro j hj
    rw [(compressedRuntime X Y).queryWeight_eq_zero_of_isQueryBound I hx Finset.univ (by simp)
      (by simpa using hj) σ₀, ENNReal.zero_rpow_of_pos (by norm_num)]
  change (∑' j, (compressedRuntime X Y).queryWeight I
      (QuantumRuntime.krausWeight fun (_ _ : Unit) ↦
        (1 ⊗ₖ Q) * compressedOracle X Y - compressedOracle X Y * (1 ⊗ₖ Q)) x σ₀ j ^ (2⁻¹ : ℝ)) ≤ _
  rw [tsum_eq_sum hz]
  have hstep (j : ℕ) : (compressedRuntime X Y).queryWeight I
      (QuantumRuntime.krausWeight fun (_ _ : Unit) ↦
        (1 ⊗ₖ Q) * compressedOracle X Y - compressedOracle X Y * (1 ⊗ₖ Q)) x σ₀ j ≤
      ENNReal.ofReal ((8 : ℝ) * S.card / Fintype.card Y) := by
    have hmono : (compressedRuntime X Y).queryWeight I
        (QuantumRuntime.krausWeight fun (_ _ : Unit) ↦
          (1 ⊗ₖ Q) * compressedOracle X Y - compressedOracle X Y * (1 ⊗ₖ Q)) x σ₀ j ≤
        (compressedRuntime X Y).queryWeight I
          (fun _ σ ↦ ENNReal.ofReal ((8 : ℝ) * S.card / Fintype.card Y) *
            ENNReal.ofReal σ.trace.re) x σ₀ j := by
      refine (compressedRuntime X Y).queryWeight_mono I (fun _ σ hσ ↦ ?_) x hσ₀ j
      rw [QuantumRuntime.krausWeight, tsum_fintype, Fintype.sum_unique]
      have hle := MatrixMap.ofReal_trace_conj_le
        (((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ Q) * compressedOracle X Y -
          compressedOracle X Y * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ Q))
        1 (r := (8 : ℝ) * S.card / Fintype.card Y) (by positivity)
        (posSemidef_compressedOracle_commutator S) hσ
      simpa only [Matrix.one_mul] using hle
    refine hmono.trans ?_
    rw [(compressedRuntime X Y).queryWeight_const_mul I]
    have htr := (compressedRuntime X Y).queryWeight_le_ofReal_trace I
      (w := fun _ σ ↦ ENNReal.ofReal σ.trace.re) (fun _ _ _ ↦ le_rfl) x hσ₀ j
    calc ENNReal.ofReal ((8 : ℝ) * S.card / Fintype.card Y) *
            (compressedRuntime X Y).queryWeight I (fun _ σ ↦ ENNReal.ofReal σ.trace.re) x σ₀ j
        ≤ ENNReal.ofReal ((8 : ℝ) * S.card / Fintype.card Y) * ENNReal.ofReal σ₀.trace.re := by
          gcongr
      _ ≤ ENNReal.ofReal ((8 : ℝ) * S.card / Fintype.card Y) * 1 := by
          gcongr; exact ENNReal.ofReal_le_one.mpr htr₀
      _ = _ := mul_one _
  calc ∑ j ∈ Finset.range q, (compressedRuntime X Y).queryWeight I
          (QuantumRuntime.krausWeight fun (_ _ : Unit) ↦
            (1 ⊗ₖ Q) * compressedOracle X Y - compressedOracle X Y * (1 ⊗ₖ Q)) x σ₀ j ^ (2⁻¹ : ℝ)
      ≤ ∑ _j ∈ Finset.range q, ENNReal.ofReal ((8 : ℝ) * S.card / Fintype.card Y) ^ (2⁻¹ : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ ENNReal.rpow_le_rpow (hstep j) (by norm_num)
    _ = (q : ℝ≥0∞) * ENNReal.ofReal ((8 : ℝ) * S.card / Fintype.card Y) ^ (2⁻¹ : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end EventWeight

end QromPreimageBound

namespace Quantum

/-- Multi-target QROM preimage bound for a `q`-query quantum adversary. For any finite target set
`S : Finset Y`, the probability of outputting `a : X` with `H a ∈ S` under a uniform random
function `H : X → Y` is at most `8 * |S| * (q + 1) ^ 2 / |Y|`. -/
theorem qromEvalDistMap₂_preimage_le
    {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    {L : LocalSig} (I : L.Interp) {A B : QReg}
    (x : QuantumComp₂ L (qromSpec X Y) A B X) {q : ℕ}
    (hq : x.IsQueryBound (fun _ ↦ q)) (ρ : SubState A) (S : Finset Y) :
    qromEvalDistMap₂ I x ρ (fun H a ↦ H a ∈ S) {True} ≤
      8 * (S.card : ℝ≥0∞) * ((q : ℝ≥0∞) + 1) ^ 2 / (Fintype.card Y : ℝ≥0∞) := by
  let Q := QromPreimageBound.dbTargetProj (X := X) S
  let σ₀ := ρ.matrix ⊗ₖ (SubState.basis (Database.empty : Database X Y)).matrix
  have hN : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hstep1 : qromEvalDistMap₂ I x ρ (fun H a ↦ H a ∈ S) {True} =
      ∑' a : X, ENNReal.ofReal (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ
        (compressAll X Y * QromPreimageBound.cellTargetDbProj a S * compressAll X Y))
        ((compressedRuntime X Y).jointPost I x ρ
          (QuantumComp₂.leafEquiv B X a)).matrix).trace.re := by
    rw [tsum_fintype, qromEvalDistMap₂,
      sampledEvalDistMap₂_apply _ _ _ _ _ (MeasurableSet.singleton True),
      Fintype.card_fun, Nat.cast_pow]
    have hH (H : X → Y) :
        (additiveOracleRuntime H).evalDist₂ I (x.map (fun a : X ↦ H a ∈ S)) ρ {True} =
          ∑ a : X, if H a ∈ S then
            ENNReal.ofReal ((additiveOracleRuntime H).jointPost I x ρ
              (QuantumComp₂.leafEquiv B X a)).matrix.trace.re
          else 0 := by
      rw [QuantumRuntime.evalDist₂_map_eq_evalDistMap]
      let x' : QuantumComp L (qromSpec X Y) (QuantumComp₂.Leaf B X) A := x
      change (additiveOracleRuntime H).evalDistMap I x' ρ _ {True} = _
      rw [QuantumRuntime.evalDistMap_apply _ _ _ _ _ (MeasurableSet.singleton True),
        ← (QuantumComp₂.leafEquiv B X).tsum_eq, tsum_fintype]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [x', Equiv.symm_apply_apply, Set.indicator_apply, Set.mem_singleton_iff,
        eq_iff_iff, iff_true, Pi.one_apply, mul_ite, mul_one, mul_zero]
    simp_rw [hH, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [mul_ite, mul_zero]
    exact QromPreimageBound.sum_preimage_trace_eq_compressed I x ρ
      (QuantumComp₂.leafEquiv B X a) a S
  have hrpow : (qromEvalDistMap₂ I x ρ (fun H a ↦ H a ∈ S) {True}) ^ (2⁻¹ : ℝ) ≤
      ENNReal.ofReal ((8 : ℝ) * S.card * ((q : ℝ) + 1) ^ 2 / Fintype.card Y) ^ (2⁻¹ : ℝ) := by
    rw [hstep1]
    have hmink := rpow_inv_two_tsum_le_of_le_add fun a : X ↦
      QromPreimageBound.rpow_trace_conj_cell_le a S
        ((compressedRuntime X Y).jointPost I x ρ (QuantumComp₂.leafEquiv B X a)).posSemidef
    have hev : (∑' a : X, ENNReal.ofReal (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ
          QromPreimageBound.dbTargetProj (X := X) S)
          (((compressedRuntime X Y).jointPost I x ρ
            (QuantumComp₂.leafEquiv B X a)).matrix :
              Matrix (B × Database X Y) (B × Database X Y) ℂ)).trace.re) =
        (compressedRuntime X Y).eventWeight I Q x σ₀ := by
      change _ = ∑' p, ENNReal.ofReal (MatrixMap.conj ((1 : Matrix p.1 p.1 ℂ) ⊗ₖ Q)
        (((compressedRuntime X Y).run I x).branch p σ₀)).trace.re
      rw [← (QuantumComp₂.leafEquiv B X).tsum_eq]
      rfl
    have htr : (∑' a : X, ENNReal.ofReal ((2 : ℝ) * S.card / Fintype.card Y) *
          ENNReal.ofReal ((compressedRuntime X Y).jointPost I x ρ
            (QuantumComp₂.leafEquiv B X a)).matrix.trace.re) ≤
        ENNReal.ofReal ((2 : ℝ) * S.card / Fintype.card Y) := by
      rw [ENNReal.tsum_mul_left]
      have hsum_le : (∑' a : X, ENNReal.ofReal ((compressedRuntime X Y).jointPost I x ρ
            (QuantumComp₂.leafEquiv B X a)).matrix.trace.re) ≤ 1 := by
        calc (∑' a : X, ENNReal.ofReal ((compressedRuntime X Y).jointPost I x ρ
                (QuantumComp₂.leafEquiv B X a)).matrix.trace.re)
            = ∑' p, ENNReal.ofReal (((compressedRuntime X Y).run I x).branch p σ₀).trace.re := by
              rw [← (QuantumComp₂.leafEquiv B X).tsum_eq]
              rfl
          _ ≤ ENNReal.ofReal σ₀.trace.re :=
              ((compressedRuntime X Y).run I x).isCPTNIFamily.tsum_ofReal_trace_re_le
                (ρ.prod (SubState.basis Database.empty)).posSemidef
          _ ≤ 1 := ENNReal.ofReal_le_one.mpr
              (ρ.prod (SubState.basis Database.empty)).trace_re_le_one
      calc ENNReal.ofReal ((2 : ℝ) * S.card / Fintype.card Y) *
              ∑' a : X, ENNReal.ofReal ((compressedRuntime X Y).jointPost I x ρ
                (QuantumComp₂.leafEquiv B X a)).matrix.trace.re
          ≤ ENNReal.ofReal ((2 : ℝ) * S.card / Fintype.card Y) * 1 := by gcongr
        _ = _ := mul_one _
    have hbound := QromPreimageBound.rpow_eventWeight_preimage_compressedRuntime_le I x hq ρ S
    have hcomb : (q : ℝ≥0∞) * ENNReal.ofReal ((8 : ℝ) * S.card / Fintype.card Y) ^ (2⁻¹ : ℝ) +
        ENNReal.ofReal ((2 : ℝ) * S.card / Fintype.card Y) ^ (2⁻¹ : ℝ) ≤
        ENNReal.ofReal ((8 : ℝ) * S.card * ((q : ℝ) + 1) ^ 2 / Fintype.card Y) ^ (2⁻¹ : ℝ) := by
      simp only [ENNReal.ofReal_rpow_inv_two]
      rw [← ENNReal.ofReal_natCast q, ← ENNReal.ofReal_mul (Nat.cast_nonneg q),
        ← ENNReal.ofReal_add (by positivity) (Real.sqrt_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hbase : (0 : ℝ) ≤ (2 : ℝ) * S.card / Fintype.card Y := by positivity
      have h8 : Real.sqrt ((8 : ℝ) * S.card / Fintype.card Y) =
          2 * Real.sqrt ((2 : ℝ) * S.card / Fintype.card Y) := by
        rw [show (8 : ℝ) * S.card / Fintype.card Y =
            4 * ((2 : ℝ) * S.card / Fintype.card Y) by ring,
          Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [h8, show (q : ℝ) * (2 * Real.sqrt ((2 : ℝ) * S.card / Fintype.card Y)) +
          Real.sqrt ((2 : ℝ) * S.card / Fintype.card Y) =
          (2 * (q : ℝ) + 1) * Real.sqrt ((2 : ℝ) * S.card / Fintype.card Y) by ring]
      have hsq : ((2 * (q : ℝ) + 1) * Real.sqrt ((2 : ℝ) * S.card / Fintype.card Y)) ^ 2 ≤
          (8 : ℝ) * S.card * ((q : ℝ) + 1) ^ 2 / Fintype.card Y := by
        rw [mul_pow, Real.sq_sqrt hbase]
        have hpoly : (2 * (q : ℝ) + 1) ^ 2 * 2 ≤ 8 * ((q : ℝ) + 1) ^ 2 := by
          have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
          nlinarith
        have hS0 : (0 : ℝ) ≤ (S.card : ℝ) / Fintype.card Y := by positivity
        calc (2 * (q : ℝ) + 1) ^ 2 * ((2 : ℝ) * S.card / Fintype.card Y)
            = ((2 * (q : ℝ) + 1) ^ 2 * 2) * ((S.card : ℝ) / Fintype.card Y) := by ring
          _ ≤ (8 * ((q : ℝ) + 1) ^ 2) * ((S.card : ℝ) / Fintype.card Y) :=
              mul_le_mul_of_nonneg_right hpoly hS0
          _ = _ := by ring
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (2 * (q : ℝ) + 1) *
          Real.sqrt ((2 : ℝ) * S.card / Fintype.card Y))]
      exact Real.sqrt_le_sqrt hsq
    calc (∑' a : X, ENNReal.ofReal (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ
            (compressAll X Y * QromPreimageBound.cellTargetDbProj a S * compressAll X Y))
            ((compressedRuntime X Y).jointPost I x ρ
              (QuantumComp₂.leafEquiv B X a)).matrix).trace.re) ^ (2⁻¹ : ℝ)
        ≤ (∑' a : X, ENNReal.ofReal (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ
              QromPreimageBound.dbTargetProj (X := X) S)
              (((compressedRuntime X Y).jointPost I x ρ
                (QuantumComp₂.leafEquiv B X a)).matrix :
                  Matrix (B × Database X Y) (B × Database X Y) ℂ)).trace.re) ^ (2⁻¹ : ℝ) +
            (∑' a : X, ENNReal.ofReal ((2 : ℝ) * S.card / Fintype.card Y) *
              ENNReal.ofReal ((compressedRuntime X Y).jointPost I x ρ
                (QuantumComp₂.leafEquiv B X a)).matrix.trace.re) ^ (2⁻¹ : ℝ) := hmink
      _ = (compressedRuntime X Y).eventWeight I Q x σ₀ ^ (2⁻¹ : ℝ) +
            (∑' a : X, ENNReal.ofReal ((2 : ℝ) * S.card / Fintype.card Y) *
              ENNReal.ofReal ((compressedRuntime X Y).jointPost I x ρ
                (QuantumComp₂.leafEquiv B X a)).matrix.trace.re) ^ (2⁻¹ : ℝ) := by rw [hev]
      _ ≤ (q : ℝ≥0∞) * ENNReal.ofReal ((8 : ℝ) * S.card / Fintype.card Y) ^ (2⁻¹ : ℝ) +
            ENNReal.ofReal ((2 : ℝ) * S.card / Fintype.card Y) ^ (2⁻¹ : ℝ) := by
          gcongr
      _ ≤ _ := hcomb
  have hle := (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2⁻¹)).mp hrpow
  refine hle.trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos hN, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_add (Nat.cast_nonneg q) (by norm_num),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    ENNReal.ofReal_ofNat, ENNReal.ofReal_one]

end Quantum
