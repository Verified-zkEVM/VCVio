/-
Copyright (c) 2026 Edgars Nemše, playfaculty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: playfaculty, Edgars Nemše
-/

module

public import VCVio.Quantum.Oracle.Model
import VCVio.Quantum.Oracle.Compressed.CollisionBlocks
import VCVio.Quantum.Oracle.Compressed.Equivalence

/-!
# Concrete QROM collision bound via the compressed oracle

This Lean module proves a concrete collision bound for `q`-query quantum random-oracle adversaries.
Under a uniform random function `H : X → Y`, outputting distinct inputs `a.1 ≠ a.2` with
`H a.1 = H a.2` has probability at most `4 * (q + 2) ^ 3 / |Y|`
(`Quantum.qromEvalDistMap₂_collision_le`).

The proof proceeds in three stages:
1. A two-cell positive-semidefinite Gram-matrix inequality bounds the decompression leak from
   collision-free compressed databases onto equal-value pairs by `16 / |Y|`. An explicit register
   split lifts this bound to arbitrary finite domains `X` and finite additive abelian groups `Y`.
2. Compressed-oracle equivalence (`VCVio.Quantum.Oracle.Compressed.Equivalence`) bridges
   `qromEvalDistMap₂` to the post-state of `compressedRuntime X Y`.
3. The collision potential certificate (`VCVio.Quantum.Oracle.Compressed.CollisionBlocks`) bounds
   the `q`-query compressed-database collision weight by `(7 * q + 5) * q ^ 2 / (4 * |Y|)`.
   Combining the two bounds gives
   `2 * ((7 * q + 5) * q ^ 2 / (4 * |Y|)) + 16 / |Y| ≤ 4 * (q + 2) ^ 3 / |Y|` for all `q : ℕ`.

## References

* M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum Indifferentiability*,
  CRYPTO 2019 (IACR ePrint 2018/276).
-/

public section

open MeasureTheory Matrix Quantum
open scoped ENNReal Kronecker ComplexOrder

namespace QromCollisionBound

/-! ## Elementary PSD helpers -/

private theorem posSemidef_one_kronecker {M N : Type*} [DecidableEq M]
    {A : Matrix N N ℂ} (hA : A.PosSemidef) :
    ((1 : Matrix M M ℂ) ⊗ₖ A).PosSemidef := by
  have h : (1 : Matrix M M ℂ) ⊗ₖ A =
      (blockDiagonal fun _ : M ↦ A).submatrix Prod.swap Prod.swap := by
    ext ⟨m, n⟩ ⟨m', n'⟩
    by_cases hm : m = m' <;> simp [blockDiagonal_apply, hm]
  rw [h]
  exact (posSemidef_blockDiagonal fun _ ↦ hA).submatrix Prod.swap

private theorem trace_conj_add_le_two_mul {J O : Type*} [Fintype J] [Fintype O]
    (A B : Matrix O J ℂ) {ρ : Matrix J J ℂ} (hρ : ρ.PosSemidef) :
    (MatrixMap.conj (A + B) ρ).trace.re ≤
      2 * (MatrixMap.conj A ρ).trace.re + 2 * (MatrixMap.conj B ρ).trace.re := by
  have hnn : 0 ≤ (MatrixMap.conj (A - B) ρ).trace.re :=
    (hρ.mul_mul_conjTranspose_same (A - B)).trace_re_nonneg
  have he : MatrixMap.conj (A + B) ρ + MatrixMap.conj (A - B) ρ =
      (MatrixMap.conj A ρ + MatrixMap.conj B ρ) + (MatrixMap.conj A ρ + MatrixMap.conj B ρ) := by
    simp only [MatrixMap.conj_apply, conjTranspose_add, conjTranspose_sub,
      Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have ht := congrArg (fun M ↦ M.trace.re) he
  simp only [Matrix.trace_add, Complex.add_re] at ht
  linarith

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

/-! ## Two-cell compression leak bound -/

section TwoCell

variable (Y : Type*) [Fintype Y] [DecidableEq Y]

private noncomputable def cellDelta : Option Y → ℂ
  | none => 1
  | some _ => -cellAmp Y

omit [DecidableEq Y] in
private theorem star_cellDelta (u : Option Y) : star (cellDelta Y u) = cellDelta Y u := by
  cases u with
  | none => simp [cellDelta]
  | some _ => simp [cellDelta]

private noncomputable def cellRankOne : Matrix (Option Y) (Option Y) ℂ :=
  Matrix.vecMulVec (cellDelta Y) (cellDelta Y)

omit [DecidableEq Y] in
private theorem conjTranspose_cellRankOne : (cellRankOne Y)ᴴ = cellRankOne Y := by
  ext u v
  simp [cellRankOne, Matrix.vecMulVec_apply, star_cellDelta, mul_comm]

private theorem cellCompress_eq_one_sub_cellRankOne :
    cellCompress Y = 1 - cellRankOne Y := by
  ext u v
  rcases u with _ | y <;> rcases v with _ | y' <;>
    simp [cellRankOne, cellDelta, Matrix.vecMulVec_apply, Matrix.one_apply, cellAmp_mul_self]

omit [DecidableEq Y] in
private theorem cellRankOne_mul_self [Nonempty Y] :
    cellRankOne Y * cellRankOne Y = (2 : ℝ) • cellRankOne Y := by
  have hN : (Fintype.card Y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ w : Option Y, cellDelta Y w * cellDelta Y w = (2 : ℂ) := by
    rw [Fintype.sum_option]
    simp only [cellDelta, mul_one, neg_mul_neg, cellAmp_mul_self, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hN]
    norm_num
  ext u v
  simp only [Matrix.mul_apply, cellRankOne, Matrix.vecMulVec_apply, Matrix.smul_apply,
    Complex.real_smul, Complex.ofReal_ofNat]
  calc ∑ w : Option Y, cellDelta Y u * cellDelta Y w * (cellDelta Y w * cellDelta Y v)
      = (cellDelta Y u * cellDelta Y v) * ∑ w : Option Y, cellDelta Y w * cellDelta Y w := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        ring
    _ = 2 * (cellDelta Y u * cellDelta Y v) := by rw [hsum, mul_comm]

private theorem posSemidef_two_sub_cellRankOne [Nonempty Y] :
    ((2 : ℝ) • (1 : Matrix (Option Y) (Option Y) ℂ) - cellRankOne Y).PosSemidef := by
  have heq : (2 : ℝ) • (1 : Matrix (Option Y) (Option Y) ℂ) - cellRankOne Y =
      ((2 : ℝ)⁻¹) • (((2 : ℝ) • 1 - cellRankOne Y)ᴴ * ((2 : ℝ) • 1 - cellRankOne Y)) := by
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, conjTranspose_cellRankOne,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, cellRankOne_mul_self]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
      smul_sub, star_trivial]
    ext u v
    simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast
    ring
  rw [heq]
  exact (posSemidef_conjTranspose_mul_self _).smul (by norm_num)

private noncomputable def twoCellEqProj :
    Matrix (Option Y × Option Y) (Option Y × Option Y) ℂ :=
  diagonal fun p ↦ if ∃ y : Y, p = (some y, some y) then 1 else 0

private theorem conjTranspose_twoCellEqProj : (twoCellEqProj Y)ᴴ = twoCellEqProj Y := by
  rw [twoCellEqProj, diagonal_conjTranspose]
  congr 1
  funext p
  simp only [Pi.star_apply]
  split_ifs <;> simp

private theorem twoCellEqProj_mul_self :
    twoCellEqProj Y * twoCellEqProj Y = twoCellEqProj Y := by
  rw [twoCellEqProj, diagonal_mul_diagonal]
  congr 1
  funext p
  split_ifs <;> simp

private theorem twoCellEqProj_submatrix_swap :
    (twoCellEqProj Y).submatrix Prod.swap Prod.swap = twoCellEqProj Y := by
  ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
  simp only [submatrix_apply, Prod.swap_prod_mk, twoCellEqProj, diagonal_apply, Prod.mk.injEq]
  by_cases h1 : u₁ = v₁ <;> by_cases h2 : u₂ = v₂
  · subst h1; subst h2
    simp only [and_self, ↓reduceIte]
    congr 1
    exact propext ⟨fun ⟨y, hy1, hy2⟩ ↦ ⟨y, hy2, hy1⟩, fun ⟨y, hy1, hy2⟩ ↦ ⟨y, hy2, hy1⟩⟩
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private theorem gram_twoCellEqProj_mul_one_kronecker_cellRankOne :
    (twoCellEqProj Y * ((1 : Matrix (Option Y) (Option Y) ℂ) ⊗ₖ cellRankOne Y))ᴴ *
        (twoCellEqProj Y * ((1 : Matrix (Option Y) (Option Y) ℂ) ⊗ₖ cellRankOne Y)) =
      ((Fintype.card Y : ℝ)⁻¹) •
        (blockDiagonal fun u : Option Y ↦ if u.isSome then cellRankOne Y else 0).submatrix
          Prod.swap Prod.swap := by
  have hM : twoCellEqProj Y * ((1 : Matrix (Option Y) (Option Y) ℂ) ⊗ₖ cellRankOne Y) =
      Matrix.of fun p q : Option Y × Option Y ↦
        if (∃ y : Y, p.1 = some y ∧ p.2 = some y) ∧ p.1 = q.1 then
          cellRankOne Y p.2 q.2 else 0 := by
    ext ⟨w₁, w₂⟩ ⟨u₁, u₂⟩
    rw [twoCellEqProj, diagonal_mul]
    simp only [Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : ∃ y : Y, w₁ = some y ∧ w₂ = some y <;> by_cases h2 : w₁ = u₁ <;>
      simp [h1, h2]
  rw [hM]
  ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.smul_apply, submatrix_apply, Prod.swap_prod_mk, blockDiagonal_apply, Complex.real_smul]
  by_cases huv : u₁ = v₁
  · subst v₁
    rw [Finset.sum_eq_single u₁]
    · rcases u₁ with _ | y
      · simp
      · rw [Finset.sum_eq_single (some y)]
        · have hex : (∃ y₁ : Y, some y = some y₁ ∧ some y = some y₁) ∧ some y = some y :=
            ⟨⟨y, rfl, rfl⟩, rfl⟩
          rw [ite_eq_left hex, ite_eq_left hex]
          simp only [Option.isSome_some, ↓reduceIte, cellRankOne,
            Matrix.vecMulVec_apply, star_mul', star_cellDelta]
          change (-cellAmp Y) * cellDelta Y u₂ * ((-cellAmp Y) * cellDelta Y v₂) =
            (((Fintype.card Y : ℝ)⁻¹ : ℝ) : ℂ) * (cellDelta Y u₂ * cellDelta Y v₂)
          push_cast
          calc (-cellAmp Y) * cellDelta Y u₂ * ((-cellAmp Y) * cellDelta Y v₂)
              = (cellAmp Y * cellAmp Y) * (cellDelta Y u₂ * cellDelta Y v₂) := by ring
            _ = (Fintype.card Y : ℂ)⁻¹ * (cellDelta Y u₂ * cellDelta Y v₂) := by
                rw [cellAmp_mul_self]
        · intro w₂ _ hw₂
          have hnex : ¬((∃ y₁ : Y, some y = some y₁ ∧ w₂ = some y₁) ∧ some y = some y) := by
            rintro ⟨⟨y₁, hy1, hy2⟩, _⟩
            exact hw₂ (hy2.trans hy1.symm)
          rw [ite_eq_right hnex]
          simp
        · simp
    · intro w₁ _ hw₁
      refine Finset.sum_eq_zero fun w₂ _ ↦ ?_
      simp [hw₁]
    · simp
  · simp only [huv, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun w₁ _ ↦ Finset.sum_eq_zero fun w₂ _ ↦ ?_
    by_cases h1 : w₁ = u₁
    · subst h1
      simp [huv]
    · simp [h1]

private theorem posSemidef_twoCell_right [Nonempty Y] :
    (((2 : ℝ) / Fintype.card Y) •
        (1 : Matrix (Option Y × Option Y) (Option Y × Option Y) ℂ) -
      (twoCellEqProj Y * ((1 : Matrix (Option Y) (Option Y) ℂ) ⊗ₖ cellRankOne Y))ᴴ *
        (twoCellEqProj Y *
          ((1 : Matrix (Option Y) (Option Y) ℂ) ⊗ₖ cellRankOne Y))).PosSemidef := by
  rw [gram_twoCellEqProj_mul_one_kronecker_cellRankOne]
  have heq : ((2 : ℝ) / Fintype.card Y) •
        (1 : Matrix (Option Y × Option Y) (Option Y × Option Y) ℂ) -
      ((Fintype.card Y : ℝ)⁻¹) •
        (blockDiagonal fun u : Option Y ↦ if u.isSome then cellRankOne Y else 0).submatrix
          Prod.swap Prod.swap =
      ((Fintype.card Y : ℝ)⁻¹) •
        (blockDiagonal fun u : Option Y ↦
          if u.isSome then (2 : ℝ) • 1 - cellRankOne Y else (2 : ℝ) • 1).submatrix
          Prod.swap Prod.swap := by
    ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
    simp only [Matrix.sub_apply, Matrix.smul_apply, submatrix_apply, Prod.swap_prod_mk,
      blockDiagonal_apply, Matrix.one_apply, Prod.mk.injEq, Complex.real_smul]
    by_cases huv : u₁ = v₁
    · subst v₁
      cases u₁ with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, true_and,
          Matrix.zero_apply, mul_zero, sub_zero, Matrix.smul_apply, Matrix.one_apply,
          Complex.real_smul]
        push_cast
        ring
      | some y =>
        simp only [Option.isSome_some, ↓reduceIte, true_and, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, Complex.real_smul]
        push_cast
        ring
    · simp [huv]
  rw [heq]
  refine ((posSemidef_blockDiagonal fun u ↦ ?_).submatrix Prod.swap).smul (by positivity)
  cases u with
  | none => exact PosSemidef.one.smul (by norm_num)
  | some _ => exact posSemidef_two_sub_cellRankOne Y

private theorem posSemidef_twoCell_left [Nonempty Y] :
    (((2 : ℝ) / Fintype.card Y) •
        (1 : Matrix (Option Y × Option Y) (Option Y × Option Y) ℂ) -
      (twoCellEqProj Y * (cellRankOne Y ⊗ₖ cellCompress Y))ᴴ *
        (twoCellEqProj Y * (cellRankOne Y ⊗ₖ cellCompress Y))).PosSemidef := by
  have h1 : (((2 : ℝ) / Fintype.card Y) •
        (1 : Matrix (Option Y × Option Y) (Option Y × Option Y) ℂ) -
      (twoCellEqProj Y * (cellRankOne Y ⊗ₖ (1 : Matrix (Option Y) (Option Y) ℂ)))ᴴ *
        (twoCellEqProj Y *
          (cellRankOne Y ⊗ₖ (1 : Matrix (Option Y) (Option Y) ℂ)))).PosSemidef := by
    have hs := (posSemidef_twoCell_right Y).submatrix Prod.swap
    have hmul : ((twoCellEqProj Y * ((1 : Matrix (Option Y) (Option Y) ℂ) ⊗ₖ cellRankOne Y))ᴴ *
        (twoCellEqProj Y * ((1 : Matrix (Option Y) (Option Y) ℂ) ⊗ₖ cellRankOne Y))).submatrix
          Prod.swap Prod.swap =
        (twoCellEqProj Y * (cellRankOne Y ⊗ₖ (1 : Matrix (Option Y) (Option Y) ℂ)))ᴴ *
          (twoCellEqProj Y * (cellRankOne Y ⊗ₖ (1 : Matrix (Option Y) (Option Y) ℂ))) := by
      have hsub : (twoCellEqProj Y *
            ((1 : Matrix (Option Y) (Option Y) ℂ) ⊗ₖ cellRankOne Y)).submatrix
          Prod.swap Prod.swap =
          twoCellEqProj Y * (cellRankOne Y ⊗ₖ (1 : Matrix (Option Y) (Option Y) ℂ)) := by
        rw [submatrix_mul _ _ Prod.swap Prod.swap Prod.swap Prod.swap_bijective,
          twoCellEqProj_submatrix_swap]
        congr 1
        ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
        simp [kroneckerMap_apply, mul_comm]
      rw [submatrix_mul _ _ Prod.swap Prod.swap Prod.swap Prod.swap_bijective,
        ← conjTranspose_submatrix, hsub]
    have hsub_all : (((2 : ℝ) / Fintype.card Y) •
          (1 : Matrix (Option Y × Option Y) (Option Y × Option Y) ℂ) -
        (twoCellEqProj Y * ((1 : Matrix (Option Y) (Option Y) ℂ) ⊗ₖ cellRankOne Y))ᴴ *
          (twoCellEqProj Y * ((1 : Matrix (Option Y) (Option Y) ℂ) ⊗ₖ cellRankOne Y))).submatrix
          Prod.swap Prod.swap =
        ((2 : ℝ) / Fintype.card Y) • 1 -
          (twoCellEqProj Y * (cellRankOne Y ⊗ₖ (1 : Matrix (Option Y) (Option Y) ℂ)))ᴴ *
            (twoCellEqProj Y * (cellRankOne Y ⊗ₖ (1 : Matrix (Option Y) (Option Y) ℂ))) := by
      rw [← hmul]
      ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
      simp only [submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Prod.swap_prod_mk, Prod.mk.injEq, and_comm]
    rwa [hsub_all] at hs
  have h2 := h1.conjTranspose_mul_mul_same
    ((1 : Matrix (Option Y) (Option Y) ℂ) ⊗ₖ cellCompress Y)
  have hunit : ((1 : Matrix (Option Y) (Option Y) ℂ) ⊗ₖ cellCompress Y)ᴴ *
      ((1 : Matrix (Option Y) (Option Y) ℂ) ⊗ₖ cellCompress Y) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_cellCompress,
      ← mul_kronecker_mul, Matrix.one_mul, cellCompress_mul_self, one_kronecker_one]
  have hkron : (cellRankOne Y ⊗ₖ (1 : Matrix (Option Y) (Option Y) ℂ)) *
      ((1 : Matrix (Option Y) (Option Y) ℂ) ⊗ₖ cellCompress Y) =
      cellRankOne Y ⊗ₖ cellCompress Y := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hunit] at h2
  convert h2 using 1
  simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1 : Matrix (Option Y) (Option Y) ℂ) ⊗ₖ cellCompress Y)ᴴ,
    ← conjTranspose_mul, hkron]

private theorem posSemidef_twoCell_leak [Nonempty Y] :
    (((8 : ℝ) / Fintype.card Y) •
        (1 : Matrix (Option Y × Option Y) (Option Y × Option Y) ℂ) -
      (twoCellEqProj Y * (cellCompress Y ⊗ₖ cellCompress Y) * (1 - twoCellEqProj Y))ᴴ *
        (twoCellEqProj Y * (cellCompress Y ⊗ₖ cellCompress Y) *
          (1 - twoCellEqProj Y))).PosSemidef := by
  let Q₂ := twoCellEqProj Y
  let A := Q₂ * ((1 : Matrix (Option Y) (Option Y) ℂ) ⊗ₖ cellRankOne Y) * (1 - Q₂)
  let B := Q₂ * (cellRankOne Y ⊗ₖ cellCompress Y) * (1 - Q₂)
  have hsplit : Q₂ * (cellCompress Y ⊗ₖ cellCompress Y) * (1 - Q₂) = -(A + B) := by
    have hSS : cellCompress Y ⊗ₖ cellCompress Y =
        1 - ((1 : Matrix (Option Y) (Option Y) ℂ) ⊗ₖ cellRankOne Y) -
          (cellRankOne Y ⊗ₖ cellCompress Y) := by
      ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
      simp only [kroneckerMap_apply, Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq,
        cellCompress_eq_one_sub_cellRankOne]
      by_cases h1 : u₁ = v₁ <;> by_cases h2 : u₂ = v₂ <;> simp [h1, h2] <;> ring
    have hQ0 : Q₂ * (1 - Q₂) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, twoCellEqProj_mul_self, sub_self]
    calc Q₂ * (cellCompress Y ⊗ₖ cellCompress Y) * (1 - Q₂)
        = (Q₂ * 1 - Q₂ * ((1 : Matrix (Option Y) (Option Y) ℂ) ⊗ₖ cellRankOne Y) -
            Q₂ * (cellRankOne Y ⊗ₖ cellCompress Y)) * (1 - Q₂) := by
          rw [hSS]
          simp only [Matrix.mul_sub]
      _ = Q₂ * (1 - Q₂) - A - B := by
          rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one]
      _ = -(A + B) := by rw [hQ0]; abel
  have liftComp : ∀ {M : Matrix (Option Y × Option Y) (Option Y × Option Y) ℂ},
      (((2 : ℝ) / Fintype.card Y) • 1 - Mᴴ * M).PosSemidef →
      (((2 : ℝ) / Fintype.card Y) • 1 - (M * (1 - Q₂))ᴴ * (M * (1 - Q₂))).PosSemidef := by
    intro M hM
    have h := posSemidef_sub_conj_proj_compl (by positivity)
      (conjTranspose_twoCellEqProj Y) (twoCellEqProj_mul_self Y) hM
    convert h using 1
    rw [conjTranspose_mul]
    simp only [Q₂, Matrix.mul_assoc]
  have hA : (((2 : ℝ) / Fintype.card Y) • 1 - Aᴴ * A).PosSemidef :=
    liftComp (posSemidef_twoCell_right Y)
  have hB : (((2 : ℝ) / Fintype.card Y) • 1 - Bᴴ * B).PosSemidef :=
    liftComp (posSemidef_twoCell_left Y)
  have hpar := posSemidef_two_mul_add_sub_add A B
  have hsum := ((hA.add hB).smul (by norm_num : (0 : ℝ) ≤ 2)).add hpar
  change (((8 : ℝ) / Fintype.card Y) • 1 -
    (Q₂ * (cellCompress Y ⊗ₖ cellCompress Y) * (1 - Q₂))ᴴ *
      (Q₂ * (cellCompress Y ⊗ₖ cellCompress Y) * (1 - Q₂))).PosSemidef
  rw [hsplit, conjTranspose_neg, neg_mul_neg]
  convert hsum using 1
  simp only [smul_add, smul_sub, smul_smul]
  have h8 : (8 : ℝ) / Fintype.card Y =
      2 * ((2 : ℝ) / Fintype.card Y) + 2 * ((2 : ℝ) / Fintype.card Y) := by
    ring
  rw [h8, add_smul]
  abel

end TwoCell

/-! ## Lifting the two-cell bound to full databases -/

section DatabaseLift

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

private def twoCellSplit {x₁ x₂ : X} (hx : x₁ ≠ x₂) :
    Database X Y ≃ (Option Y × Option Y) × ({x : X // x ≠ x₁ ∧ x ≠ x₂} → Option Y) where
  toFun D := ((D x₁, D x₂), fun j ↦ D j.val)
  invFun p x :=
    if h1 : x = x₁ then p.1.1 else if h2 : x = x₂ then p.1.2 else p.2 ⟨x, h1, h2⟩
  left_inv D := by
    funext x
    by_cases h1 : x = x₁
    · subst h1; simp
    · by_cases h2 : x = x₂
      · subst h2; simp [h1]
      · simp [h1, h2]
  right_inv p := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp
    · simp [hx.symm]
    · funext ⟨x, h1, h2⟩
      simp [h1, h2]

private noncomputable def pairCollProj (x₁ x₂ : X) :
    Matrix (Database X Y) (Database X Y) ℂ :=
  diagonal fun D ↦ if ∃ y : Y, D x₁ = some y ∧ D x₂ = some y then 1 else 0

private noncomputable def compressPair (x₁ x₂ : X) :
    Matrix (Database X Y) (Database X Y) ℂ :=
  piKron fun x ↦ if x = x₁ ∨ x = x₂ then cellCompress Y else 1

omit [DecidableEq X] [Fintype Y] in
private theorem conjTranspose_pairCollProj (x₁ x₂ : X) :
    (pairCollProj (Y := Y) x₁ x₂)ᴴ = pairCollProj x₁ x₂ := by
  rw [pairCollProj, diagonal_conjTranspose]
  congr 1
  funext D
  simp only [Pi.star_apply]
  split_ifs <;> simp

private theorem pairCollProj_mul_self (x₁ x₂ : X) :
    pairCollProj (Y := Y) x₁ x₂ * pairCollProj x₁ x₂ = pairCollProj x₁ x₂ := by
  rw [pairCollProj, diagonal_mul_diagonal]
  congr 1
  funext D
  split_ifs <;> simp

private theorem conjTranspose_compressPair (x₁ x₂ : X) :
    (compressPair (Y := Y) x₁ x₂)ᴴ = compressPair x₁ x₂ := by
  rw [compressPair, conjTranspose_piKron]
  congr 1
  funext x
  split_ifs
  · exact conjTranspose_cellCompress Y
  · exact conjTranspose_one

private theorem compressPair_mul_self [Nonempty Y] (x₁ x₂ : X) :
    compressPair (Y := Y) x₁ x₂ * compressPair x₁ x₂ = 1 := by
  rw [compressPair, piKron_mul]
  convert piKron_one (ι := X) (Z := Option Y) using 2
  funext x
  split_ifs
  · exact cellCompress_mul_self Y
  · exact Matrix.mul_one 1

private theorem pairCollProj_eq_sum_piKron {x₁ x₂ : X} :
    pairCollProj (Y := Y) x₁ x₂ =
      ∑ y : Y, piKron fun x : X ↦
        if x = x₁ ∨ x = x₂ then Matrix.single (some y) (some y) (1 : ℂ) else 1 := by
  ext D D'
  rw [pairCollProj, diagonal_apply, Matrix.sum_apply]
  by_cases hDD' : D = D'
  · subst D'
    simp only [↓reduceIte, piKron_apply]
    have hterm (y : Y) :
        (∏ x : X, (if x = x₁ ∨ x = x₂ then Matrix.single (some y) (some y) (1 : ℂ) else 1)
          (D x) (D x)) =
        if D x₁ = some y ∧ D x₂ = some y then (1 : ℂ) else 0 := by
      have h1 : ∀ x : X, (if x = x₁ ∨ x = x₂ then Matrix.single (some y) (some y) (1 : ℂ) else 1)
          (D x) (D x) = if (x = x₁ ∨ x = x₂) → D x = some y then 1 else 0 := by
        intro x
        by_cases hx : x = x₁ ∨ x = x₂
        · rw [ite_eq_left hx]
          simp only [hx, true_imp_iff, Matrix.single_apply, and_self]
          congr 1
          exact propext eq_comm
        · simp [hx]
      simp_rw [h1]
      rw [Fintype.prod_boole]
      congr 1
      exact propext ⟨fun h ↦ ⟨h x₁ (Or.inl rfl), h x₂ (Or.inr rfl)⟩,
        fun ⟨h1, h2⟩ x hx ↦ hx.elim (fun e ↦ e ▸ h1) (fun e ↦ e ▸ h2)⟩
    simp_rw [hterm]
    by_cases hex : ∃ y : Y, D x₁ = some y ∧ D x₂ = some y
    · obtain ⟨y₀, hy1, hy2⟩ := hex
      rw [ite_eq_left ⟨y₀, hy1, hy2⟩, Finset.sum_eq_single y₀]
      · simp [hy1, hy2]
      · intro y _ hy
        have : D x₁ ≠ some y := by rw [hy1]; exact fun h ↦ hy (Option.some.inj h).symm
        simp [this]
      · simp
    · rw [ite_eq_right hex]
      refine (Finset.sum_eq_zero fun y _ ↦ ?_).symm
      rw [ite_eq_right fun h ↦ hex ⟨y, h⟩]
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

private theorem compressAll_mul_pairCollProj_mul_compressAll [Nonempty Y] (x₁ x₂ : X) :
    compressAll X Y * pairCollProj x₁ x₂ * compressAll X Y =
      compressPair x₁ x₂ * pairCollProj x₁ x₂ * compressPair x₁ x₂ := by
  rw [pairCollProj_eq_sum_piKron, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [compressAll, compressPair, piKron_mul]
  congr 1
  funext x
  split_ifs
  · rfl
  · rw [Matrix.mul_one, cellCompress_mul_self, Matrix.one_mul, Matrix.mul_one]

private theorem pairCollProj_eq_liftBlocks {x₁ x₂ : X} (hx : x₁ ≠ x₂) :
    pairCollProj (Y := Y) x₁ x₂ =
      liftBlocks (twoCellSplit (Y := Y) hx) (fun _ ↦ twoCellEqProj Y) := by
  ext D D'
  rw [pairCollProj, diagonal_apply, liftBlocks, submatrix_apply, blockDiagonal_apply]
  by_cases hDD' : D = D'
  · subst D'
    simp only [↓reduceIte, twoCellSplit, Equiv.coe_fn_mk, twoCellEqProj, diagonal_apply,
      Prod.mk.injEq]
  · rw [ite_eq_right hDD']
    symm
    split_ifs with hrest
    · simp only [twoCellSplit, Equiv.coe_fn_mk, twoCellEqProj, diagonal_apply, Prod.mk.injEq]
      split_ifs with h12
      · exfalso
        apply hDD'
        funext x
        by_cases h1 : x = x₁
        · subst h1; exact h12.1
        · by_cases h2 : x = x₂
          · subst h2; exact h12.2
          · exact congrFun hrest ⟨x, h1, h2⟩
      · rfl
      · rfl
    · rfl

private theorem compressPair_eq_liftBlocks {x₁ x₂ : X} (hx : x₁ ≠ x₂) :
    compressPair (Y := Y) x₁ x₂ =
      liftBlocks (twoCellSplit (Y := Y) hx) (fun _ ↦ cellCompress Y ⊗ₖ cellCompress Y) := by
  ext D D'
  rw [compressPair, piKron_apply, liftBlocks, submatrix_apply, blockDiagonal_apply]
  have hrest_iff : (twoCellSplit (Y := Y) hx D).2 = (twoCellSplit (Y := Y) hx D').2 ↔
      ∀ x : X, x ≠ x₁ → x ≠ x₂ → D x = D' x := by
    simp only [twoCellSplit, Equiv.coe_fn_mk, funext_iff, Subtype.forall, and_imp]
  by_cases hrest : ∀ x : X, x ≠ x₁ → x ≠ x₂ → D x = D' x
  · rw [ite_eq_left (hrest_iff.mpr hrest)]
    simp only [twoCellSplit, Equiv.coe_fn_mk, kroneckerMap_apply]
    have hprod : ∏ x : X, (if x = x₁ ∨ x = x₂ then cellCompress Y else 1) (D x) (D' x) =
        ∏ x ∈ ({x₁, x₂} : Finset X), cellCompress Y (D x) (D' x) := by
      rw [← Finset.prod_subset (Finset.subset_univ ({x₁, x₂} : Finset X))]
      · refine Finset.prod_congr rfl fun x hx' ↦ ?_
        have hor : x = x₁ ∨ x = x₂ := by simpa using hx'
        simp [hor]
      · intro x _ hx'
        have h1 : x ≠ x₁ := fun e ↦ hx' (by simp [e])
        have h2 : x ≠ x₂ := fun e ↦ hx' (by simp [e])
        simp [h1, h2, Matrix.one_apply, hrest x h1 h2]
    rw [hprod, Finset.prod_pair hx]
  · rw [ite_eq_right (fun h ↦ hrest (hrest_iff.mp h))]
    push Not at hrest
    obtain ⟨x₀, h1, h2, hne⟩ := hrest
    refine Finset.prod_eq_zero (Finset.mem_univ x₀) ?_
    simp [h1, h2, hne]

private theorem posSemidef_database_pair_leak [Nonempty Y] {x₁ x₂ : X} (hx : x₁ ≠ x₂) :
    let Phat := compressAll X Y * pairCollProj x₁ x₂ * compressAll X Y
    let Q := labelProjector (α := ℂ) (Database.collisionLabel (X := X) (Y := Y)) true
    (((8 : ℝ) / Fintype.card Y) • (1 : Matrix (Database X Y) (Database X Y) ℂ) -
      (Phat * (1 - Q))ᴴ * (Phat * (1 - Q))).PosSemidef := by
  classical
  let e := twoCellSplit (Y := Y) hx
  let Phat := compressAll X Y * pairCollProj x₁ x₂ * compressAll X Y
  let Q := labelProjector (α := ℂ) (Database.collisionLabel (X := X) (Y := Y)) true
  have h1 : (((8 : ℝ) / Fintype.card Y) • (1 : Matrix (Database X Y) (Database X Y) ℂ) -
      (pairCollProj x₁ x₂ * compressPair x₁ x₂ * (1 - pairCollProj x₁ x₂))ᴴ *
        (pairCollProj x₁ x₂ * compressPair x₁ x₂ * (1 - pairCollProj x₁ x₂))).PosSemidef := by
    have hb := posSemidef_liftBlocks e
      (fun _ ↦ posSemidef_twoCell_leak Y)
    have heq : liftBlocks e (fun _ ↦ ((8 : ℝ) / Fintype.card Y) • 1 -
        (twoCellEqProj Y * (cellCompress Y ⊗ₖ cellCompress Y) * (1 - twoCellEqProj Y))ᴴ *
          (twoCellEqProj Y * (cellCompress Y ⊗ₖ cellCompress Y) * (1 - twoCellEqProj Y))) =
        ((8 : ℝ) / Fintype.card Y) • 1 -
          (pairCollProj x₁ x₂ * compressPair x₁ x₂ * (1 - pairCollProj x₁ x₂))ᴴ *
            (pairCollProj x₁ x₂ * compressPair x₁ x₂ * (1 - pairCollProj x₁ x₂)) := by
      change liftBlocks e (((8 : ℝ) / Fintype.card Y) • 1 -
        (fun _ ↦ (twoCellEqProj Y * (cellCompress Y ⊗ₖ cellCompress Y) * (1 - twoCellEqProj Y))ᴴ) *
          (fun _ ↦ twoCellEqProj Y * (cellCompress Y ⊗ₖ cellCompress Y) *
            (1 - twoCellEqProj Y))) = _
      rw [liftBlocks_sub, liftBlocks_smul, liftBlocks_one, liftBlocks_mul, liftBlocks_adjoint]
      have hinner : liftBlocks e (fun _ ↦
          twoCellEqProj Y * (cellCompress Y ⊗ₖ cellCompress Y) * (1 - twoCellEqProj Y)) =
          pairCollProj x₁ x₂ * compressPair x₁ x₂ * (1 - pairCollProj x₁ x₂) := by
        change liftBlocks e ((fun _ ↦ twoCellEqProj Y) *
          (fun _ ↦ cellCompress Y ⊗ₖ cellCompress Y) *
          (1 - fun _ ↦ twoCellEqProj Y)) = _
        rw [liftBlocks_mul, liftBlocks_mul, liftBlocks_sub, liftBlocks_one,
          ← pairCollProj_eq_liftBlocks hx, ← compressPair_eq_liftBlocks hx]
      rw [hinner]
    rwa [heq] at hb
  have hQ_sub : (1 - pairCollProj (Y := Y) x₁ x₂) * (1 - Q) = 1 - Q := by
    ext D D'
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply]
    have hzero : (pairCollProj (Y := Y) x₁ x₂ * (1 - Q)) D D' = 0 := by
      rw [pairCollProj, diagonal_mul]
      split_ifs with hex
      · obtain ⟨y, hy1, hy2⟩ := hex
        have hnotfree : ¬D.CollisionFree := fun hf ↦ hx (hf x₁ x₂ y hy1 hy2)
        have hlab : D.collisionLabel = true := by
          cases h : D.collisionLabel
          · exact absurd ((Database.collisionLabel_eq_false D).mp h) hnotfree
          · rfl
        simp [Q, labelProjector, Matrix.sub_apply, Matrix.one_apply, diagonal_apply, hlab]
      · simp
    simp [hzero]
  have hQ_herm : Qᴴ = Q := (isStarProjection_labelProjector _ _).isSelfAdjoint
  have hQ_idem : Q * Q = Q := (isStarProjection_labelProjector _ _).isIdempotentElem
  have hgram : (Phat * (1 - Q))ᴴ * (Phat * (1 - Q)) =
      (1 - Q)ᴴ * ((pairCollProj x₁ x₂ * compressPair x₁ x₂ * (1 - pairCollProj x₁ x₂))ᴴ *
        (pairCollProj x₁ x₂ * compressPair x₁ x₂ * (1 - pairCollProj x₁ x₂))) * (1 - Q) := by
    have hPhat : Phat = compressPair x₁ x₂ * pairCollProj x₁ x₂ * compressPair x₁ x₂ :=
      compressAll_mul_pairCollProj_mul_compressAll x₁ x₂
    have hL : (Phat * (1 - Q))ᴴ * (Phat * (1 - Q)) =
        (1 - Q)ᴴ * (compressPair x₁ x₂ * pairCollProj x₁ x₂ * compressPair x₁ x₂) * (1 - Q) := by
      rw [hPhat, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
        conjTranspose_compressPair, conjTranspose_pairCollProj]
      calc (1 - Q)ᴴ * (compressPair x₁ x₂ * (pairCollProj x₁ x₂ * compressPair x₁ x₂)) *
            (compressPair x₁ x₂ * pairCollProj x₁ x₂ * compressPair x₁ x₂ * (1 - Q))
          = (1 - Q)ᴴ * compressPair x₁ x₂ * pairCollProj x₁ x₂ *
              (compressPair x₁ x₂ * compressPair x₁ x₂) * pairCollProj x₁ x₂ *
              compressPair x₁ x₂ * (1 - Q) := by simp only [Matrix.mul_assoc]
        _ = (1 - Q)ᴴ * compressPair x₁ x₂ * (pairCollProj x₁ x₂ * pairCollProj x₁ x₂) *
              compressPair x₁ x₂ * (1 - Q) := by
            rw [compressPair_mul_self, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [pairCollProj_mul_self]; simp only [Matrix.mul_assoc]
    have hR : (1 - Q)ᴴ * ((pairCollProj x₁ x₂ * compressPair x₁ x₂ * (1 - pairCollProj x₁ x₂))ᴴ *
        (pairCollProj x₁ x₂ * compressPair x₁ x₂ * (1 - pairCollProj x₁ x₂))) * (1 - Q) =
        (1 - Q)ᴴ * (compressPair x₁ x₂ * pairCollProj x₁ x₂ * compressPair x₁ x₂) * (1 - Q) := by
      have hmid : (pairCollProj x₁ x₂ * compressPair x₁ x₂ * (1 - pairCollProj x₁ x₂)) * (1 - Q) =
          pairCollProj x₁ x₂ * compressPair x₁ x₂ * (1 - Q) := by
        rw [Matrix.mul_assoc, hQ_sub]
      calc (1 - Q)ᴴ * ((pairCollProj x₁ x₂ * compressPair x₁ x₂ * (1 - pairCollProj x₁ x₂))ᴴ *
              (pairCollProj x₁ x₂ * compressPair x₁ x₂ * (1 - pairCollProj x₁ x₂))) * (1 - Q)
          = ((pairCollProj x₁ x₂ * compressPair x₁ x₂ * (1 - pairCollProj x₁ x₂)) * (1 - Q))ᴴ *
              ((pairCollProj x₁ x₂ * compressPair x₁ x₂ * (1 - pairCollProj x₁ x₂)) * (1 - Q)) := by
            rw [conjTranspose_mul
              (pairCollProj x₁ x₂ * compressPair x₁ x₂ * (1 - pairCollProj x₁ x₂))
              (1 - Q)]
            simp only [Matrix.mul_assoc]
        _ = (pairCollProj x₁ x₂ * compressPair x₁ x₂ * (1 - Q))ᴴ *
              (pairCollProj x₁ x₂ * compressPair x₁ x₂ * (1 - Q)) := by rw [hmid]
        _ = (1 - Q)ᴴ * compressPair x₁ x₂ * (pairCollProj x₁ x₂ * pairCollProj x₁ x₂) *
              compressPair x₁ x₂ * (1 - Q) := by
            rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_compressPair,
              conjTranspose_pairCollProj]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [pairCollProj_mul_self]; simp only [Matrix.mul_assoc]
    rw [hL, hR]
  change (((8 : ℝ) / Fintype.card Y) • 1 - (Phat * (1 - Q))ᴴ * (Phat * (1 - Q))).PosSemidef
  rw [hgram]
  exact posSemidef_sub_conj_proj_compl (by positivity) hQ_herm hQ_idem h1

private theorem trace_conj_pair_le_two_mul [Nonempty Y] {B : QReg} {x₁ x₂ : X} (hx : x₁ ≠ x₂)
    {τ : Matrix (B × Database X Y) (B × Database X Y) ℂ} (hτ : τ.PosSemidef) :
    ENNReal.ofReal (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ
        (compressAll X Y * pairCollProj x₁ x₂ * compressAll X Y)) τ).trace.re ≤
      2 * ENNReal.ofReal (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ
        labelProjector (α := ℂ) (Database.collisionLabel (X := X) (Y := Y)) true) τ).trace.re +
      ENNReal.ofReal (16 / (Fintype.card Y : ℝ)) * ENNReal.ofReal τ.trace.re := by
  let Phat := compressAll X Y * pairCollProj x₁ x₂ * compressAll X Y
  let Q := labelProjector (α := ℂ) (Database.collisionLabel (X := X) (Y := Y)) true
  have hPhat_herm : Phatᴴ = Phat := by
    simp only [Phat, conjTranspose_mul, conjTranspose_compressAll, conjTranspose_pairCollProj,
      Matrix.mul_assoc]
  have hPhat_idem : Phat * Phat = Phat := by
    calc Phat * Phat
        = compressAll X Y * pairCollProj x₁ x₂ * (compressAll X Y * compressAll X Y) *
            pairCollProj x₁ x₂ * compressAll X Y := by simp only [Phat, Matrix.mul_assoc]
      _ = compressAll X Y * (pairCollProj x₁ x₂ * pairCollProj x₁ x₂) * compressAll X Y := by
          rw [compressAll_mul_self, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = Phat := by rw [pairCollProj_mul_self]
  have hsum : (1 : Matrix B B ℂ) ⊗ₖ Phat =
      (1 : Matrix B B ℂ) ⊗ₖ (Phat * Q) + (1 : Matrix B B ℂ) ⊗ₖ (Phat * (1 - Q)) := by
    rw [← kronecker_add, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
  have hpar := trace_conj_add_le_two_mul
    ((1 : Matrix B B ℂ) ⊗ₖ (Phat * Q)) ((1 : Matrix B B ℂ) ⊗ₖ (Phat * (1 - Q))) hτ
  rw [← hsum] at hpar
  have hterm1 : (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ (Phat * Q)) τ).trace.re ≤
      (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ Q) τ).trace.re := by
    have h1P : ((1 : Matrix B B ℂ) ⊗ₖ (1 - Phat)).PosSemidef := by
      refine posSemidef_one_kronecker ?_
      have he : (1 : Matrix (Database X Y) (Database X Y) ℂ) - Phat =
          (1 - Phat)ᴴ * (1 - Phat) := one_sub_proj_eq_gram hPhat_herm hPhat_idem
      rw [he]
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
      ENNReal.ofReal ((8 : ℝ) / Fintype.card Y) * ENNReal.ofReal τ.trace.re := by
    have hpsd : (((8 : ℝ) / Fintype.card Y) • (1 : Matrix (B × Database X Y) (B × Database X Y) ℂ) -
        ((1 : Matrix B B ℂ) ⊗ₖ (Phat * (1 - Q)))ᴴ *
          ((1 : Matrix B B ℂ) ⊗ₖ (Phat * (1 - Q)))).PosSemidef := by
      have h := posSemidef_one_kronecker (M := B) (posSemidef_database_pair_leak (Y := Y) hx)
      convert h using 1
      rw [one_kronecker_sub, kronecker_smul, one_kronecker_one, conjTranspose_kronecker,
        conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    have hle := MatrixMap.ofReal_trace_conj_le
      ((1 : Matrix B B ℂ) ⊗ₖ (Phat * (1 - Q))) 1 (r := (8 : ℝ) / Fintype.card Y) (by positivity)
      hpsd hτ
    simpa only [Matrix.one_mul] using hle
  have hnn1 : 0 ≤ (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ Q) τ).trace.re :=
    (hτ.mul_mul_conjTranspose_same _).trace_re_nonneg
  have hnn2 : 0 ≤ (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ (Phat * (1 - Q))) τ).trace.re :=
    (hτ.mul_mul_conjTranspose_same _).trace_re_nonneg
  calc ENNReal.ofReal (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ Phat) τ).trace.re
      ≤ ENNReal.ofReal (2 * (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ Q) τ).trace.re +
          2 * (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ (Phat * (1 - Q))) τ).trace.re) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ = 2 * ENNReal.ofReal (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ Q) τ).trace.re +
          2 * ENNReal.ofReal
            (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ (Phat * (1 - Q))) τ).trace.re := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat]
    _ ≤ 2 * ENNReal.ofReal (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ Q) τ).trace.re +
          2 * (ENNReal.ofReal ((8 : ℝ) / Fintype.card Y) * ENNReal.ofReal τ.trace.re) := by
        gcongr
    _ = _ := by
        congr 1
        rw [← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
        congr 2
        ring

end DatabaseLift

/-! ## Bridging `qromEvalDistMap₂` to compressed joint post-states -/

section Bridge

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  {L : LocalSig} {W : QReg → Type*} {A B : QReg}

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

private theorem sum_collision_trace_eq_compressed (I : L.Interp)
    (x : QuantumComp L (qromSpec X Y) W A) (ρ : SubState A) (p : Σ u, W u) (x₁ x₂ : X) :
    ∑ H : X → Y, (if H x₁ = H x₂ then
        ((Fintype.card Y : ℝ≥0∞) ^ Fintype.card X)⁻¹ *
          ENNReal.ofReal ((additiveOracleRuntime H).jointPost I x ρ p).matrix.trace.re
      else 0) =
      ENNReal.ofReal (MatrixMap.conj ((1 : Matrix p.1 p.1 ℂ) ⊗ₖ
        (compressAll X Y * pairCollProj x₁ x₂ * compressAll X Y))
        ((compressedRuntime X Y).jointPost I x ρ p).matrix).trace.re := by
  let σ : Matrix (p.1 × (X → Y)) (p.1 × (X → Y)) ℂ :=
    ((purifiedRuntime X Y).jointPost I x ρ p).matrix
  let E : Matrix (X → Y) (X → Y) ℂ := diagonal fun H ↦ if H x₁ = H x₂ then 1 else 0
  let V : Matrix (Database X Y) (X → Y) ℂ :=
    compressAll X Y * basisMatrix (Database.ofFun : (X → Y) → Database X Y)
  have hV_intertwine : (compressAll X Y * pairCollProj x₁ x₂ * compressAll X Y) * V = V * E := by
    have hE : pairCollProj x₁ x₂ * basisMatrix (Database.ofFun : (X → Y) → Database X Y) =
        basisMatrix (Database.ofFun : (X → Y) → Database X Y) * E := by
      ext D H
      rw [pairCollProj, diagonal_mul, mul_diagonal]
      simp only [basisMatrix_apply]
      by_cases hD : D = Database.ofFun H
      · subst hD
        by_cases hH : H x₁ = H x₂
        · simp [hH]
        · simp [hH, Ne.symm hH]
      · simp [hD]
    dsimp only [V]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (compressAll X Y) (compressAll X Y), compressAll_mul_self,
      Matrix.one_mul, hE]
  have htr_comp : (MatrixMap.conj ((1 : Matrix p.1 p.1 ℂ) ⊗ₖ
      (compressAll X Y * pairCollProj x₁ x₂ * compressAll X Y))
      ((compressedRuntime X Y).jointPost I x ρ p).matrix).trace =
      (MatrixMap.conj ((1 : Matrix p.1 p.1 ℂ) ⊗ₖ E) σ).trace := by
    rw [jointPost_compressedRuntime_eq]
    change (MatrixMap.conj ((1 : Matrix p.1 p.1 ℂ) ⊗ₖ
      (compressAll X Y * pairCollProj x₁ x₂ * compressAll X Y))
      (MatrixMap.conj ((1 : Matrix p.1 p.1 ℂ) ⊗ₖ V) σ)).trace = _
    rw [← LinearMap.comp_apply, ← MatrixMap.conj_mul, ← mul_kronecker_mul, Matrix.one_mul,
      hV_intertwine, ← Matrix.one_mul (1 : Matrix p.1 p.1 ℂ), mul_kronecker_mul,
      MatrixMap.conj_mul, LinearMap.comp_apply, MatrixMap.trace_conj_apply,
      conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
      conjTranspose_compressAll_mul_basisMatrix_mul_self, one_kronecker_one, Matrix.one_mul]
  have htr_sum : (MatrixMap.conj ((1 : Matrix p.1 p.1 ℂ) ⊗ₖ E) σ).trace =
      ∑ H : X → Y, if H x₁ = H x₂ then
        ((Fintype.card Y : ℂ)⁻¹ ^ Fintype.card X) *
          ((additiveOracleRuntime H).jointPost I x ρ p).matrix.trace else 0 := by
    have hE_eq : (MatrixMap.conj ((1 : Matrix p.1 p.1 ℂ) ⊗ₖ E) σ).trace =
        ∑ H : X → Y, if H x₁ = H x₂ then
          ((MatrixMap.conj (evalRow H)).amplifyLeft p.1 σ).trace else 0 := by
      simp_rw [trace_amplifyLeft_conj_evalRow]
      rw [MatrixMap.trace_conj_apply, conjTranspose_kronecker, conjTranspose_one,
        ← mul_kronecker_mul, Matrix.one_mul]
      have hEE : Eᴴ * E = E := by
        rw [diagonal_conjTranspose, diagonal_mul_diagonal]
        congr 1; funext H; simp only [Pi.star_apply]; split_ifs <;> simp
      rw [hEE, Matrix.trace, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun H _ ↦ ?_
      by_cases hH : H x₁ = H x₂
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

/-! ## Collision event weight for `compressedRuntime` -/

section CollisionWeight

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  {L : LocalSig} {W : QReg → Type*} {A : QReg}

private noncomputable def popFactor (q n : ℕ) : Matrix (Database X Y) (Database X Y) ℂ :=
  diagonal fun D ↦ (Real.sqrt (collisionPotential q n D.size) : ℂ)

omit [AddCommGroup Y] in
private theorem popFactor_gram (q n : ℕ) :
    (popFactor (X := X) (Y := Y) q n)ᴴ * popFactor q n =
      populationMatrix (X := X) (Y := Y) q n 0 := by
  rw [popFactor, diagonal_conjTranspose, diagonal_mul_diagonal, populationMatrix]
  congr 1
  funext D
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (collisionPotential_nonneg q n D.size), zero_add]

private theorem eventWeight_collision_compressedRuntime_le (I : L.Interp)
    (x : QuantumComp L (qromSpec X Y) W A) {q : ℕ} (hx : x.IsQueryBound (fun _ ↦ q))
    (ρ : SubState A) :
    (compressedRuntime X Y).eventWeight I
        (labelProjector (α := ℂ) (Database.collisionLabel (X := X) (Y := Y)) true) x
        (ρ.matrix ⊗ₖ (SubState.basis Database.empty).matrix) ≤
      ENNReal.ofReal ((7 * (q : ℝ) + 5) * q / (4 * (Fintype.card Y : ℝ))) * q := by
  classical
  let Q := labelProjector (α := ℂ) (Database.collisionLabel (X := X) (Y := Y)) true
  let K := popFactor (X := X) (Y := Y) q
  let σ₀ := ρ.matrix ⊗ₖ (SubState.basis (Database.empty : Database X Y)).matrix
  have hσ₀ : σ₀.PosSemidef := (ρ.prod (SubState.basis Database.empty)).posSemidef
  have htr₀ : σ₀.trace.re ≤ 1 := (ρ.prod (SubState.basis Database.empty)).trace_re_le_one
  have hQ := isStarProjection_labelProjector (α := ℂ)
    (Database.collisionLabel (X := X) (Y := Y)) true
  have hQ_herm : Qᴴ = Q := by
    rw [← Matrix.star_eq_conjTranspose]
    exact hQ.isSelfAdjoint
  have hQ_idem : Q * Q = Q := hQ.isIdempotentElem
  have hU : ∀ (i : Unit) (r : Unit),
      ((compressedRuntime X Y).step i).branch r = MatrixMap.conj (compressedOracle X Y) :=
    fun _ _ ↦ branch_compressedQuery_apply _
  have hρQ : MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ Q) σ₀ = 0 := by
    have hq0 : Q * (SubState.basis (Database.empty : Database X Y)).matrix = 0 := by
      ext D D'
      simp only [Q, labelProjector, SubState.matrix_basis, diagonal_mul, Matrix.single_apply,
        Matrix.zero_apply]
      by_cases hD : D = Database.empty
      · subst hD
        simp [Database.collisionLabel_empty]
      · simp [Ne.symm hD]
    rw [MatrixMap.conj_apply]
    simp only [σ₀, ← mul_kronecker_mul, Matrix.one_mul, hq0, kronecker_zero, Matrix.zero_mul]
  have hinit : QuantumRuntime.potential (K 0) σ₀ = 0 := by
    rw [QuantumRuntime.potential_eq, popFactor_gram]
    have hp0 : populationMatrix (X := X) (Y := Y) q 0 0 *
        (SubState.basis (Database.empty : Database X Y)).matrix = 0 := by
      ext D D'
      simp only [populationMatrix, SubState.matrix_basis, diagonal_mul, Matrix.single_apply,
        Matrix.zero_apply]
      by_cases hD : D = Database.empty
      · subst hD
        simp
      · simp [Ne.symm hD]
    rw [← mul_kronecker_mul, Matrix.one_mul, hp0, kronecker_zero, Matrix.trace_zero,
      Complex.zero_re, ENNReal.ofReal_zero]
  let Δ n := (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ populationMatrix (X := X) (Y := Y) q n 0 +
      ((q : ℝ) / 2) • 1 -
      (compressedOracle X Y)ᴴ * (1 ⊗ₖ populationMatrix q (n + 1) 0) * compressedOracle X Y
  let δ : ℕ → ∀ _ : Unit, Matrix ((X × Y) × Database X Y) ((X × Y) × Database X Y) ℂ → ℝ≥0∞ :=
    fun n _ σ ↦ ENNReal.ofReal (Δ n * σ).trace.re
  let mass : ∀ _ : Unit, Matrix ((X × Y) × Database X Y) ((X × Y) × Database X Y) ℂ → ℝ≥0∞ :=
    fun _ σ ↦ ENNReal.ofReal σ.trace.re
  have hdrop : ∀ n < q, ∀ (i : Unit) σ, σ.PosSemidef →
      δ n i σ +
          ∑' r, QuantumRuntime.potential (K (n + 1))
            (((compressedRuntime X Y).step i).branch r σ) ≤
        QuantumRuntime.potential (K n) σ + ENNReal.ofReal ((q : ℝ) / 2) * mass i σ := by
    intro n hn _ σ hσ
    have hΔn : ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ ((K n)ᴴ * K n) + ((q : ℝ) / 2) • 1 -
        ∑ _ : Unit, (compressedOracle X Y)ᴴ *
          ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ ((K (n + 1))ᴴ * K (n + 1))) *
            compressedOracle X Y).PosSemidef := by
      simp only [Fintype.sum_unique]
      dsimp only [K]
      rw [popFactor_gram, popFactor_gram]
      exact posSemidef_compressedPopulationDrop hn 0
    have hd := QuantumRuntime.drop_of_posSemidef (fun _ : Unit ↦ compressedOracle X Y)
      (K n) (K (n + 1)) (((q : ℝ) / 2) • 1) hσ hΔn
    simp only [Fintype.sum_unique] at hd
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, Complex.real_smul,
      Complex.re_ofReal_mul, ENNReal.ofReal_mul (by positivity)] at hd
    have hΔeq : (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ ((K n)ᴴ * K n) + ((q : ℝ) / 2) • 1 -
        (compressedOracle X Y)ᴴ *
          ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ ((K (n + 1))ᴴ * K (n + 1))) *
            compressedOracle X Y = Δ n := by
      dsimp only [K, Δ]
      rw [popFactor_gram, popFactor_gram]
    rw [hΔeq] at hd
    simpa only [δ, mass, tsum_fintype, Fintype.sum_unique, compressedRuntime_step,
      branch_compressedQuery_apply] using hd
  have hleak : ∀ n < q, ∀ (i : Unit) σ, σ.PosSemidef →
      ∑' r : Unit, ENNReal.ofReal (MatrixMap.conj
        ((1 ⊗ₖ Q) * compressedOracle X Y - compressedOracle X Y * (1 ⊗ₖ Q)) σ).trace.re ≤
        ENNReal.ofReal (collisionRate q n (Fintype.card Y)) * δ n i σ := by
    intro n hn _ σ hσ
    have hflip : ∀ (a : X) (r : Database X Y), r a = none →
        (binaryFlipSet (fun u ↦ Database.collisionLabel (Function.update r a u))).card ≤
          0 + r.size := fun a r hr ↦ by
      simpa using Database.card_collisionFlipSet_le hr false
    have hl := posSemidef_compressedPopulationLeak hn 0 Database.collisionLabel hflip
    simpa only [tsum_fintype, Fintype.sum_unique, δ, Δ, Q] using
      MatrixMap.ofReal_trace_conj_le _ _ (collisionRate_nonneg q n (by positivity)) hl hσ
  by_cases hq : 0 < q
  · have hmass : ∑ n ∈ Finset.range q,
        (compressedRuntime X Y).queryWeight I mass x σ₀ n ≤ min (q : ℝ≥0∞) q := by
      rw [min_self]
      have hqm : (compressedRuntime X Y).queryMass I x σ₀ () =
          ∑' n, (compressedRuntime X Y).queryWeight I mass x σ₀ n := by
        simp only [QuantumRuntime.queryMass, QuantumRuntime.queryMassAt]
        refine tsum_congr fun n ↦ ?_
        refine congrFun (congrFun (congrFun
          (congrArg (QuantumRuntime.queryWeight (compressedRuntime X Y) I) ?_) x) σ₀) n
        funext i σ
        cases i
        simp [mass]
      calc ∑ n ∈ Finset.range q, (compressedRuntime X Y).queryWeight I mass x σ₀ n
          ≤ ∑' n, (compressedRuntime X Y).queryWeight I mass x σ₀ n := sum_le_tsum _
        _ = (compressedRuntime X Y).queryMass I x σ₀ () := hqm.symm
        _ ≤ q * ENNReal.ofReal σ₀.trace.re :=
            (compressedRuntime X Y).queryMass_le_of_isQueryBoundAt I (hx ()) hσ₀
        _ ≤ q * 1 := by gcongr; exact ENNReal.ofReal_le_one.mpr htr₀
        _ = q := mul_one _
    have hcert := QuantumRuntime.eventWeight_le_of_collisionCertificate
      (s := (compressedRuntime X Y).step) (U := fun _ _ ↦ compressedOracle X Y) (Q := Q)
      I hU hQ_herm hQ_idem (SubState.basis Database.empty) x hx
      Finset.univ (by simp) hq (by simp) (Fintype.card Y)
      (Nat.cast_pos.mpr Fintype.card_pos) K δ mass hdrop hleak hσ₀ hρQ hinit (q : ℝ≥0∞) hmass
    simpa only [min_self] using hcert
  · have hq0 : q = 0 := by omega
    subst hq0
    have hcert := QuantumRuntime.eventWeight_le_of_potential
      (s := (compressedRuntime X Y).step) (U := fun _ _ ↦ compressedOracle X Y) (Q := Q)
      I hU hQ_herm hQ_idem (SubState.basis Database.empty) x hx Finset.univ (by simp)
      (N := 0) (by simp) K δ
      (fun _ i σ ↦ ENNReal.ofReal (((0 : ℕ) : ℝ) / 2) * mass i σ)
      (fun n ↦ ENNReal.ofReal (collisionRate 0 n (Fintype.card Y)))
      hdrop hleak hσ₀ hρQ
    simpa only [Finset.range_zero, Finset.sum_empty, zero_mul, Nat.cast_zero, mul_zero] using hcert

end CollisionWeight

end QromCollisionBound

namespace Quantum

/-- Concrete QROM collision bound for a `q`-query quantum adversary. Under a uniform random function
`H : X → Y`, the probability of outputting distinct inputs `a.1 ≠ a.2` with `H a.1 = H a.2` is at
most `4 * (q + 2) ^ 3 / |Y|`. -/
theorem qromEvalDistMap₂_collision_le
    {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    {L : LocalSig} (I : L.Interp) {A B : QReg}
    (x : QuantumComp₂ L (qromSpec X Y) A B (X × X)) {q : ℕ}
    (hx : x.IsQueryBound (fun _ ↦ q)) (ρ : SubState A) :
    qromEvalDistMap₂ I x ρ (fun H a ↦ a.1 ≠ a.2 ∧ H a.1 = H a.2) {True} ≤
      4 * ((q : ℝ≥0∞) + 2) ^ 3 / (Fintype.card Y : ℝ≥0∞) := by
  classical
  let Q := labelProjector (α := ℂ) (Database.collisionLabel (X := X) (Y := Y)) true
  let σ₀ := ρ.matrix ⊗ₖ (SubState.basis (Database.empty : Database X Y)).matrix
  have hN : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hstep1 : qromEvalDistMap₂ I x ρ (fun H a ↦ a.1 ≠ a.2 ∧ H a.1 = H a.2) {True} =
      ∑ a : X × X, if a.1 ≠ a.2 then
        ENNReal.ofReal (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ
          (compressAll X Y * QromCollisionBound.pairCollProj a.1 a.2 * compressAll X Y))
          ((compressedRuntime X Y).jointPost I x ρ
            (QuantumComp₂.leafEquiv B (X × X) a)).matrix).trace.re
      else 0 := by
    rw [qromEvalDistMap₂, sampledEvalDistMap₂_apply _ _ _ _ _ (MeasurableSet.singleton True),
      Fintype.card_fun, Nat.cast_pow]
    have hH (H : X → Y) :
        (additiveOracleRuntime H).evalDist₂ I
            (x.map (fun a : X × X ↦ a.1 ≠ a.2 ∧ H a.1 = H a.2)) ρ {True} =
          ∑ a : X × X, if a.1 ≠ a.2 ∧ H a.1 = H a.2 then
            ENNReal.ofReal ((additiveOracleRuntime H).jointPost I x ρ
              (QuantumComp₂.leafEquiv B (X × X) a)).matrix.trace.re
          else 0 := by
      rw [QuantumRuntime.evalDist₂_map_eq_evalDistMap]
      let x' : QuantumComp L (qromSpec X Y) (QuantumComp₂.Leaf B (X × X)) A := x
      change (additiveOracleRuntime H).evalDistMap I x' ρ _ {True} = _
      rw [QuantumRuntime.evalDistMap_apply _ _ _ _ _ (MeasurableSet.singleton True),
        ← (QuantumComp₂.leafEquiv B (X × X)).tsum_eq, tsum_fintype]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [x', Equiv.symm_apply_apply, Set.indicator_apply, Set.mem_singleton_iff,
        eq_iff_iff, iff_true, Pi.one_apply, mul_ite, mul_one, mul_zero]
    simp_rw [hH, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hne : a.1 ≠ a.2
    · rw [ite_eq_left hne]
      refine (Finset.sum_congr rfl fun H _ ↦ by simp [hne]).trans
        (QromCollisionBound.sum_collision_trace_eq_compressed I x ρ
          (QuantumComp₂.leafEquiv B (X × X) a) a.1 a.2)
    · simp [hne]
  have hstep2 : qromEvalDistMap₂ I x ρ (fun H a ↦ a.1 ≠ a.2 ∧ H a.1 = H a.2) {True} ≤
      2 * (compressedRuntime X Y).eventWeight I Q x σ₀ +
        ENNReal.ofReal (16 / (Fintype.card Y : ℝ)) := by
    rw [hstep1]
    have hle_sum :
        (∑ a : X × X, if a.1 ≠ a.2 then
          ENNReal.ofReal (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ
            (compressAll X Y * QromCollisionBound.pairCollProj a.1 a.2 * compressAll X Y))
            ((compressedRuntime X Y).jointPost I x ρ
              (QuantumComp₂.leafEquiv B (X × X) a)).matrix).trace.re
        else 0) ≤
        ∑ a : X × X, (2 * ENNReal.ofReal (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ Q)
            ((compressedRuntime X Y).jointPost I x ρ
              (QuantumComp₂.leafEquiv B (X × X) a)).matrix).trace.re +
          ENNReal.ofReal (16 / (Fintype.card Y : ℝ)) *
            ENNReal.ofReal ((compressedRuntime X Y).jointPost I x ρ
              (QuantumComp₂.leafEquiv B (X × X) a)).matrix.trace.re) := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      split_ifs with hne
      · exact QromCollisionBound.trace_conj_pair_le_two_mul hne
          ((compressedRuntime X Y).jointPost I x ρ _).posSemidef
      · exact bot_le
    refine hle_sum.trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hev : (∑ a : X × X, ENNReal.ofReal (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ Q)
          ((compressedRuntime X Y).jointPost I x ρ
            (QuantumComp₂.leafEquiv B (X × X) a)).matrix).trace.re) =
        (compressedRuntime X Y).eventWeight I Q x σ₀ := by
      change _ = ∑' p, ENNReal.ofReal (MatrixMap.conj ((1 : Matrix p.1 p.1 ℂ) ⊗ₖ Q)
        (((compressedRuntime X Y).run I x).branch p σ₀)).trace.re
      rw [← (QuantumComp₂.leafEquiv B (X × X)).tsum_eq, tsum_fintype]
      rfl
    have htr : (∑ a : X × X, ENNReal.ofReal ((compressedRuntime X Y).jointPost I x ρ
          (QuantumComp₂.leafEquiv B (X × X) a)).matrix.trace.re) ≤ 1 := by
      calc (∑ a : X × X, ENNReal.ofReal ((compressedRuntime X Y).jointPost I x ρ
              (QuantumComp₂.leafEquiv B (X × X) a)).matrix.trace.re)
          = ∑' p, ENNReal.ofReal (((compressedRuntime X Y).run I x).branch p σ₀).trace.re := by
            rw [← (QuantumComp₂.leafEquiv B (X × X)).tsum_eq, tsum_fintype]
            rfl
        _ ≤ ENNReal.ofReal σ₀.trace.re :=
            ((compressedRuntime X Y).run I x).isCPTNIFamily.tsum_ofReal_trace_re_le
              (ρ.prod (SubState.basis Database.empty)).posSemidef
        _ ≤ 1 := ENNReal.ofReal_le_one.mpr
            (ρ.prod (SubState.basis Database.empty)).trace_re_le_one
    rw [hev]
    calc 2 * (compressedRuntime X Y).eventWeight I Q x σ₀ +
          ENNReal.ofReal (16 / (Fintype.card Y : ℝ)) *
            ∑ a : X × X, ENNReal.ofReal ((compressedRuntime X Y).jointPost I x ρ
              (QuantumComp₂.leafEquiv B (X × X) a)).matrix.trace.re
        ≤ 2 * (compressedRuntime X Y).eventWeight I Q x σ₀ +
          ENNReal.ofReal (16 / (Fintype.card Y : ℝ)) * 1 := by gcongr
      _ = _ := by rw [mul_one]
  have hstep3 := QromCollisionBound.eventWeight_collision_compressedRuntime_le I x hx ρ
  have hreal : 2 * ((7 * (q : ℝ) + 5) * q / (4 * Fintype.card Y) * q) +
      16 / (Fintype.card Y : ℝ) ≤ 4 * ((q : ℝ) + 2) ^ 3 / Fintype.card Y := by
    have hpoly : 2 * ((7 * (q : ℝ) + 5) * q * q) + 64 ≤ 16 * ((q : ℝ) + 2) ^ 3 := by
      have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      nlinarith [sq_nonneg (q : ℝ)]
    have h4N : (0 : ℝ) < 4 * Fintype.card Y := by positivity
    rw [show 2 * ((7 * (q : ℝ) + 5) * q / (4 * Fintype.card Y) * q) + 16 / (Fintype.card Y : ℝ) =
        (2 * ((7 * (q : ℝ) + 5) * q * q) + 64) / (4 * Fintype.card Y) by field_simp; ring]
    rw [show 4 * ((q : ℝ) + 2) ^ 3 / (Fintype.card Y : ℝ) =
        (16 * ((q : ℝ) + 2) ^ 3) / (4 * Fintype.card Y) by field_simp; ring]
    exact div_le_div_of_nonneg_right hpoly h4N.le
  calc qromEvalDistMap₂ I x ρ (fun H a ↦ a.1 ≠ a.2 ∧ H a.1 = H a.2) {True}
      ≤ 2 * (ENNReal.ofReal ((7 * (q : ℝ) + 5) * q / (4 * Fintype.card Y)) * q) +
          ENNReal.ofReal (16 / (Fintype.card Y : ℝ)) :=
        hstep2.trans (by gcongr)
    _ = ENNReal.ofReal (2 * ((7 * (q : ℝ) + 5) * q / (4 * Fintype.card Y) * q) +
          16 / (Fintype.card Y : ℝ)) := by
        rw [← ENNReal.ofReal_natCast q, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (4 * ((q : ℝ) + 2) ^ 3 / Fintype.card Y) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = 4 * ((q : ℝ≥0∞) + 2) ^ 3 / (Fintype.card Y : ℝ≥0∞) := by
        rw [ENNReal.ofReal_div_of_pos hN, ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by positivity) (by norm_num),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat,
          ENNReal.ofReal_ofNat]

end Quantum
