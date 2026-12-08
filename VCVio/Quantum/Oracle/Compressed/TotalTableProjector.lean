/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.RecordedAnswer
public import VCVio.Quantum.Oracle.Compressed.TargetDatabase
import all VCVio.Quantum.Oracle.Compressed.TotalTable
import all VCVio.Quantum.Oracle.Compressed.RecordedAnswer

/-!
# The range projector of the compressed total table

The compressed total-table register is the image of the isometry
`V = compressAll X Y * basisMatrix Database.ofFun`. Tabulating total functions projects onto the
databases with no empty cell, and the compression of a cell swaps `|⊥⟩` with the uniform
superposition `|φ₀⟩`, so the range projector `V Vᴴ` is the pi-tensor product of the projectors
`1 - |φ₀⟩⟨φ₀|` (`Quantum.compressAll_mul_basisMatrix_ofFun_mul_conjTranspose`): a compressed
total table has no component along `|φ₀⟩` at any cell.

Conjugating by an operator that commutes with a range projector keeps an operator in that range.
This gives two invariants:

* an operator commuting with every `Quantum.uniformAt Y x` preserves `CompressedTotalTable`
  (`Quantum.CompressedTotalTable.conj_of_commute_uniformAt`);
* the good projector of a target assignment without a target at `x` preserves a recorded answer
  at `x` (`Quantum.CompressedRecordedAnswer.conj_goodProjector`).
-/

public section

open Matrix
open scoped Kronecker

namespace Quantum

/-! ## Operators commuting with the range projector of a partial isometry -/

section partialIsometry

variable {A m n : Type*} [Fintype A] [DecidableEq A] [Fintype m] [Fintype n]

/-- Beside an identity, conjugating the image of a partial isometry `W` by an operator `K` that
commutes with its range projector `W Wᴴ` is the image of conjugation by `Wᴴ K W`. -/
private theorem conj_one_kronecker_amplifyLeft_conj {W : Matrix m n ℂ} (hW : W * Wᴴ * W = W)
    {K : Matrix m m ℂ} (hK : Commute K (W * Wᴴ)) (σ : Matrix (A × n) (A × n) ℂ) :
    MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ K) ((MatrixMap.conj W).amplifyLeft A σ) =
      (MatrixMap.conj W).amplifyLeft A
        (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ (Wᴴ * K * W)) σ) := by
  have hKW : K * W = W * (Wᴴ * K * W) := by
    calc K * W = K * (W * Wᴴ) * W := by rw [Matrix.mul_assoc, hW]
      _ = W * Wᴴ * K * W := by rw [hK.eq]
      _ = W * (Wᴴ * K * W) := by simp only [Matrix.mul_assoc]
  rw [MatrixMap.amplifyLeft_conj, ← LinearMap.comp_apply, ← MatrixMap.conj_mul,
    ← LinearMap.comp_apply, ← MatrixMap.conj_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, hKW]

end partialIsometry

private theorem diagonal_elim_one {Y : Type} [DecidableEq Y] :
    diagonal (fun u : Option Y ↦ u.elim 0 fun _ ↦ (1 : ℂ)) = 1 - Matrix.single none none 1 := by
  ext u v
  rcases u with _ | y <;> rcases v with _ | y' <;>
    simp [diagonal_apply, Matrix.one_apply]

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-! ## The range projector -/

/-- Compression of one cell conjugates the projector off `|⊥⟩` to the projector off
`|φ₀⟩`. -/
theorem cellCompress_mul_one_sub_single_none_mul_cellCompress [Nonempty Y] :
    cellCompress Y * (1 - Matrix.single none none 1) * cellCompress Y =
      1 - cellUniformProjector Y := by
  have hbot : cellCompress Y * Matrix.single none none 1 * cellCompress Y =
      cellUniformProjector Y := by
    ext u v
    rcases u with _ | y <;> rcases v with _ | y' <;>
      simp [cellUniformProjector, Matrix.mul_apply, Matrix.single_apply, vecMulVec_apply,
        Fintype.sum_option]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, cellCompress_mul_self, hbot]

/-- Tabulating total functions with a product weight on their values is the pi-tensor product of
the one-cell weights, which vanish on the empty cell. -/
private theorem basisMatrix_ofFun_mul_diagonal_mul_conjTranspose (w : X → Y → ℂ) :
    basisMatrix (Database.ofFun : (X → Y) → Database X Y) * diagonal (fun t ↦ ∏ j, w j (t j)) *
        (basisMatrix (Database.ofFun : (X → Y) → Database X Y))ᴴ =
      piKron fun j ↦ diagonal fun u : Option Y ↦ u.elim 0 (w j) := by
  ext D D'
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, conjTranspose_apply, basisMatrix_apply, diagonal_apply, piKron_apply,
    apply_ite (star : ℂ → ℂ), star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero]
  by_cases hD : ∀ j, D j ≠ none
  · obtain ⟨t, rfl⟩ := Database.exists_ofFun_eq hD
    rw [Finset.sum_eq_single t]
    · by_cases hD' : D' = Database.ofFun t
      · subst hD'
        simp [Database.ofFun]
      · rw [ite_eq_right hD']
        obtain ⟨j, hj⟩ : ∃ j, D' j ≠ some (t j) := by
          by_contra! h
          exact hD' (funext h)
        refine (Finset.prod_eq_zero (Finset.mem_univ j) ?_).symm
        simp [Ne.symm hj]
    · intro s _ hs
      simp [Database.ofFun_injective.eq_iff, Ne.symm hs]
    · simp
  · push Not at hD
    obtain ⟨j, hj⟩ := hD
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have : D ≠ Database.ofFun t := fun h ↦ by simp [h] at hj
    simp [this]

/-- The compressed tabulation of total functions with a product weight is the pi-tensor product
of the compressed one-cell weights. -/
private theorem compress_mul_diagonal_mul_conjTranspose (w : X → Y → ℂ) :
    compressAll X Y * basisMatrix (Database.ofFun : (X → Y) → Database X Y) *
        diagonal (fun t ↦ ∏ j, w j (t j)) *
        (compressAll X Y * basisMatrix (Database.ofFun : (X → Y) → Database X Y))ᴴ =
      piKron fun j ↦ cellCompress Y * diagonal (fun u : Option Y ↦ u.elim 0 (w j)) *
        cellCompress Y := by
  rw [conjTranspose_mul, conjTranspose_compressAll]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (compressAll X Y * _), Matrix.mul_assoc (compressAll X Y),
    ← Matrix.mul_assoc (basisMatrix _), basisMatrix_ofFun_mul_diagonal_mul_conjTranspose,
    compressAll, piKron_mul, piKron_mul]

variable (X Y) in
/-- **The range projector of the compressed total table.** Compressing the tabulation of total
functions has range projector `⨂ₓ (1 - |φ₀⟩⟨φ₀|)`. -/
theorem compressAll_mul_basisMatrix_ofFun_mul_conjTranspose [Nonempty Y] :
    compressAll X Y * basisMatrix (Database.ofFun : (X → Y) → Database X Y) *
        (compressAll X Y * basisMatrix (Database.ofFun : (X → Y) → Database X Y))ᴴ =
      piKron fun _ : X ↦ 1 - cellUniformProjector Y := by
  have h := compress_mul_diagonal_mul_conjTranspose (X := X) (Y := Y) fun _ _ ↦ 1
  simp only [Finset.prod_const_one, diagonal_one, Matrix.mul_one, diagonal_elim_one,
    cellCompress_mul_one_sub_single_none_mul_cellCompress] at h
  exact h

/-- An operator commuting with every `|φ₀⟩` projector commutes with the range projector of the
compressed total table. -/
theorem commute_piKron_one_sub_cellUniformProjector
    {K : Matrix (Database X Y) (Database X Y) ℂ} (hK : ∀ x, Commute K (uniformAt Y x)) :
    Commute K (piKron fun _ : X ↦ 1 - cellUniformProjector Y) := by
  suffices h : ∀ s : Finset X,
      Commute K (piKron fun j ↦ if j ∈ s then 1 - cellUniformProjector Y else 1) by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have he : (piKron fun j ↦ if j ∈ insert a s then 1 - cellUniformProjector Y else 1) =
        (piKron fun j ↦ if j ∈ s then 1 - cellUniformProjector Y else 1) *
          (1 - uniformAt Y a) := by
      have hsub : (1 : Matrix (Database X Y) (Database X Y) ℂ) - uniformAt Y a =
          piKron (Pi.mulSingle a (1 - cellUniformProjector Y)) := by
        rw [uniformAt, ← piKron_mulSingle_sub, Pi.mulSingle_one]
        exact congrArg (· - _) piKron_one.symm
      rw [hsub, piKron_mul]
      congr 1
      funext j
      by_cases hj : j = a
      · subst hj
        simp [ha]
      · simp [hj]
    rw [he]
    exact ih.mul_right ((Commute.one_right K).sub_right (hK a))

/-! ## Invariance of the total table and of recorded answers -/

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- An operator on the database commuting with every `|φ₀⟩` projector preserves the total-table
form beside any workspace. -/
theorem CompressedTotalTable.conj_of_commute_uniformAt [Nonempty Y]
    (K : Matrix (Database X Y) (Database X Y) ℂ) (hK : ∀ x, Commute K (uniformAt Y x))
    {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ} (hρ : CompressedTotalTable ρ) :
    CompressedTotalTable (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ K) ρ) := by
  obtain ⟨σ, rfl⟩ := hρ
  have hV : compressAll X Y * basisMatrix (Database.ofFun : (X → Y) → Database X Y) *
      (compressAll X Y * basisMatrix (Database.ofFun : (X → Y) → Database X Y))ᴴ *
        (compressAll X Y * basisMatrix (Database.ofFun : (X → Y) → Database X Y)) =
      compressAll X Y * basisMatrix (Database.ofFun : (X → Y) → Database X Y) := by
    rw [Matrix.mul_assoc, conjTranspose_compressAll_mul_basisMatrix_mul_self,
      Matrix.mul_one]
  have hc := commute_piKron_one_sub_cellUniformProjector hK
  rw [← compressAll_mul_basisMatrix_ofFun_mul_conjTranspose] at hc
  exact ⟨_, conj_one_kronecker_amplifyLeft_conj hV hc σ⟩

/-- The good projector of a target assignment without a target at `x` preserves a recorded
answer at `x`, with the workspace and all coherences kept. -/
theorem CompressedRecordedAnswer.conj_goodProjector [Nonempty Y] (T : X → Option (Finset Y))
    {x : X} {y : Y} (hx : T x = none) {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ}
    (h : CompressedRecordedAnswer x y ρ) :
    CompressedRecordedAnswer x y
      (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ goodProjector T) ρ) := by
  obtain ⟨σ, rfl⟩ := h
  set W := compressAll X Y * basisMatrix (Database.ofFun : (X → Y) → Database X Y) *
    answerMask x y with hWdef
  let w : X → Y → ℂ := fun j z ↦ if j = x then (if z = y then 1 else 0) else 1
  have hM : answerMask x y = diagonal fun t ↦ ∏ j, w j (t j) := by
    rw [answerMask]
    congr 1
    funext t
    rw [Fintype.prod_ite_eq']
  have hMh : (answerMask x y)ᴴ = answerMask x y := by
    rw [answerMask, diagonal_conjTranspose]
    congr 1
    funext t
    by_cases h : t x = y <;> simp [h]
  have hMM : answerMask x y * answerMask x y = answerMask x y := by
    simpa using mask_mul x y y
  have hWW : W * Wᴴ = piKron fun j ↦ cellCompress Y *
      diagonal (fun u : Option Y ↦ u.elim 0 (w j)) * cellCompress Y := by
    rw [hWdef, conjTranspose_mul, hMh, ← Matrix.mul_assoc (compressAll X Y * _ * answerMask x y),
      Matrix.mul_assoc (compressAll X Y * _), hMM, hM, compress_mul_diagonal_mul_conjTranspose]
  have hW : W * Wᴴ * W = W := by
    rw [hWdef, conjTranspose_mul, hMh, Matrix.mul_assoc, Matrix.mul_assoc (answerMask x y),
      ← Matrix.mul_assoc _ (compressAll X Y * _),
      conjTranspose_compressAll_mul_basisMatrix_mul_self, Matrix.one_mul, hMM,
      Matrix.mul_assoc (compressAll X Y * _), hMM]
  have hcomm : Commute (goodProjector T) (W * Wᴴ) := by
    rw [hWW, goodProjector, Commute, SemiconjBy, piKron_mul, piKron_mul]
    congr 1
    funext j
    by_cases hj : j = x
    · subst hj
      simp [hx]
    · have hwj : w j = fun _ ↦ 1 := funext fun _ ↦ ite_eq_right hj
      rw [hwj, diagonal_elim_one, cellCompress_mul_one_sub_single_none_mul_cellCompress]
      rcases T j with _ | t
      · simp
      · simp [Matrix.mul_sub, Matrix.sub_mul, cellGoodProjector_mul_cellUniformProjector,
          cellUniformProjector_mul_cellGoodProjector]
  have hflat : ∀ τ : Matrix (A × (X → Y)) (A × (X → Y)) ℂ,
      (compressTotalTable X Y).amplifyLeft A ((projectAnswer x y).amplifyLeft A τ) =
        (MatrixMap.conj W).amplifyLeft A τ := fun τ ↦ by
    rw [← LinearMap.comp_apply, ← MatrixMap.amplifyLeft_comp, compressTotalTable, projectAnswer,
      ← MatrixMap.conj_mul]
  refine ⟨MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ (Wᴴ * goodProjector T * W)) σ, ?_⟩
  rw [hflat, hflat]
  exact conj_one_kronecker_amplifyLeft_conj hW hcomm σ

end Quantum
