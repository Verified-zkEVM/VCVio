/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.AllowedTable
public import Mathlib.Analysis.Matrix.Order

/-!
# Restricting the allowed-answer embedding to the cells of a batch

On cells touched by a fixed tuple of input addresses we substitute the allowed
projection for the embedding. The resulting operator commutes with reading the
tuple. Its overlap with the full embedding loses at most the sum of the individual
deficits, with repeated cells counted once. All inequalities are in matrix order.
-/

public section

namespace Quantum
open Matrix
open scoped MatrixOrder ComplexOrder
namespace AllowedTable.Parallel
noncomputable section
variable {Y C : Type}

/-- Coordinatewise order on positive semidefinite matrices implies the same order on their tensor
products. -/
theorem tensor_mono [Fintype C] (M N : C → Matrix Y Y ℂ)
    (hm : ∀ c, 0 ≤ M c) (hn : ∀ c, M c ≤ N c) : piKron M ≤ piKron N := by
  classical
  let prod (T : C → Matrix Y Y ℂ) (s : Finset C) : Matrix (C → Y) (C → Y) ℂ :=
    of fun f g => ∏ c ∈ s, T c (f c) (g c)
  have step (T : C → Matrix Y Y ℂ) (c : C) (s : Finset C) (hc : c ∉ s) :
      prod T (insert c s) = (T c).submatrix (· c) (· c) ⊙ prod T s := by
    ext f g
    simp [prod, hc]
  suffices h : ∀ s, (prod M s).PosSemidef ∧ prod M s ≤ prod N s from (h Finset.univ).2
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have h : prod M ∅ = vecMulVec (fun _ => (1 : ℂ)) (star fun _ => (1 : ℂ)) := by
      ext; simp [prod, vecMulVec_apply]
    exact ⟨h.symm ▸ posSemidef_vecMulVec_self_star _, by simp [prod]⟩
  | @insert c s hc ih =>
    rw [step M c s hc, step N c s hc]
    have a := (nonneg_iff_posSemidef.mp (hm c)).submatrix (fun f : C → Y => f c)
    have b := (nonneg_iff_posSemidef.mp ((hm c).trans (hn c))).submatrix (fun f : C → Y => f c)
    have d := (Matrix.le_iff.mp (hn c)).submatrix (fun f : C → Y => f c)
    refine ⟨a.hadamard ih.1, Matrix.le_iff.mpr ?_⟩
    convert (d.hadamard ih.1).add (b.hadamard (Matrix.le_iff.mp ih.2)) using 1
    ext f g
    simp only [Matrix.add_apply, Matrix.sub_apply, hadamard_apply, submatrix_apply]
    ring

variable [Fintype Y]

/-- Square root of the fraction of answers allowed at one cell. -/
@[expose] def overlap (A : Finset Y) : ℝ := Real.sqrt ((A.card : ℝ) / Fintype.card Y)

theorem overlap_mem (A : Finset Y) : 0 ≤ overlap A ∧ overlap A ≤ 1 := by
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ?_⟩
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast Finset.card_le_univ A

section
variable [DecidableEq Y]

theorem cell_lower {A : Finset Y} (h : A.Nonempty) :
    overlap A • cellProj A ≤ (cellProj A)ᴴ * cellEmbed A := by
  let P := cellProj A
  let V := vecMulVec (cellUniform A) (cellUniform A)
  have hV : Vᴴ = V := by simp [V, conjTranspose_vecMulVec]
  have hVP : V * P = V := by
    unfold V P
    rw [vecMulVec_mul, vecMul_cellProj, cellProj_mulVec_cellUniform]
  have hPV : P * V = V := by
    unfold P V
    rw [mul_vecMulVec, cellProj_mulVec_cellUniform]
  have hVV : V * V = V := by
    unfold V
    rw [vecMulVec_mul_vecMulVec, cellUniform_dotProduct_self h, one_smul]
  have hn := posSemidef_conjTranspose_mul_self (P - V)
  rw [conjTranspose_sub, hV, show Pᴴ = P from conjTranspose_cellProj A, sub_mul, mul_sub,
    mul_sub, hVP, hPV, hVV, sub_self, sub_zero, show P * P = P from cellProj_mul_self A] at hn
  apply Matrix.le_iff.mpr
  rw [conjTranspose_cellProj, cellEmbed, mul_add, cellProj_mul_self, mul_vecMulVec,
    mulVec_sub, cellProj_mulVec_univ, cellProj_mulVec_cellUniform, cellUniform_dotProduct_univ,
    sub_vecMulVec, smul_vecMulVec, Complex.coe_smul]
  convert hn.smul (sub_nonneg.mpr (overlap_mem A).2) using 1
  unfold P V overlap
  module

variable [Fintype C] [DecidableEq C] (A : C → Finset Y) (S : Finset C)

/-- Project onto allowed answers at cells in `S` and use the embedding everywhere else. -/
@[expose] def replace (c : C) := if c ∈ S then cellProj (A c) else cellEmbed (A c)

/-- Tensor product of the cell operators with projections on the queried set `S`. -/
@[expose] def localRef := piKron (replace A S)

/-- Lower bound on the overlap at a cell. Untouched cells contribute one. -/
@[expose] def factor (c : C) := if c ∈ S then overlap (A c) else 1

/-- The Gram matrix of the local reference is the projection onto allowed tables. -/
theorem localRef_gram : (localRef A S)ᴴ * localRef A S = allowedProj A := by
  rw [localRef, conjTranspose_piKron, piKron_mul, ← piKron_cellProj]
  congr 1
  funext c
  by_cases h : c ∈ S <;> simp [replace, h, conjTranspose_cellProj, cellProj_mul_self,
    conjTranspose_cellEmbed_mul_cellEmbed]

/-- The product of overlaps on the queried cells times the allowed projection is a lower bound for
the cross Gram matrix. -/
theorem lower (ha : ∀ c, (A c).Nonempty) :
    (∏ c ∈ S, overlap (A c)) • allowedProj A ≤ (localRef A S)ᴴ * embed A := by
  have h : (∏ c ∈ S, overlap (A c)) • allowedProj A =
      piKron (fun c => factor A S c • cellProj (A c)) := by
    rw [← piKron_cellProj]
    ext f g
    simp only [Matrix.smul_apply, piKron_apply, Complex.real_smul, Finset.prod_mul_distrib,
      ← Complex.ofReal_prod, factor, Finset.prod_ite_mem, Finset.univ_inter]
  rw [h, localRef, embed, conjTranspose_piKron, piKron_mul]
  apply tensor_mono
  · intro c
    apply PosSemidef.nonneg
    have hp := posSemidef_conjTranspose_mul_self (cellEmbed (A c))
    rw [conjTranspose_cellEmbed_mul_cellEmbed] at hp
    apply hp.smul
    unfold factor
    split
    · exact (overlap_mem _).1
    · exact zero_le_one
  · intro c
    by_cases hc : c ∈ S
    · simpa only [factor, replace, hc, ite_true] using cell_lower (ha c)
    · simp [factor, replace, hc, conjTranspose_cellEmbed_mul_cellEmbed]

end

variable (A : C → Finset Y) (S : Finset C)

/-- Sum of the overlap losses over the distinct cells in `S`. -/
@[expose] def deficit := ∑ c ∈ S, (1 - overlap (A c))

theorem loss_le : 1 - ∏ c ∈ S, overlap (A c) ≤ deficit A S := by
  classical
  unfold deficit
  induction S using Finset.induction_on with
  | empty => simp
  | @insert c s hc ih =>
    have hp : (∏ i ∈ s, overlap (A i)) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => (overlap_mem _).1) fun i _ => (overlap_mem _).2
    rw [Finset.prod_insert hc, Finset.sum_insert hc]
    nlinarith only [ih, mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr (overlap_mem (A c)).2)]

theorem deficit_nonneg : 0 ≤ deficit A S :=
  Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (overlap_mem _).2

theorem overlap_prod_mem :
    0 ≤ ∏ c ∈ S, overlap (A c) ∧ ∏ c ∈ S, overlap (A c) ≤ 1 :=
  ⟨Finset.prod_nonneg fun _ _ => (overlap_mem _).1,
    Finset.prod_le_one₀ (fun _ _ => (overlap_mem _).1) fun _ _ => (overlap_mem _).2⟩

/-- Probability of at least one forbidden answer on the distinct queried cells. -/
@[expose] def forbiddenMass := 1 - (∏ c ∈ S, overlap (A c)) ^ 2

theorem forbiddenMass_nonneg : 0 ≤ forbiddenMass A S := by
  obtain ⟨h, h'⟩ := overlap_prod_mem A S
  unfold forbiddenMass
  nlinarith

theorem forbiddenMass_le : forbiddenMass A S ≤ 2 * deficit A S := by
  unfold forbiddenMass
  nlinarith only [loss_le A S, sq_nonneg (1 - ∏ c ∈ S, overlap (A c))]

variable [DecidableEq Y] [Fintype C] [DecidableEq C]

/-- For scale `t ≥ 0`, the Gram matrix of the error is bounded by the allowed projection times `1
- 2 t r + t²`, where `r` is the product of the queried overlaps. -/
theorem scaled_gram_le (ha : ∀ c, (A c).Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    (embed A - t • localRef A S)ᴴ * (embed A - t • localRef A S) ≤
      (1 - 2 * t * (∏ c ∈ S, overlap (A c)) + t ^ 2) • allowedProj A := by
  let P := allowedProj A
  let r := ∏ c ∈ S, overlap (A c)
  have h := lower A S ha
  have h' : r • P ≤ (embed A)ᴴ * localRef A S := by
    have ht := (Matrix.le_iff.mp h).isHermitian.eq
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_smul, star_trivial, conjTranspose_allowedProj] at ht
    exact Matrix.le_iff.mpr (ht.symm ▸ Matrix.le_iff.mp h)
  rw [conjTranspose_sub, conjTranspose_smul, star_trivial, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    conjTranspose_embed_mul_embed, localRef_gram]
  refine (sub_le_sub (sub_le_sub le_rfl (smul_le_smul_of_nonneg_left h' ht))
    (sub_le_sub (smul_le_smul_of_nonneg_left h ht) le_rfl)).trans_eq ?_
  unfold r P
  module

/-- The unscaled error Gram matrix is bounded by twice the overlap deficit times the allowed
projection. -/
theorem gram_le (ha : ∀ c, (A c).Nonempty) :
    (embed A - localRef A S)ᴴ * (embed A - localRef A S) ≤
      (2 * deficit A S) • allowedProj A := by
  have h := scaled_gram_le A S ha (t := 1) zero_le_one
  rw [one_smul] at h
  have hp := posSemidef_conjTranspose_mul_self (embed A)
  rw [conjTranspose_embed_mul_embed] at hp
  exact h.trans (smul_le_smul_of_nonneg_right (by linarith [loss_le A S]) hp.nonneg)

section
variable {n : Type} [Fintype n] [DecidableEq n]

/-- If `K` commutes with the isometry `U` and the squared error of `J - K` is at most `a`, the
squared commutator error of `U` and `J` is at most `4 a`. -/
theorem commutator_gram (U J K : Matrix n n ℂ) (hu : Uᴴ * U = 1)
    (hk : U * K = K * U) {a : ℝ} (h : (J - K)ᴴ * (J - K) ≤ a • (1 : Matrix n n ℂ)) :
    (U * J - J * U)ᴴ * (U * J - J * U) ≤ (4 * a) • (1 : Matrix n n ℂ) := by
  let X := J - K
  let M := U * X
  let N := X * U
  have hM : Mᴴ * M ≤ a • (1 : Matrix n n ℂ) := by
    rw [show M = U * X from rfl, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᴴ, hu, Matrix.one_mul]
    exact h
  have hN : Nᴴ * N ≤ a • (1 : Matrix n n ℂ) := by
    apply Matrix.le_iff.mpr
    have hh := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same U
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hu] at hh
    simpa only [N, X, conjTranspose_mul, Matrix.mul_assoc] using hh
  have he : U * J - J * U = M - N := by
    unfold M N X
    rw [Matrix.mul_sub, Matrix.sub_mul, hk]
    abel
  rw [he]
  calc
    _ ≤ (Mᴴ * M + Nᴴ * N) + (Mᴴ * M + Nᴴ * N) := by
      apply Matrix.le_iff.mpr
      convert posSemidef_conjTranspose_mul_self (M + N) using 1
      simp only [conjTranspose_add, conjTranspose_sub, Matrix.add_mul, Matrix.sub_mul,
        Matrix.mul_add, Matrix.mul_sub]
      abel
    _ ≤ _ := (add_le_add (add_le_add hM hN) (add_le_add hM hN)).trans_eq (by module)

end

open scoped Kronecker

private theorem tensor_bound {W : Type} [Fintype W] [DecidableEq W]
    (K : Matrix (C → Y) (C → Y) ℂ) {a : ℝ} (hn : 0 ≤ a)
    (hg : (embed A - K)ᴴ * (embed A - K) ≤ a • allowedProj A) :
    let J := (1 : Matrix W W ℂ) ⊗ₖ embed A
    let L := (1 : Matrix W W ℂ) ⊗ₖ K
    (J - L)ᴴ * (J - L) ≤ a • (1 : Matrix (W × (C → Y)) _ ℂ) := by
  have hp := posSemidef_conjTranspose_mul_self (1 - allowedProj A)
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_allowedProj, Matrix.sub_mul,
    Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, allowedProj_mul_self, sub_self, sub_zero] at hp
  have h := hg.trans (smul_le_smul_of_nonneg_left (Matrix.le_iff.mpr hp) hn)
  let I : Matrix W W ℂ := 1
  have sub (M N : Matrix (C → Y) (C → Y) ℂ) :
      I ⊗ₖ (M - N) = I ⊗ₖ M - I ⊗ₖ N := by
    ext ⟨i,j⟩ ⟨k,l⟩; simp only [kronecker_apply, Matrix.sub_apply, mul_sub]
  have ht := (show I.PosSemidef from PosSemidef.one).kronecker (Matrix.le_iff.mp h)
  rw [sub, kronecker_smul, show I = 1 from rfl, one_kronecker_one] at ht
  dsimp only
  rw [← sub, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  exact Matrix.le_iff.mpr ht

/-- After tensoring with an identity, twice the overlap deficit still bounds the squared operator
norm of the error. -/
theorem gram_tensor {W : Type} [Fintype W] [DecidableEq W] (ha : ∀ c, (A c).Nonempty) :
    let J := (1 : Matrix W W ℂ) ⊗ₖ embed A
    let K := (1 : Matrix W W ℂ) ⊗ₖ localRef A S
    (J - K)ᴴ * (J - K) ≤ (2 * deficit A S) • (1 : Matrix (W × (C → Y)) _ ℂ) := by
  exact tensor_bound A _ (mul_nonneg (by norm_num) (deficit_nonneg _ _)) (gram_le A S ha)

/-- The centered error has squared norm bounded by the exact forbidden mass. -/
theorem scaled_gram_tensor {W : Type} [Fintype W] [DecidableEq W] (ha : ∀ c, (A c).Nonempty) :
    let J := (1 : Matrix W W ℂ) ⊗ₖ embed A
    let K := (1 : Matrix W W ℂ) ⊗ₖ ((∏ c ∈ S, overlap (A c)) • localRef A S)
    (J - K)ᴴ * (J - K) ≤ forbiddenMass A S • (1 : Matrix (W × (C → Y)) _ ℂ) := by
  refine tensor_bound A _ (forbiddenMass_nonneg A S) ?_
  refine (scaled_gram_le A S ha (overlap_prod_mem A S).1).trans_eq ?_
  unfold forbiddenMass
  congr 1
  ring

end
end AllowedTable.Parallel

end Quantum
