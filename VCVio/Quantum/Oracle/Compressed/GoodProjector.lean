/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.Quantum.Oracle.Compressed.TargetTransition
import QuantumFoundations.ForMathlib.Analysis.Matrix.PosSemidef
import QuantumFoundations.MatrixMap.Completion
import Mathlib.Algebra.Order.Chebyshev

/-!
# A good projector of one compressed cell that keeps the uniform superposition out

For a set `T` of values of one database cell, let `Π_T` be the target projector
(`Quantum.cellTargetProjector T`) and `|φ₀⟩` the uniform superposition. Let `V` be the cell
vectors with no component along `|φ₀⟩`, those whose values sum to zero. The *good projector*
`G_T = 1 - Π_T - |u_T⟩⟨u_T|` (`Quantum.cellGoodProjector T`), with
`u_T = |Y ∖ T|^(-1/2) ∑_{y ∉ T} |y⟩` (`Quantum.offTargetUnit T`), projects onto

`W_T = span {|⊥⟩} ⊕ {w supported off T with ∑ w = 0} = V ∩ ker Π_T`.

So `G_T` kills both the target values and `|φ₀⟩`, and fixes the empty cell. Unlike the diagonal
projector `1 - Π_T`, it never moves a vector of `V` out of `V`.

With `ε = |T| / |Y|`:

* on `V`, the weight outside `G_T` is at most `(1 - ε)⁻¹` times the weight on `T`, because the
  component along `u_T` of a vector `v ∈ V` is `|Y ∖ T|^(-1/2) ∑_{y ∉ T} v y`, and
  `∑_{y ∉ T} v y = -∑_{y ∈ T} v y`;
* a query with character `χ` moves little amplitude out of `W_T`:
  `‖(1 - G_T) (S diag(χ) S) G_T‖² ≤ (√2 + 2√ε)² ε / (1 - ε)`.

The file also collects the facts about pi-tensor products `Quantum.piKron` needed to lift these
one-cell statements to the database register: one factor can be singled out linearly, a
pi-tensor product of positive semidefinite factors is positive semidefinite, and a pi-tensor
product of projectors with one factor `C` has norm at most `‖C‖`.

## Main definitions

* `Quantum.offTargetUnit T`: the unit vector `u_T` along the values outside `T`.
* `Quantum.cellGoodProjector T`: the projector `1 - Π_T - |u_T⟩⟨u_T|`.

## Main results

* `Quantum.isStarProjection_cellGoodProjector`, `Quantum.cellGoodProjector_mul_cellTargetProjector`,
  `Quantum.cellGoodProjector_mul_cellUniformProjector`, `Quantum.cellGoodProjector_mulVec_none`.
* `Quantum.sum_norm_one_sub_cellGoodProjector_mulVec_sq_le`: the bad weight on `V`.
* `Quantum.l2_opNorm_one_sub_cellGoodProjector_mul_phaseCell_mul_le`: the one-cell transition.
* `Quantum.posSemidef_cellStumble`: the bad weight on `V` in the Loewner order.
* `Quantum.posSemidef_piKron`, `Quantum.isStarProjection_piKron`,
  `Quantum.l2_opNorm_piKron_update_le`.
-/

public section

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace Quantum

/-! ## Quadratic forms and the Loewner order -/

section quadratic

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A comparison of squared norms `‖A v‖² ≤ c ‖B v‖²` for every `v` is the Loewner inequality
`Aᴴ A ≤ c Bᴴ B`. -/
theorem posSemidef_smul_conjTranspose_mul_self_sub {A B : Matrix m n ℂ} {c : ℝ}
    (h : ∀ v, ∑ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ c * ∑ i, ‖(B *ᵥ v) i‖ ^ 2) :
    ((c : ℂ) • (Bᴴ * B) - Aᴴ * A).PosSemidef := by
  refine posSemidef_of_re_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · refine IsHermitian.sub ?_ (isHermitian_conjTranspose_mul_self A)
    rw [IsHermitian, conjTranspose_smul, (isHermitian_conjTranspose_mul_self B).eq,
      Complex.star_def, Complex.conj_ofReal]
  · rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re, smul_eq_mul,
      Complex.re_ofReal_mul, star_dotProduct_conjTranspose_mul_self_mulVec,
      star_dotProduct_conjTranspose_mul_self_mulVec, RCLike.ofReal_eq_complex_ofReal,
      Complex.ofReal_re, Complex.ofReal_re]
    linarith [h v]

end quadratic

/-! ## Pi-tensor products with one factor singled out -/

/-- A pi-tensor product of positive semidefinite operators is positive semidefinite. -/
theorem posSemidef_piKron {ι Z : Type*} [Fintype ι] [Finite Z] {A : ι → Matrix Z Z ℂ}
    (hA : ∀ i, (A i).PosSemidef) : (piKron A).PosSemidef := by
  classical
  have := Fintype.ofFinite Z
  open scoped MatrixOrder in
  have h : ∀ i, ∃ B : Matrix Z Z ℂ, A i = star B * B := fun i ↦
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA i).nonneg
  choose B hB using h
  have e : piKron A = (piKron B)ᴴ * piKron B := by
    rw [conjTranspose_piKron, piKron_mul]
    congr 1
    funext i
    rw [hB i, star_eq_conjTranspose]
  rw [e]
  exact posSemidef_conjTranspose_mul_self _

section piKron

variable {ι Z : Type*} [Fintype ι] [DecidableEq ι]

/-- An entry of a pi-tensor product with the factor at `i` replaced by `B`. -/
theorem piKron_update_apply (A : ι → Matrix Z Z ℂ) (i : ι) (B : Matrix Z Z ℂ) (D D' : ι → Z) :
    piKron (Function.update A i B) D D' =
      B (D i) (D' i) * ∏ j ∈ Finset.univ.erase i, A j (D j) (D' j) := by
  rw [piKron_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- A pi-tensor product is subtractive in each factor. -/
theorem piKron_update_sub (A : ι → Matrix Z Z ℂ) (i : ι) (B C : Matrix Z Z ℂ) :
    piKron (Function.update A i B) - piKron (Function.update A i C) =
      piKron (Function.update A i (B - C)) := by
  ext D D'
  simp only [Matrix.sub_apply, piKron_update_apply, sub_mul]

/-- A pi-tensor product is homogeneous in each factor. -/
theorem piKron_update_smul (A : ι → Matrix Z Z ℂ) (i : ι) (c : ℂ) (B : Matrix Z Z ℂ) :
    piKron (Function.update A i (c • B)) = c • piKron (Function.update A i B) := by
  ext D D'
  simp only [Matrix.smul_apply, piKron_update_apply, smul_eq_mul, mul_assoc]

/-- A pi-tensor product with a zero factor vanishes. -/
@[simp]
theorem piKron_update_zero (A : ι → Matrix Z Z ℂ) (i : ι) :
    piKron (Function.update A i 0) = 0 := by
  ext D D'
  simp only [piKron_update_apply, Matrix.zero_apply, zero_mul]

/-- An entry of an operator on a single factor. -/
theorem piKron_mulSingle_apply [DecidableEq Z] (i : ι) (B : Matrix Z Z ℂ) (D D' : ι → Z) :
    piKron (Pi.mulSingle i B) D D' =
      B (D i) (D' i) * ∏ j ∈ Finset.univ.erase i, (1 : Matrix Z Z ℂ) (D j) (D' j) :=
  piKron_update_apply 1 i B D D'

/-- An operator on a single factor is subtractive in that factor. -/
theorem piKron_mulSingle_sub [DecidableEq Z] (i : ι) (B C : Matrix Z Z ℂ) :
    piKron (Pi.mulSingle i B) - piKron (Pi.mulSingle i C) = piKron (Pi.mulSingle i (B - C)) :=
  piKron_update_sub 1 i B C

/-- An operator on a single factor is homogeneous in that factor. -/
theorem piKron_mulSingle_smul [DecidableEq Z] (i : ι) (c : ℂ) (B : Matrix Z Z ℂ) :
    piKron (Pi.mulSingle i (c • B)) = c • piKron (Pi.mulSingle i B) :=
  piKron_update_smul 1 i c B

/-- Operators on the same single factor multiply in that factor. -/
theorem piKron_mulSingle_mul [Fintype Z] [DecidableEq Z] (i : ι) (A B : Matrix Z Z ℂ) :
    piKron (Pi.mulSingle i A) * piKron (Pi.mulSingle i B) = piKron (Pi.mulSingle i (A * B)) := by
  rw [piKron_mul, Pi.mulSingle_mul]
  rfl

/-- An identity on a single factor is the identity. -/
theorem piKron_mulSingle_one [DecidableEq Z] (i : ι) :
    piKron (Pi.mulSingle i (1 : Matrix Z Z ℂ)) = 1 := by
  rw [Pi.mulSingle_one]
  exact piKron_one

/-- The complement of an operator on a single factor is the complement on that factor. -/
theorem one_sub_piKron_mulSingle [DecidableEq Z] (i : ι) (A : Matrix Z Z ℂ) :
    1 - piKron (Pi.mulSingle i A) = piKron (Pi.mulSingle i (1 - A)) := by
  conv_lhs => rw [← piKron_mulSingle_one (ι := ι) i]
  exact piKron_update_sub 1 i 1 A

variable [Fintype Z]

/-- A pi-tensor product of projectors is a projector. -/
theorem isStarProjection_piKron {A : ι → Matrix Z Z ℂ} (hA : ∀ i, IsStarProjection (A i)) :
    IsStarProjection (piKron A) where
  isIdempotentElem := by
    rw [IsIdempotentElem, piKron_mul]
    congr 1
    funext i
    exact (hA i).isIdempotentElem.eq
  isSelfAdjoint := by
    rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_piKron]
    congr 1
    funext i
    rw [← star_eq_conjTranspose]
    exact (hA i).isSelfAdjoint.star_eq

/-- A pi-tensor product of projectors with one factor replaced by `C` has norm at most `‖C‖`. -/
theorem l2_opNorm_piKron_update_le [DecidableEq Z] {M : ι → Matrix Z Z ℂ}
    (hM : ∀ j, IsStarProjection (M j)) (i : ι) (C : Matrix Z Z ℂ) :
    ‖piKron (Function.update M i C)‖ ≤ ‖C‖ := by
  set c : ℝ := ‖C‖ ^ 2
  set B := piKron (Function.update M i C)
  set P := piKron (Function.update M i 1)
  have hMM : ∀ j, (M j)ᴴ * M j = M j := fun j ↦ by
    rw [← star_eq_conjTranspose, (hM j).isSelfAdjoint.star_eq, (hM j).isIdempotentElem.eq]
  have hBB : Bᴴ * B = piKron (Function.update M i (Cᴴ * C)) := by
    rw [conjTranspose_piKron, piKron_mul]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Function.update_of_ne hj, hMM j]
  have hP : IsStarProjection P := isStarProjection_piKron fun j ↦ by
    by_cases hj : j = i
    · subst hj
      simp
    · simpa [Function.update_of_ne hj] using hM j
  have hcC : ((c : ℂ) • (1 : Matrix Z Z ℂ) - Cᴴ * C).PosSemidef := by
    have h := MatrixMap.posSemidef_l2_opNorm_sq_smul_one_sub C
    rwa [RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
  have hpos : (piKron (Function.update M i ((c : ℂ) • 1 - Cᴴ * C))).PosSemidef :=
    posSemidef_piKron fun j ↦ by
      by_cases hj : j = i
      · subst hj
        simpa using hcC
      · simp only [Function.update_of_ne hj]
        rw [← hMM j]
        exact posSemidef_conjTranspose_mul_self _
  rw [← piKron_update_sub, piKron_update_smul, ← hBB] at hpos
  refine l2_opNorm_le_of_sum_norm_mulVec_sq_le (norm_nonneg C) fun v ↦ ?_
  have h₁ := hpos.dotProduct_mulVec_nonneg v
  have hre : 0 ≤ (star v ⬝ᵥ (((c : ℂ) • P - Bᴴ * B) *ᵥ v)).re :=
    (Complex.nonneg_iff.mp h₁).1
  have hPP : Pᴴ * P = P := by
    rw [← star_eq_conjTranspose, hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re, smul_eq_mul,
    Complex.re_ofReal_mul, star_dotProduct_conjTranspose_mul_self_mulVec, ← hPP,
    star_dotProduct_conjTranspose_mul_self_mulVec, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_re, Complex.ofReal_re] at hre
  have hPv := sum_norm_mulVec_sq_le P v
  have hPn : ‖P‖ ^ 2 ≤ 1 := by nlinarith [hP.norm_le, norm_nonneg P]
  have hv0 : 0 ≤ ∑ j, ‖v j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hc0 : 0 ≤ c := sq_nonneg _
  calc ∑ j, ‖(B *ᵥ v) j‖ ^ 2 ≤ c * ∑ j, ‖(P *ᵥ v) j‖ ^ 2 := by linarith
    _ ≤ c * (‖P‖ ^ 2 * ∑ j, ‖v j‖ ^ 2) := by gcongr
    _ ≤ c * (1 * ∑ j, ‖v j‖ ^ 2) := by gcongr
    _ = ‖C‖ ^ 2 * ∑ j, ‖v j‖ ^ 2 := by rw [one_mul]

end piKron

/-! ## The good projector of one cell -/

section cell

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The amplitude `|Y ∖ T|^(-1/2)` of each value outside `T` in `Quantum.offTargetUnit T`; it is
zero when every value lies in `T`. -/
@[expose]
noncomputable def offTargetAmp (T : Finset Y) : ℂ :=
  ((√(Tᶜ.card : ℝ))⁻¹ : ℝ)

/-- The unit vector `u_T = |Y ∖ T|^(-1/2) ∑_{y ∉ T} |y⟩` along the values outside `T`. It is zero
when every value lies in `T`. -/
@[expose]
noncomputable def offTargetUnit (T : Finset Y) : Option Y → ℂ :=
  fun a ↦ a.elim 0 fun y ↦ if y ∈ T then 0 else offTargetAmp T

@[simp]
theorem offTargetUnit_none (T : Finset Y) : offTargetUnit T none = 0 :=
  rfl

@[simp]
theorem offTargetUnit_some (T : Finset Y) (y : Y) :
    offTargetUnit T (some y) = if y ∈ T then 0 else offTargetAmp T :=
  rfl

/-- The good projector `G_T = 1 - Π_T - |u_T⟩⟨u_T|` of one cell: the projector onto the empty cell
plus the vectors supported outside `T` whose values sum to zero. It kills the target values and
the uniform superposition `|φ₀⟩`. -/
@[expose]
noncomputable def cellGoodProjector (T : Finset Y) : Matrix (Option Y) (Option Y) ℂ :=
  1 - cellTargetProjector T - vecMulVec (offTargetUnit T) (star (offTargetUnit T))

/-- A sum over the values that skips the values in `T` is a sum over the complement of `T`. -/
private theorem sum_ite_mem_zero {M : Type*} [AddCommMonoid M] (T : Finset Y) (f : Y → M) :
    ∑ y, (if y ∈ T then 0 else f y) = ∑ y ∈ Tᶜ, f y := by
  rw [← Finset.sum_add_sum_compl T]
  rw [Finset.sum_eq_zero fun y hy ↦ ite_eq_left hy, zero_add]
  exact Finset.sum_congr rfl fun y hy ↦ ite_eq_right (Finset.mem_compl.mp hy)

/-- The square of the off-target amplitude is `|Y ∖ T|⁻¹`, also when `T` is all of `Y`. -/
theorem offTargetAmp_mul_self (T : Finset Y) :
    offTargetAmp T * offTargetAmp T = (Tᶜ.card : ℂ)⁻¹ := by
  rw [offTargetAmp, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  push_cast
  rfl

theorem star_offTargetUnit (T : Finset Y) : star (offTargetUnit T) = offTargetUnit T := by
  ext a
  rcases a with _ | y
  · simp
  · simp only [Pi.star_apply, offTargetUnit_some]
    split_ifs <;> simp [offTargetAmp, Complex.conj_ofReal]

/-- **The good projector on a vector.** It keeps the empty-cell amplitude, clears the target
values, and removes from the values outside `T` their mean over `Y ∖ T`. -/
theorem cellGoodProjector_mulVec (T : Finset Y) (v : Option Y → ℂ) :
    cellGoodProjector T *ᵥ v = fun a ↦ a.elim (v none) fun y ↦
      if y ∈ T then 0
      else v (some y) - (Tᶜ.card : ℂ)⁻¹ * ∑ z, (if z ∈ T then 0 else v (some z)) := by
  have hdot : star (offTargetUnit T) ⬝ᵥ v =
      offTargetAmp T * ∑ z, (if z ∈ T then 0 else v (some z)) := by
    rw [star_offTargetUnit, dotProduct, Fintype.sum_option, Finset.mul_sum]
    simp only [offTargetUnit_none, zero_mul, zero_add, offTargetUnit_some, ite_mul, mul_ite,
      mul_zero]
  rw [cellGoodProjector, sub_mulVec, sub_mulVec, one_mulVec, cellTargetProjector_mulVec,
    vecMulVec_mulVec, hdot]
  ext a
  rcases a with _ | y
  · simp
  · simp only [Pi.sub_apply, Option.elim_some, Pi.smul_apply, offTargetUnit_some]
    split_ifs
    · simp
    · rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, sub_zero, ← mul_assoc,
        offTargetAmp_mul_self, mul_comm]

/-- The complement of the good projector on a vector: the target values, and the mean over
`Y ∖ T` of the values outside `T` at every value outside `T`. -/
theorem one_sub_cellGoodProjector_mulVec (T : Finset Y) (v : Option Y → ℂ) :
    (1 - cellGoodProjector T) *ᵥ v = fun a ↦ a.elim 0 fun y ↦
      if y ∈ T then v (some y) else (Tᶜ.card : ℂ)⁻¹ * ∑ z, (if z ∈ T then 0 else v (some z)) := by
  rw [sub_mulVec, one_mulVec, cellGoodProjector_mulVec]
  ext a
  rcases a with _ | y
  · simp
  · simp only [Pi.sub_apply, Option.elim_some]
    split_ifs <;> ring

/-- The image of the good projector has no component along `|φ₀⟩`: its values sum to zero. -/
theorem sum_cellGoodProjector_mulVec_some (T : Finset Y) (v : Option Y → ℂ) :
    ∑ y, (cellGoodProjector T *ᵥ v) (some y) = 0 := by
  simp only [cellGoodProjector_mulVec, Option.elim_some]
  rw [sum_ite_mem_zero, sum_ite_mem_zero, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul]
  by_cases h : (Tᶜ.card : ℂ) = 0
  · rw [h, zero_mul, sub_zero]
    rw [Nat.cast_eq_zero, Finset.card_eq_zero] at h
    rw [h, Finset.sum_empty]
  · rw [← mul_assoc, mul_inv_cancel₀ h, one_mul, sub_self]

/-- The good projector keeps the empty cell. -/
theorem cellGoodProjector_mulVec_none (T : Finset Y) :
    cellGoodProjector T *ᵥ Pi.single none 1 = Pi.single none 1 := by
  rw [cellGoodProjector_mulVec]
  ext a
  rcases a with _ | y
  · simp
  · simp

theorem cellTargetProjector_mulVec_offTargetUnit (T : Finset Y) :
    cellTargetProjector T *ᵥ offTargetUnit T = 0 := by
  rw [cellTargetProjector_mulVec]
  ext a
  rcases a with _ | y
  · rfl
  · simp only [Option.elim_some, offTargetUnit_some, Pi.zero_apply]
    split_ifs <;> rfl

private theorem cellTargetProjector_mul_offTarget (T : Finset Y) :
    cellTargetProjector T * vecMulVec (offTargetUnit T) (star (offTargetUnit T)) = 0 := by
  rw [mul_vecMulVec, cellTargetProjector_mulVec_offTargetUnit, zero_vecMulVec]

private theorem offTarget_mul_cellTargetProjector (T : Finset Y) :
    vecMulVec (offTargetUnit T) (star (offTargetUnit T)) * cellTargetProjector T = 0 := by
  have h := congrArg conjTranspose (cellTargetProjector_mul_offTarget T)
  rwa [conjTranspose_mul, conjTranspose_vecMulVec, star_star, conjTranspose_zero,
    ← star_eq_conjTranspose, (isStarProjection_cellTargetProjector T).isSelfAdjoint.star_eq] at h

private theorem isStarProjection_offTarget (T : Finset Y) :
    IsStarProjection (vecMulVec (offTargetUnit T) (star (offTargetUnit T))) where
  isIdempotentElem := by
    rw [IsIdempotentElem, vecMulVec_mul_vecMulVec]
    by_cases hT : Tᶜ.Nonempty
    · have hdot : star (offTargetUnit T) ⬝ᵥ offTargetUnit T = 1 := by
        have hy : ∀ y, offTargetUnit T (some y) * offTargetUnit T (some y) =
            if y ∈ T then 0 else (Tᶜ.card : ℂ)⁻¹ := fun y ↦ by
          simp only [offTargetUnit_some]
          split_ifs <;> simp [offTargetAmp_mul_self]
        rw [star_offTargetUnit, dotProduct, Fintype.sum_option]
        simp only [offTargetUnit_none, mul_zero, zero_add, hy]
        rw [sum_ite_mem_zero, Finset.sum_const, nsmul_eq_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hT.card_pos.ne')]
      rw [hdot, one_smul]
    · have hu : offTargetUnit T = 0 := by
        ext a
        rcases a with _ | y
        · rfl
        · have hy : y ∈ T := by
            by_contra hy
            exact hT ⟨y, Finset.mem_compl.mpr hy⟩
          simp [hy]
      simp [hu]
  isSelfAdjoint := by
    rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_vecMulVec, star_star]

/-- The good projector is an orthogonal projector. -/
theorem isStarProjection_cellGoodProjector (T : Finset Y) :
    IsStarProjection (cellGoodProjector T) := by
  exact (isStarProjection_offTarget T).sub_of_mul_eq_left
    (isStarProjection_cellTargetProjector T).one_sub (by
      rw [Matrix.mul_sub, Matrix.mul_one, offTarget_mul_cellTargetProjector, sub_zero])

/-- The good projector kills the target values. -/
theorem cellGoodProjector_mul_cellTargetProjector (T : Finset Y) :
    cellGoodProjector T * cellTargetProjector T = 0 := by
  rw [cellGoodProjector, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul,
    (isStarProjection_cellTargetProjector T).isIdempotentElem.eq, sub_self,
    offTarget_mul_cellTargetProjector, sub_zero]

/-- The good projector has no target values in its range. -/
theorem cellTargetProjector_mul_cellGoodProjector (T : Finset Y) :
    cellTargetProjector T * cellGoodProjector T = 0 := by
  rw [cellGoodProjector, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one,
    (isStarProjection_cellTargetProjector T).isIdempotentElem.eq, sub_self,
    cellTargetProjector_mul_offTarget, sub_zero]

/-- The good projector kills the uniform superposition. -/
theorem cellGoodProjector_mul_cellUniformProjector (T : Finset Y) :
    cellGoodProjector T * cellUniformProjector Y = 0 := by
  have hv : cellGoodProjector T *ᵥ cellUniform Y = 0 := by
    rw [cellGoodProjector_mulVec]
    ext a
    rcases a with _ | y
    · rfl
    · simp only [Option.elim_some, cellUniform_some, Pi.zero_apply]
      split_ifs with hy
      · rfl
      · have hc : (Tᶜ.card : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨y, Finset.mem_compl.mpr hy⟩).ne'
        rw [sum_ite_mem_zero, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc,
          one_mul, sub_self]
  rw [cellUniformProjector, mul_vecMulVec, hv, zero_vecMulVec]

/-- The uniform superposition is orthogonal to the range of the good projector. -/
theorem cellUniformProjector_mul_cellGoodProjector (T : Finset Y) :
    cellUniformProjector Y * cellGoodProjector T = 0 := by
  have h := congrArg conjTranspose (cellGoodProjector_mul_cellUniformProjector T)
  have hG := (isStarProjection_cellGoodProjector T).isSelfAdjoint.star_eq
  rw [conjTranspose_mul, conjTranspose_zero, ← star_eq_conjTranspose (cellGoodProjector T), hG,
    cellUniformProjector, conjTranspose_vecMulVec, star_cellUniform] at h
  rwa [cellUniformProjector]

/-- **Bad weight of a vector with no component along `|φ₀⟩`.** For a cell vector `v` whose values
sum to zero, and `ε = |T| / |Y| < 1`, the squared norm outside the good projector is at most
`(1 - ε)⁻¹` times the squared norm on the target values. -/
theorem sum_norm_one_sub_cellGoodProjector_mulVec_sq_le (T : Finset Y)
    (hT : (T.card : ℝ) < Fintype.card Y) {v : Option Y → ℂ} (hv : ∑ y, v (some y) = 0) :
    ∑ a, ‖((1 - cellGoodProjector T) *ᵥ v) a‖ ^ 2 ≤
      (1 - (T.card : ℝ) / Fintype.card Y)⁻¹ * ∑ a, ‖(cellTargetProjector T *ᵥ v) a‖ ^ 2 := by
  set s := ∑ z, (if z ∈ T then 0 else v (some z)) with hs
  set P := ∑ y ∈ T, ‖v (some y)‖ ^ 2 with hP
  set t : ℝ := (T.card : ℝ)
  set N : ℝ := (Fintype.card Y : ℝ)
  set n : ℝ := (Tᶜ.card : ℝ) with hndef
  have hnN : n = N - t := by
    rw [hndef, Finset.card_compl, Nat.cast_sub (Finset.card_le_univ T)]
  have hn : 0 < n := by rw [hnN]; linarith
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  -- The sum outside `T` is minus the sum on `T`.
  have hsT : s = -∑ y ∈ T, v (some y) := by
    rw [hs, sum_ite_mem_zero]
    have h := Finset.sum_add_sum_compl T fun y ↦ v (some y)
    rw [hv] at h
    linear_combination h
  have hsP : ‖s‖ ^ 2 ≤ t * P := by
    rw [hsT, norm_neg]
    have h1 : ‖∑ y ∈ T, v (some y)‖ ≤ ∑ y ∈ T, ‖v (some y)‖ := norm_sum_le _ _
    have h2 := sq_sum_le_card_mul_sum_sq (s := T) (f := fun y ↦ ‖v (some y)‖)
    calc ‖∑ y ∈ T, v (some y)‖ ^ 2 ≤ (∑ y ∈ T, ‖v (some y)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ t * P := h2
  have hbad : ∑ a, ‖((1 - cellGoodProjector T) *ᵥ v) a‖ ^ 2 = P + ‖s‖ ^ 2 / n := by
    have e : ∀ a, ‖((1 - cellGoodProjector T) *ᵥ v) a‖ ^ 2 =
        a.elim 0 fun y ↦ if y ∈ T then ‖v (some y)‖ ^ 2 else ‖s‖ ^ 2 / n ^ 2 := by
      intro a
      rw [one_sub_cellGoodProjector_mulVec]
      rcases a with _ | y
      · simp
      · simp only [Option.elim_some]
        split_ifs
        · rfl
        · rw [norm_mul, norm_inv, Complex.norm_natCast, ← hs, mul_pow, inv_pow, div_eq_inv_mul]
    simp only [e, Fintype.sum_option, Option.elim_none, Option.elim_some, zero_add]
    rw [← Finset.sum_add_sum_compl T, Finset.sum_ite_of_true (fun y hy ↦ hy),
      Finset.sum_ite_of_false (fun y hy ↦ Finset.mem_compl.mp hy), Finset.sum_const,
      nsmul_eq_mul, ← hP, ← hndef]
    field_simp
  have htarget : ∑ a, ‖(cellTargetProjector T *ᵥ v) a‖ ^ 2 = P := by
    have e : ∀ a, ‖(cellTargetProjector T *ᵥ v) a‖ ^ 2 =
        a.elim 0 fun y ↦ if y ∈ T then ‖v (some y)‖ ^ 2 else 0 := by
      intro a
      rw [cellTargetProjector_mulVec]
      rcases a with _ | y
      · simp
      · simp only [Option.elim_some]
        split_ifs <;> simp
    simp only [e, Fintype.sum_option, Option.elim_none, Option.elim_some, zero_add]
    rw [← Finset.sum_add_sum_compl T, Finset.sum_ite_of_true (fun y hy ↦ hy),
      Finset.sum_ite_of_false (fun y hy ↦ Finset.mem_compl.mp hy), Finset.sum_const_zero,
      add_zero]
  rw [hbad, htarget]
  have hcoef : (1 - t / N)⁻¹ = N / n := by
    have hN : 0 < N := lt_of_le_of_lt (Nat.cast_nonneg _) hT
    rw [hnN]
    field_simp
  rw [hcoef]
  have : ‖s‖ ^ 2 / n ≤ t * P / n := div_le_div_of_nonneg_right hsP hn.le
  calc P + ‖s‖ ^ 2 / n ≤ P + t * P / n := by linarith
    _ = N / n * P := by
        rw [show N = n + t by linarith]
        field_simp

/-- **The bad weight in the Loewner order.** With `Q = 1 - |φ₀⟩⟨φ₀|` and `ε = |T| / |Y| < 1`,
`Q (1 - G_T) Q ≤ (1 - ε)⁻¹ Q Π_T Q`. -/
theorem posSemidef_cellStumble [Nonempty Y] (T : Finset Y) (hT : (T.card : ℝ) < Fintype.card Y) :
    ((((1 - (T.card : ℝ) / Fintype.card Y)⁻¹ : ℝ) : ℂ) •
        ((1 - cellUniformProjector Y) * cellTargetProjector T * (1 - cellUniformProjector Y)) -
      (1 - cellUniformProjector Y) * (1 - cellGoodProjector T) *
        (1 - cellUniformProjector Y)).PosSemidef := by
  have hQ := (isStarProjection_cellUniformProjector (Y := Y)).one_sub
  have hPi := isStarProjection_cellTargetProjector T
  have hG := (isStarProjection_cellGoodProjector T).one_sub
  have hsq : ∀ {P : Matrix (Option Y) (Option Y) ℂ}, IsStarProjection P →
      (P * (1 - cellUniformProjector Y))ᴴ * (P * (1 - cellUniformProjector Y)) =
        (1 - cellUniformProjector Y) * P * (1 - cellUniformProjector Y) := by
    intro P hP
    rw [conjTranspose_mul, ← star_eq_conjTranspose, ← star_eq_conjTranspose,
      hQ.isSelfAdjoint.star_eq, hP.isSelfAdjoint.star_eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc P P, hP.isIdempotentElem.eq, Matrix.mul_assoc]
  rw [← hsq hPi, ← hsq hG]
  refine posSemidef_smul_conjTranspose_mul_self_sub fun v ↦ ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  exact sum_norm_one_sub_cellGoodProjector_mulVec_sq_le T hT
    (sum_one_sub_cellUniformProjector_mulVec_some v)

section phase

variable [AddCommGroup Y]

/-- A phase cell fixes the uniform superposition. -/
theorem phaseCell_mulVec_cellUniform (χ : AddChar Y ℂ) :
    phaseCell Y χ *ᵥ cellUniform Y = cellUniform Y := by
  have h₃ : diagonal (fun a : Option Y ↦ χ (a.getD 0)) *ᵥ Pi.single none 1 = Pi.single none 1 := by
    ext u
    rw [mulVec_diagonal]
    rcases u with _ | y <;> simp
  rw [phaseCell, ← mulVec_mulVec, ← mulVec_mulVec, cellCompress_mulVec_cellUniform, h₃,
    cellCompress_mulVec_bot]

/-- A phase cell fixes the projector onto `|φ₀⟩` from the left. -/
theorem phaseCell_mul_cellUniformProjector (χ : AddChar Y ℂ) :
    phaseCell Y χ * cellUniformProjector Y = cellUniformProjector Y := by
  rw [cellUniformProjector, mul_vecMulVec, phaseCell_mulVec_cellUniform]

/-- A phase cell fixes the projector onto `|φ₀⟩` from the right. -/
theorem cellUniformProjector_mul_phaseCell (χ : AddChar Y ℂ) :
    cellUniformProjector Y * phaseCell Y χ = cellUniformProjector Y := by
  rw [cellUniformProjector, vecMulVec_mul, cellUniform_vecMul_phaseCell]

/-- **One query moves little amplitude out of the good subspace.** For a character `χ` and
`ε = |T| / |Y| < 1`,

`‖(1 - G_T) (S diag(χ) S) G_T‖² ≤ (√2 + 2√ε)² ε / (1 - ε)`.

The image of `G_T` has no component along `|φ₀⟩`, and a phase cell keeps it so; on such vectors the
weight outside `G_T` is at most `(1 - ε)⁻¹` times the weight on `T`
(`Quantum.sum_norm_one_sub_cellGoodProjector_mulVec_sq_le`), and the weight that one query moves
into `T` is bounded by `Quantum.sum_norm_cellTargetTransition_mulVec_sq_le`. -/
theorem l2_opNorm_one_sub_cellGoodProjector_mul_phaseCell_mul_le (χ : AddChar Y ℂ)
    (T : Finset Y) (hT : (T.card : ℝ) < Fintype.card Y) :
    ‖(1 - cellGoodProjector T) * phaseCell Y χ * cellGoodProjector T‖ ^ 2 ≤
      (√2 + 2 * √((T.card : ℝ) / Fintype.card Y)) ^ 2 * ((T.card : ℝ) / Fintype.card Y) /
        (1 - (T.card : ℝ) / Fintype.card Y) := by
  set ε : ℝ := (T.card : ℝ) / Fintype.card Y with hεdef
  have hN : (0 : ℝ) < Fintype.card Y := lt_of_le_of_lt (Nat.cast_nonneg _) hT
  have hε : ε < 1 := (div_lt_one hN).mpr hT
  have hε1 : 0 < 1 - ε := by linarith
  have hε0 : 0 ≤ ε := by positivity
  set c := (√2 + 2 * √ε) ^ 2 * ε / (1 - ε) with hcdef
  have hc : 0 ≤ c := by positivity
  set K := (1 - cellGoodProjector T) * phaseCell Y χ * cellGoodProjector T
  have hG := isStarProjection_cellGoodProjector T
  suffices key : ‖K‖ ≤ √c by
    calc ‖K‖ ^ 2 ≤ √c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) key 2
      _ = c := Real.sq_sqrt hc
  refine l2_opNorm_le_of_sum_norm_mulVec_sq_le (Real.sqrt_nonneg _) fun v ↦ ?_
  rw [Real.sq_sqrt hc]
  set w := cellGoodProjector T *ᵥ v
  have hw := sum_cellGoodProjector_mulVec_some T v
  have hz : ∑ y, (phaseCell Y χ *ᵥ w) (some y) = 0 := by
    rw [sum_phaseCell_mulVec_some, hw]
  have h1 := sum_norm_one_sub_cellGoodProjector_mulVec_sq_le T hT hz
  have hPi : cellTargetProjector T *ᵥ (phaseCell Y χ *ᵥ w) = cellTargetTransition T χ *ᵥ w := by
    have hw' : (1 - cellTargetProjector T) *ᵥ w = w := by
      rw [mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul,
        cellTargetProjector_mul_cellGoodProjector, sub_zero]
    rw [cellTargetTransition, ← mulVec_mulVec, ← mulVec_mulVec, hw']
  have h2 := sum_norm_cellTargetTransition_mulVec_sq_le χ T hw
  have h3 : ∑ a, ‖w a‖ ^ 2 ≤ ∑ a, ‖v a‖ ^ 2 := by
    have h := sum_norm_mulVec_sq_le (cellGoodProjector T) v
    have hn : ‖cellGoodProjector T‖ ^ 2 ≤ 1 := by
      nlinarith [hG.norm_le, norm_nonneg (cellGoodProjector T)]
    exact h.trans (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hn)
  have hKv : K *ᵥ v = (1 - cellGoodProjector T) *ᵥ (phaseCell Y χ *ᵥ w) := by
    simp only [K, w, mulVec_mulVec, Matrix.mul_assoc]
  rw [hKv]
  rw [hPi] at h1
  have hinv : 0 ≤ (1 - ε)⁻¹ := inv_nonneg.mpr hε1.le
  have hb : 0 ≤ (√2 + 2 * √ε) ^ 2 * ε := by positivity
  calc ∑ a, ‖((1 - cellGoodProjector T) *ᵥ (phaseCell Y χ *ᵥ w)) a‖ ^ 2
      ≤ (1 - ε)⁻¹ * ∑ a, ‖(cellTargetTransition T χ *ᵥ w) a‖ ^ 2 := h1
    _ ≤ (1 - ε)⁻¹ * ((√2 + 2 * √ε) ^ 2 * ε * ∑ a, ‖w a‖ ^ 2) := by gcongr
    _ ≤ (1 - ε)⁻¹ * ((√2 + 2 * √ε) ^ 2 * ε * ∑ a, ‖v a‖ ^ 2) := by gcongr
    _ = c * ∑ a, ‖v a‖ ^ 2 := by rw [hcdef, div_eq_mul_inv]; ring

end phase

end cell

end Quantum
