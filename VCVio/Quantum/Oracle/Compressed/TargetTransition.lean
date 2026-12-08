/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.Quantum.Oracle.Compressed.Phase
public import QuantumFoundations.MatrixMap.Pinching
public import QuantumFoundations.MatrixMap.Norm
public import QuantumFoundations.MatrixMap.OpNorm
import Mathlib.Algebra.Order.Chebyshev

/-!
# Transitions of one compressed cell into a target set

For a set `T` of values of one database cell, let `Π_T` project the cell register `ℂ^(Option Y)`
onto the values in `T` (`Quantum.cellTargetProjector`). A query with a nontrivial character `χ`
acts on the queried cell by `Quantum.phaseCell Y χ = S diag(χ) S`, where `S` is the one-cell
compression. This file bounds the amplitude that one query moves from outside `T` into `T`.

The bound holds on the subspace `V` of cell vectors with no component along the uniform
superposition `|φ₀⟩`, the vectors whose values sum to zero. Every phase cell preserves the
component along `|φ₀⟩` (`Quantum.sum_phaseCell_mulVec_some`), since `S` swaps `|φ₀⟩` with the empty
cell and the phase of the empty cell is one; so `V` is invariant. For `v ∈ V` and
`ε = |T| / |Y|`,

`‖Π_T (S diag(χ) S) (1 - Π_T) v‖² ≤ (√2 + 2√ε)² ε ‖v‖²`.

The entry of the image at a value `y ∈ T` is `χ y A + B`, with `A` and `B` independent of `y`.
The empty-cell amplitude enters `A` with weight `|Y|^(-1/2)`; the `χ`-weighted sum of the values
outside `T`, of size at most `√|Y| ‖v‖`, enters `B` with weight `1 / |Y|`; and for `v ∈ V` the
plain sum of the values outside `T` is minus the sum over `T`, of size at most `√|T| ‖v‖`.

## Main definitions

* `Quantum.cellTargetProjector T`: the projector of one cell onto the values in `T`.
* `Quantum.cellUniformProjector Y`: the projector of one cell onto `|φ₀⟩`.
* `Quantum.cellTargetTransition T χ`: the operator `Π_T (S diag(χ) S) (1 - Π_T)`.

## Main results

* `Quantum.sum_phaseCell_mulVec_some`: a phase cell preserves the sum of the values of a cell
  vector, so it preserves `V`.
* `Quantum.sum_norm_cellTargetTransition_mulVec_sq_le`: the bound above, for vectors in `V`.
* `Quantum.l2_opNorm_cellTargetTransition_mul_one_sub_le`: the same bound as an operator norm
  after projecting onto `V`.
* `Quantum.re_trace_conj_cellTargetTransition_le`: the trace form, for a positive semidefinite
  state supported on `V`.
* `Quantum.sum_phaseOracle_mulVec_update_some`: the phase oracle preserves, for every cell, the
  states with no component along `|φ₀⟩` in that cell.
* `Quantum.sum_trace_labelProjector_map_mul`: the weights on the labels of the value of a cell
  add up to the weight on the databases where that cell is recorded.
-/

public section

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace Quantum

variable {Y : Type*} [Fintype Y]

/-! ## Projectors of one cell -/

section target

variable [DecidableEq Y]

/-- The projector of one cell onto the values in `T`; the empty cell is outside it. -/
@[expose]
def cellTargetProjector (T : Finset Y) : Matrix (Option Y) (Option Y) ℂ :=
  labelProjector (fun a : Option Y ↦ a.any fun y ↦ decide (y ∈ T)) true

/-- The target projector of one cell is an orthogonal projector. -/
theorem isStarProjection_cellTargetProjector (T : Finset Y) :
    IsStarProjection (cellTargetProjector T) :=
  isStarProjection_labelProjector _ _

/-- The target projector keeps the amplitudes of the values in `T` and clears the others. -/
theorem cellTargetProjector_mulVec (T : Finset Y) (v : Option Y → ℂ) :
    cellTargetProjector T *ᵥ v = fun a ↦ a.elim 0 fun y ↦ if y ∈ T then v (some y) else 0 := by
  ext a
  rcases a with _ | y <;> simp [cellTargetProjector, labelProjector, mulVec_diagonal]

/-- The complement of the target projector keeps the empty-cell amplitude and the amplitudes of
the values outside `T`, and clears the values in `T`. -/
theorem one_sub_cellTargetProjector_mulVec (T : Finset Y) (v : Option Y → ℂ) :
    (1 - cellTargetProjector T) *ᵥ v =
      fun a ↦ a.elim (v none) fun y ↦ if y ∈ T then 0 else v (some y) := by
  rw [cellTargetProjector, one_sub_labelProjector_bool]
  ext a
  rcases a with _ | y <;> simp [labelProjector, mulVec_diagonal]

end target

variable (Y) in
/-- The projector of one cell onto the uniform superposition `|φ₀⟩ = |Y|^(-1/2) ∑ y, |y⟩`. -/
@[expose]
noncomputable def cellUniformProjector : Matrix (Option Y) (Option Y) ℂ :=
  vecMulVec (cellUniform Y) (cellUniform Y)

/-! ## The invariant subspace -/

/-- The uniform superposition has real amplitudes. -/
theorem star_cellUniform : star (cellUniform Y) = cellUniform Y := by
  ext u
  rcases u with _ | y <;> simp [star_cellAmp]

/-- The component of a cell vector along `|φ₀⟩` is `|Y|^(-1/2)` times the sum of its values. -/
theorem cellUniform_dotProduct (v : Option Y → ℂ) :
    cellUniform Y ⬝ᵥ v = cellAmp Y * ∑ y, v (some y) := by
  simp [dotProduct, Fintype.sum_option, Finset.mul_sum]

/-- For nonempty `Y`, the amplitude `|Y|^(-1/2)` of the uniform superposition is nonzero. -/
theorem cellAmp_ne_zero [Nonempty Y] : cellAmp Y ≠ 0 := by
  rw [cellAmp]
  exact_mod_cast inv_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Fintype.card_pos))

/-- The uniform superposition is a unit vector. -/
theorem cellUniform_dotProduct_self [Nonempty Y] : cellUniform Y ⬝ᵥ cellUniform Y = 1 := by
  have hN : (Fintype.card Y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [cellUniform_dotProduct]
  simp only [cellUniform_some, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_left_comm, cellAmp_mul_self, mul_inv_cancel₀ hN]

/-- For nonempty `Y`, the projector onto `|φ₀⟩` is an orthogonal projector. -/
theorem isStarProjection_cellUniformProjector [Nonempty Y] :
    IsStarProjection (cellUniformProjector Y) where
  isIdempotentElem := by
    rw [IsIdempotentElem, cellUniformProjector, vecMulVec_mul_vecMulVec,
      cellUniform_dotProduct_self, one_smul]
  isSelfAdjoint := by
    rw [IsSelfAdjoint, star_eq_conjTranspose, cellUniformProjector, conjTranspose_vecMulVec,
      star_cellUniform]

/-- Projecting away `|φ₀⟩` leaves a cell vector whose values sum to zero. -/
theorem sum_one_sub_cellUniformProjector_mulVec_some [DecidableEq Y] [Nonempty Y]
    (x : Option Y → ℂ) :
    ∑ y, ((1 - cellUniformProjector Y) *ᵥ x) (some y) = 0 := by
  have h : cellUniform Y ⬝ᵥ ((1 - cellUniformProjector Y) *ᵥ x) = 0 := by
    rw [sub_mulVec, one_mulVec, cellUniformProjector, vecMulVec_mulVec, dotProduct_sub,
      op_smul_eq_smul, dotProduct_smul, cellUniform_dotProduct_self, smul_eq_mul,
      mul_one, sub_self]
  rw [cellUniform_dotProduct] at h
  exact (mul_eq_zero.mp h).resolve_left cellAmp_ne_zero

section phase

variable [DecidableEq Y] [AddCommGroup Y]

/-- A phase cell fixes the uniform superposition as a row vector. -/
theorem cellUniform_vecMul_phaseCell (χ : AddChar Y ℂ) :
    cellUniform Y ᵥ* phaseCell Y χ = cellUniform Y := by
  have hN : (Fintype.card Y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h₁ : cellUniform Y ᵥ* cellCompress Y = Pi.single none 1 := by
    ext u
    rcases u with _ | y
    · simp [Matrix.vecMul, dotProduct, Fintype.sum_option, cellAmp_mul_self, hN]
    · have e : (Fintype.card Y : ℂ) * (cellAmp Y * (Fintype.card Y : ℂ)⁻¹) = cellAmp Y := by
        field_simp
      simp [Matrix.vecMul, dotProduct, Fintype.sum_option, mul_sub, Finset.sum_sub_distrib, e]
  have h₂ : (Pi.single none 1 : Option Y → ℂ) ᵥ* cellCompress Y = cellUniform Y := by
    ext u
    rcases u with _ | y <;> simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  have h₃ : (Pi.single none 1 : Option Y → ℂ) ᵥ* diagonal (fun a ↦ χ (a.getD 0)) =
      Pi.single none 1 := by
    ext u
    rw [vecMul_diagonal]
    rcases u with _ | y <;> simp
  rw [phaseCell, ← vecMul_vecMul, ← vecMul_vecMul, h₁, h₃, h₂]

/-- **The invariant subspace.** A phase cell preserves the sum of the values of a cell vector,
which is `|Y|^(1/2)` times its component along `|φ₀⟩`. In particular it maps vectors with no
component along `|φ₀⟩` to vectors with no component along `|φ₀⟩`. -/
theorem sum_phaseCell_mulVec_some (χ : AddChar Y ℂ) (v : Option Y → ℂ) :
    ∑ y, (phaseCell Y χ *ᵥ v) (some y) = ∑ y, v (some y) := by
  have h := congrArg (· ⬝ᵥ v) (cellUniform_vecMul_phaseCell χ)
  simp only [← dotProduct_mulVec, cellUniform_dotProduct] at h
  exact mul_left_cancel₀ cellAmp_ne_zero h

/-! ## One query from outside the target into the target -/

/-- The part of a query with character `χ` that moves a cell from outside `T` into `T`:
`Π_T (S diag(χ) S) (1 - Π_T)`. -/
@[expose]
noncomputable def cellTargetTransition (T : Finset Y) (χ : AddChar Y ℂ) :
    Matrix (Option Y) (Option Y) ℂ :=
  cellTargetProjector T * phaseCell Y χ * (1 - cellTargetProjector T)

/-- The entry at a target value `y ∈ T` of the image of `v` under `Π_T (S diag(χ) S) (1 - Π_T)`,
for a nontrivial character `χ`. It is `χ y A + B`, where `A` and `B` do not depend on `y`: with
`s` the sum of the values of `v` outside `T` and `r` the same sum weighted by `χ`,
`A = |Y|^(-1/2) v(⊥) - s / |Y|` and `B = (s - r) / |Y|`. -/
theorem cellTargetTransition_mulVec_some {χ : AddChar Y ℂ} (hχ : χ ≠ 0) (T : Finset Y)
    (v : Option Y → ℂ) {y : Y} (hy : y ∈ T) :
    (cellTargetTransition T χ *ᵥ v) (some y) =
      χ y * (cellAmp Y * v none -
          (Fintype.card Y : ℂ)⁻¹ * ∑ z, (if z ∈ T then 0 else v (some z))) +
        (Fintype.card Y : ℂ)⁻¹ * (∑ z, (if z ∈ T then 0 else v (some z)) -
          ∑ z, (if z ∈ T then 0 else χ z * v (some z))) := by
  rw [cellTargetTransition, ← mulVec_mulVec, ← mulVec_mulVec, one_sub_cellTargetProjector_mulVec,
    cellTargetProjector_mulVec]
  simp only [Option.elim, ite_eq_left hy]
  rw [mulVec, dotProduct, Fintype.sum_option]
  simp only [phaseCell_some_none hχ, phaseCell_some_some hχ]
  have e : ∀ z, ((if y = z then χ y else 0) + (Fintype.card Y : ℂ)⁻¹ * (1 - χ y - χ z)) *
      (if z ∈ T then 0 else v (some z)) =
      (Fintype.card Y : ℂ)⁻¹ * (1 - χ y) * (if z ∈ T then 0 else v (some z)) -
        (Fintype.card Y : ℂ)⁻¹ * (if z ∈ T then 0 else χ z * v (some z)) := by
    intro z
    by_cases hz : z ∈ T
    · simp [hz]
    · have hyz : y ≠ z := fun h ↦ hz (h ▸ hy)
      simp only [hz, hyz, ite_false]
      ring
  rw [Finset.sum_congr rfl fun z _ ↦ e z, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  ring

/-- For the trivial character the query is the identity, so nothing moves into the target. -/
@[simp]
theorem cellTargetTransition_zero (T : Finset Y) :
    cellTargetTransition T (0 : AddChar Y ℂ) = 0 := by
  rw [cellTargetTransition, phaseCell_zero, Matrix.mul_one,
    (isStarProjection_cellTargetProjector T).mul_one_sub_self]

/-- The image of `v` under `Π_T (S diag(χ) S) (1 - Π_T)` vanishes outside the target. -/
theorem cellTargetTransition_mulVec_eq_zero (χ : AddChar Y ℂ) (T : Finset Y)
    (v : Option Y → ℂ) {a : Option Y} (ha : ∀ y ∈ T, a ≠ some y) :
    (cellTargetTransition T χ *ᵥ v) a = 0 := by
  rw [cellTargetTransition, Matrix.mul_assoc, ← mulVec_mulVec, cellTargetProjector_mulVec]
  rcases a with _ | y
  · rfl
  · simp only [Option.elim]
    rw [ite_eq_right fun hy ↦ ha y hy rfl]

/-- **One query moves little amplitude into a target set.** Let `χ` be a character,
`T` a set of values with `ε = |T| / |Y|`, and `v` a cell vector with no component along the
uniform superposition: its values sum to zero. Then

`‖Π_T (S diag(χ) S) (1 - Π_T) v‖² ≤ (√2 + 2√ε)² ε ‖v‖²`.

For the trivial character the left side vanishes (`Quantum.cellTargetTransition_zero`). -/
theorem sum_norm_cellTargetTransition_mulVec_sq_le (χ : AddChar Y ℂ)
    (T : Finset Y) {v : Option Y → ℂ} (hv : ∑ y, v (some y) = 0) :
    ∑ a, ‖(cellTargetTransition T χ *ᵥ v) a‖ ^ 2 ≤
      (√2 + 2 * √((T.card : ℝ) / Fintype.card Y)) ^ 2 *
        ((T.card : ℝ) / Fintype.card Y) * ∑ a, ‖v a‖ ^ 2 := by
  by_cases hχ0 : χ = 0
  · subst hχ0
    simp only [cellTargetTransition_zero, Matrix.zero_mulVec, Pi.zero_apply, norm_zero,
      zero_pow two_ne_zero, Finset.sum_const_zero]
    positivity
  have hχ : χ ≠ 0 := hχ0
  set K := cellTargetTransition T χ
  set N : ℝ := (Fintype.card Y : ℝ) with hNdef
  set t : ℝ := (T.card : ℝ) with htdef
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set n := √N with hndef
  set k := √t with hkdef
  have hn : 0 < n := Real.sqrt_pos.mpr hN
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hnn : n ^ 2 = N := Real.sq_sqrt hN.le
  have hkk : k ^ 2 = t := Real.sq_sqrt (Nat.cast_nonneg _)
  set α := ‖v none‖ with hαdef
  set S2 := ∑ y, ‖v (some y)‖ ^ 2 with hS2def
  have hS2 : 0 ≤ S2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set q := √S2 with hqdef
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hqq : q ^ 2 = S2 := Real.sq_sqrt hS2
  have hα : 0 ≤ α := norm_nonneg _
  -- The sums of the values outside `T`.
  set s := ∑ z, (if z ∈ T then 0 else v (some z)) with hsdef
  set r := ∑ z, (if z ∈ T then 0 else χ z * v (some z)) with hrdef
  have hs : ‖s‖ ≤ k * q := by
    have hsT : s = -∑ z ∈ T, v (some z) := by
      have h := Finset.sum_add_distrib (s := Finset.univ)
        (f := fun z ↦ if z ∈ T then v (some z) else 0)
        (g := fun z ↦ if z ∈ T then 0 else v (some z))
      have e : ∀ z, ((if z ∈ T then v (some z) else 0) + if z ∈ T then 0 else v (some z)) =
          v (some z) := fun z ↦ by split_ifs <;> simp
      simp only [e, hv, Finset.sum_ite_mem, Finset.univ_inter] at h
      rw [hsdef]
      linear_combination -h
    rw [hsT, norm_neg]
    refine (norm_sum_le _ _).trans ?_
    have hcs := sq_sum_le_card_mul_sum_sq (s := T) (f := fun z ↦ ‖v (some z)‖)
    have hsub : ∑ z ∈ T, ‖v (some z)‖ ^ 2 ≤ S2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    have hle : (∑ z ∈ T, ‖v (some z)‖) ^ 2 ≤ (k * q) ^ 2 := by
      rw [mul_pow, hkk, hqq]
      exact hcs.trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _))
    exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (mul_nonneg hk hq) two_ne_zero).mp hle
  have hr : ‖r‖ ≤ n * q := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ z, ‖(if z ∈ T then 0 else χ z * v (some z))‖ ≤ ‖v (some z)‖ := fun z ↦ by
      split_ifs
      · rw [norm_zero]
        exact norm_nonneg _
      · rw [norm_mul, AddChar.norm_apply, one_mul]
    refine (Finset.sum_le_sum fun z _ ↦ hpt z).trans ?_
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun z ↦ ‖v (some z)‖)
    have hle : (∑ z, ‖v (some z)‖) ^ 2 ≤ (n * q) ^ 2 := by
      rw [mul_pow, hnn, hqq]
      simpa [Finset.card_univ] using hcs
    exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (mul_nonneg hn.le hq) two_ne_zero).mp hle
  -- The entry bound.
  set C := (α + q + 2 * (k / n) * q) / n with hCdef
  have hamp : ‖cellAmp Y‖ = n⁻¹ := by
    rw [cellAmp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le)]
  have hinv : ‖(Fintype.card Y : ℂ)⁻¹‖ = (n ^ 2)⁻¹ := by
    rw [norm_inv, Complex.norm_natCast, hnn]
  have hentry : ∀ y ∈ T, ‖(K *ᵥ v) (some y)‖ ≤ C := by
    intro y hy
    rw [cellTargetTransition_mulVec_some hχ T v hy]
    have h₁ : ‖χ y * (cellAmp Y * v none - (Fintype.card Y : ℂ)⁻¹ * s)‖ ≤
        α / n + k * q / n ^ 2 := by
      rw [norm_mul, AddChar.norm_apply, one_mul]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, hamp, hinv]
      have := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (sq_nonneg n))
      rw [div_eq_inv_mul, div_eq_inv_mul]
      linarith
    have h₂ : ‖(Fintype.card Y : ℂ)⁻¹ * (s - r)‖ ≤ (k * q + n * q) / n ^ 2 := by
      rw [norm_mul, hinv, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hs hr))
        (inv_nonneg.mpr (sq_nonneg n))
    refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
    rw [hCdef]
    field_simp
    ring
  -- Sum over the target.
  have hsum : ∑ a, ‖(K *ᵥ v) a‖ ^ 2 = ∑ y ∈ T, ‖(K *ᵥ v) (some y)‖ ^ 2 := by
    rw [Fintype.sum_option, cellTargetTransition_mulVec_eq_zero χ T v
      (fun y _ ↦ (Option.some_ne_none y).symm), norm_zero,
      zero_pow two_ne_zero, zero_add]
    refine (Finset.sum_subset (Finset.subset_univ T) fun y _ hy ↦ ?_).symm
    rw [cellTargetTransition_mulVec_eq_zero χ T v (fun y' hy' h ↦ by
      obtain rfl := Option.some.inj h
      exact hy hy'),
      norm_zero, zero_pow two_ne_zero]
  have hC : 0 ≤ C := by rw [hCdef]; positivity
  have hQ : α + q + 2 * (k / n) * q ≤ (√2 + 2 * (k / n)) * √(α ^ 2 + q ^ 2) := by
    have hQ0 : 0 ≤ √(α ^ 2 + q ^ 2) := Real.sqrt_nonneg _
    have hQQ : √(α ^ 2 + q ^ 2) ^ 2 = α ^ 2 + q ^ 2 := Real.sq_sqrt (by positivity)
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h20 : 0 ≤ √2 := Real.sqrt_nonneg _
    have hq' : q ≤ √(α ^ 2 + q ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    have hαq : α + q ≤ √2 * √(α ^ 2 + q ^ 2) := by
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
      rw [mul_pow, h2, hQQ]
      nlinarith [sq_nonneg (α - q)]
    have hkn : 0 ≤ k / n := div_nonneg hk hn.le
    nlinarith
  have hvsum : ∑ a, ‖v a‖ ^ 2 = α ^ 2 + q ^ 2 := by
    rw [Fintype.sum_option, hqq]
  have hε : √(t / N) = k / n := Real.sqrt_div' _ hN.le
  have htN : t / N = (k / n) ^ 2 := by rw [div_pow, hkk, hnn]
  rw [hsum, hvsum, hε, htN]
  calc ∑ y ∈ T, ‖(K *ᵥ v) (some y)‖ ^ 2 ≤ ∑ _y ∈ T, C ^ 2 :=
        Finset.sum_le_sum fun y hy ↦ pow_le_pow_left₀ (norm_nonneg _) (hentry y hy) 2
    _ = k ^ 2 * C ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, ← htdef, hkk]
    _ = (k / n) ^ 2 * (α + q + 2 * (k / n) * q) ^ 2 := by
        rw [hCdef]
        field_simp
    _ ≤ (k / n) ^ 2 * ((√2 + 2 * (k / n)) * √(α ^ 2 + q ^ 2)) ^ 2 := by
        gcongr
    _ = _ := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring

/-- **One query moves little amplitude into a target set**, as an operator norm: after
projecting away `|φ₀⟩`, the operator `Π_T (S diag(χ) S) (1 - Π_T)` has norm at most
`(√2 + 2√ε) √ε`, with `ε = |T| / |Y|`. -/
theorem l2_opNorm_cellTargetTransition_mul_one_sub_le (χ : AddChar Y ℂ) (T : Finset Y) :
    ‖cellTargetTransition T χ * (1 - cellUniformProjector Y)‖ ≤
      (√2 + 2 * √((T.card : ℝ) / Fintype.card Y)) * √((T.card : ℝ) / Fintype.card Y) := by
  refine l2_opNorm_le_of_sum_norm_mulVec_sq_le (by positivity) fun x ↦ ?_
  rw [← mulVec_mulVec]
  refine (sum_norm_cellTargetTransition_mulVec_sq_le χ T
    (sum_one_sub_cellUniformProjector_mulVec_some x)).trans ?_
  rw [mul_pow (√2 + _), Real.sq_sqrt (by positivity)]
  have hP := isStarProjection_cellUniformProjector (Y := Y)
  have hn : ‖1 - cellUniformProjector Y‖ ≤ 1 := hP.one_sub.norm_le
  have hx := sum_norm_mulVec_sq_le (1 - cellUniformProjector Y) x
  have hsq : ‖1 - cellUniformProjector Y‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (1 - cellUniformProjector Y)]
  have hx' : ∑ a, ‖((1 - cellUniformProjector Y) *ᵥ x) a‖ ^ 2 ≤ ∑ a, ‖x a‖ ^ 2 :=
    hx.trans (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsq)
  gcongr

/-- **One query moves little weight into a target set**, in trace form: for a positive
semidefinite `ρ` supported on the vectors with no component along `|φ₀⟩`, that is
`ρ |φ₀⟩⟨φ₀| = 0`, and `ε = |T| / |Y|`,

`re tr (K ρ Kᴴ) ≤ (√2 + 2√ε)² ε re tr ρ`, with `K = Π_T (S diag(χ) S) (1 - Π_T)`. -/
theorem re_trace_conj_cellTargetTransition_le (χ : AddChar Y ℂ) (T : Finset Y)
    {ρ : Matrix (Option Y) (Option Y) ℂ} (hρ : ρ.PosSemidef)
    (hV : ρ * cellUniformProjector Y = 0) :
    (MatrixMap.conj (cellTargetTransition T χ) ρ).trace.re ≤
      (√2 + 2 * √((T.card : ℝ) / Fintype.card Y)) ^ 2 * ((T.card : ℝ) / Fintype.card Y) *
        ρ.trace.re := by
  set K := cellTargetTransition T χ
  have hP := isStarProjection_cellUniformProjector (Y := Y)
  have hPs : (cellUniformProjector Y)ᴴ = cellUniformProjector Y := hP.isSelfAdjoint.star_eq
  have hρ₁ : ρ * (1 - cellUniformProjector Y) = ρ := by
    rw [Matrix.mul_sub, Matrix.mul_one, hV, sub_zero]
  have hS : (1 - cellUniformProjector Y)ᴴ = 1 - cellUniformProjector Y := by
    rw [conjTranspose_sub, conjTranspose_one, hPs]
  have hρ₂ : (1 - cellUniformProjector Y) * ρ = ρ := by
    have := congrArg conjTranspose hρ₁
    rwa [conjTranspose_mul, hρ.isHermitian.eq, hS] at this
  have hconj : MatrixMap.conj K ρ = MatrixMap.conj (K * (1 - cellUniformProjector Y)) ρ := by
    rw [MatrixMap.conj_apply, MatrixMap.conj_apply, conjTranspose_mul K, hS,
      show K * (1 - cellUniformProjector Y) * ρ * ((1 - cellUniformProjector Y) * Kᴴ) =
        K * ((1 - cellUniformProjector Y) * ρ * (1 - cellUniformProjector Y)) * Kᴴ by
          simp only [Matrix.mul_assoc], hρ₂, hρ₁]
  rw [hconj]
  refine (MatrixMap.re_trace_conj_le _ hρ).trans ?_
  have hn := l2_opNorm_cellTargetTransition_mul_one_sub_le χ T
  have h0 := hρ.trace_re_nonneg
  refine mul_le_mul_of_nonneg_right ?_ h0
  calc ‖K * (1 - cellUniformProjector Y)‖ ^ 2
      ≤ ((√2 + 2 * √((T.card : ℝ) / Fintype.card Y)) * √((T.card : ℝ) / Fintype.card Y)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]

end phase

/-! ## The invariant subspace of the phase oracle -/

section phaseOracle

variable {X : Type*} [Fintype X] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

/-- A phase query `|x, χ⟩` acts on the cell `x` of the database by `Quantum.phaseCell Y χ`: the
amplitude of the image at `D'` sums the amplitudes at the databases that differ from `D'` at most
in the cell `x`. -/
theorem phaseOracle_mulVec_apply (ψ : (X × AddChar Y ℂ) × Database X Y → ℂ) (x : X)
    (χ : AddChar Y ℂ) (D' : Database X Y) :
    (phaseOracle X Y *ᵥ ψ) ((x, χ), D') =
      ∑ a, phaseCell Y χ (D' x) a * ψ ((x, χ), Function.update D' x a) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single (x, χ)]
  · have key : ∀ D : Database X Y,
        phaseOracle X Y ((x, χ), D') ((x, χ), D) * ψ ((x, χ), D) =
          ∑ a, if D = Function.update D' x a then phaseCell Y χ (D' x) a * ψ ((x, χ), D)
            else 0 := by
      intro D
      rw [phaseOracle_apply]
      simp only [true_and]
      by_cases h : ∀ j ≠ x, D' j = D j
      · have hD : D = Function.update D' x (D x) := by
          funext j
          by_cases hj : j = x
          · subst hj
            simp
          · rw [Function.update_of_ne hj, h j hj]
        rw [ite_eq_left h, Finset.sum_eq_single (D x)]
        · rw [ite_eq_left hD]
        · intro a _ ha
          refine ite_eq_right fun hDa ↦ (ha ?_).elim
          rw [hDa, Function.update_self]
        · simp
      · rw [ite_eq_right h, zero_mul]
        refine (Finset.sum_eq_zero fun a _ ↦ ite_eq_right fun hDa ↦ (h ?_).elim).symm
        intro j hj
        rw [hDa, Function.update_of_ne hj]
    rw [Finset.sum_congr rfl fun D _ ↦ key D, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_ite_eq']
    simp
  · rintro ⟨x₀, χ₀⟩ _ hb
    refine Finset.sum_eq_zero fun D _ ↦ ?_
    rw [phaseOracle_apply, ite_eq_right fun h ↦ hb h.1.symm, zero_mul]
  · simp

/-- **The phase oracle preserves the invariant subspace of every cell.** If a state has no
component along `|φ₀⟩` in the cell `x₀`, for every query register and every content of the other
cells, then neither has its image under the phase oracle. The queried cell keeps this property by
`Quantum.sum_phaseCell_mulVec_some`; a cell other than the queried one is not touched. -/
theorem sum_phaseOracle_mulVec_update_some {ψ : (X × AddChar Y ℂ) × Database X Y → ℂ} (x₀ : X)
    (hψ : ∀ q D, ∑ y, ψ (q, Function.update D x₀ (some y)) = 0)
    (q : X × AddChar Y ℂ) (D : Database X Y) :
    ∑ y, (phaseOracle X Y *ᵥ ψ) (q, Function.update D x₀ (some y)) = 0 := by
  obtain ⟨x, χ⟩ := q
  simp_rw [phaseOracle_mulVec_apply]
  by_cases hx : x = x₀
  · subst hx
    simp only [Function.update_self, Function.update_idem]
    have h := sum_phaseCell_mulVec_some χ (fun a ↦ ψ ((x, χ), Function.update D x a))
    rw [hψ (x, χ) D] at h
    exact h
  · simp only [Function.update_of_ne hx]
    simp_rw [Function.update_comm (Ne.symm hx)]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [← Finset.mul_sum, hψ (x, χ) (Function.update D x a), mul_zero]

end phaseOracle

/-! ## Target sets partition the recorded cells -/

section partition

variable {X : Type*} [Fintype X] [DecidableEq Y]

omit [Fintype Y] in
/-- **Partition of the recorded cells.** For a labelling `f` of the values, the projectors onto
the databases whose cell `x` holds a value of label `k` add up to the projector onto the databases
whose cell `x` is nonempty. -/
theorem sum_labelProjector_map_apply {κ : Type*} [Fintype κ] [DecidableEq κ] (x : X)
    (f : Y → κ) :
    ∑ k, (labelProjector (fun D : Database X Y ↦ (D x).map f) (some k) :
        Matrix (Database X Y) (Database X Y) ℂ) =
      labelProjector (fun D : Database X Y ↦ (D x).isSome) true := by
  ext D D'
  simp only [Matrix.sum_apply, labelProjector, diagonal_apply]
  by_cases h : D = D'
  · subst h
    rcases Option.eq_none_or_eq_some (D x) with hD | ⟨y, hD⟩ <;> simp [hD]
  · simp [h]

/-- **The stumble identity.** The weights of a state on the databases whose cell `x` holds a
value of label `k` add up, over `k`, to its weight on the databases whose cell `x` is nonempty.
Averaged over a uniform label `k`, the weight of a state that does not depend on `k` on the label
`k` is therefore the recorded weight of the cell divided by the number of labels. -/
theorem sum_trace_labelProjector_map_mul [DecidableEq X] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (x : X) (f : Y → κ) (ρ : Matrix (Database X Y) (Database X Y) ℂ) :
    ∑ k, Matrix.trace (labelProjector (fun D : Database X Y ↦ (D x).map f) (some k) * ρ) =
      Matrix.trace ((labelProjector (fun D : Database X Y ↦ (D x).isSome) true :
        Matrix (Database X Y) (Database X Y) ℂ) * ρ) := by
  rw [← sum_labelProjector_map_apply x f, Finset.sum_mul, Matrix.trace_sum]

end partition

end Quantum
