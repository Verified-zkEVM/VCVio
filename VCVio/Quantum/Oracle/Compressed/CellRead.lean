/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import QuantumFoundations.MatrixMap.OpNorm
public import VCVio.Quantum.Oracle.Compressed.CommutatorSharp
public import VCVio.Quantum.Oracle.Compressed.LocalPotential
public import VCVio.Quantum.Oracle.Compressed.Size

/-!
# Classical reads and weighted phase queries on one compressed cell

This file bounds the drift of a bounded weight on the contents of a single compressed-oracle
cell, over a finite abelian answer group `Y` with `N = |Y|`.

* `Matrix.sum_norm_mulVec_sq_eq_of_conjTranspose_mul_self`: an isometry preserves the sum of
  squared coordinates. The one-cell compression, the phase cells and the query Fourier transform
  are instances.
* **Classical reads.** `readBranch fallback y v` is the cell vector after decompressing `v`,
  keeping the answer `y` (the empty content reads as `fallback`) and recompressing.
  `compressedOracle_readBranch` identifies it with a matrix element of the compressed oracle,
  and `readMass` is the squared post-read mass on a set of answers (`readMass_eq`,
  `readMass_univ`, `readMass_empty`).
* **Read drift.** `weighted_read_drift`: for a weight `w : Y → [0, 1]`, the expected weight of
  the classical answer is the uniform mean `μ` of `w` times the incoming mass, plus a coherence
  term `2 √(Var w · |ψ_⊥|²) √m` and the occupied mass `m` of the cell.
* **Weighted phase queries.** `phaseCell_weighted_le`: for a nonnegative weight on filled
  contents, a response-character block raises the square root of the weighted filled mass by at
  most `√(6 · 𝔼 w · ‖ψ‖²)`.
-/

public section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- An isometry `U`, with `Uᴴ U = 1`, preserves the sum of the squared coordinates. -/
theorem sum_norm_mulVec_sq_eq_of_conjTranspose_mul_self {U : Matrix m n 𝕜} (hU : Uᴴ * U = 1)
    (v : n → 𝕜) : ∑ i, ‖(U *ᵥ v) i‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 := by
  have h : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec]
  have hl : ((∑ i, ‖(U *ᵥ v) i‖ ^ 2 : ℝ) : 𝕜) = star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) := by
    simp [dotProduct, RCLike.conj_mul]
  have hr : ((∑ j, ‖v j‖ ^ 2 : ℝ) : 𝕜) = star v ⬝ᵥ v := by
    simp [dotProduct, RCLike.conj_mul]
  exact_mod_cast hl.trans (h.trans hr.symm)

end Matrix

namespace Quantum

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-! ## Classical reads -/

/-- The cell vector remaining after a classical answer to the ordinary shared-table read.
The fallback specifies the value read in the empty sector of the uncompressed table. -/
@[expose]
noncomputable def readBranch (fallback y : Y) (v : Option Y → ℂ) : Option Y → ℂ :=
  cellCompress Y *ᵥ fun u => if u.getD fallback = y then (cellCompress Y *ᵥ v) u else 0

/-- A selected answer's post-state gives precisely the ordinary compressed oracle's matrix
element. The joint amplitude includes recompression of the queried cell. -/
theorem compressedOracle_readBranch {X : Type} [Fintype X] [DecidableEq X] [AddCommGroup Y]
    (a : X) (y : Y) (D D' : Database X Y) :
    compressedOracle X Y ((a, y), D') ((a, 0), D) =
      if D' = Function.update D a (D' a) then
        readBranch 0 y (Pi.single (D a) 1) (D' a) else 0 := by
  classical
  by_cases he : D' = Function.update D a (D' a)
  · rw [ite_eq_left he]
    have h := congrFun (compressedOracle_mulVec_single a (0 : Y) D) ((a, y), D')
    rw [mulVec_single_one, Matrix.col_apply] at h
    rw [h]
    have hu (u : Option Y) : Function.update D a u = D' ↔ u = D' a := by
      conv_lhs => rhs; rw [he]
      exact (Function.update_injective D a).eq_iff
    have hu' (u : Option Y) : D' = Function.update D a u ↔ D' a = u :=
      eq_comm.trans ((hu u).trans eq_comm)
    simp only [readBranch, Matrix.mulVec_single_one, Matrix.col_apply]
    change _ = ∑ u, cellCompress Y (D' a) u *
      (if u.getD 0 = y then cellCompress Y u (D a) else 0)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, Prod.mk.injEq, true_and,
      zero_add, hu', smul_eq_mul, mul_ite, mul_one, mul_zero]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hy : u.getD 0 = y
    · simp only [hy, true_and, ite_true, Finset.sum_ite_eq, Finset.mem_univ]
    · simp [Ne.symm hy, hy]
  · rw [ite_eq_right he]
    exact not_ne_iff.mp fun h => he (eq_update_of_compressedOracle_apply_ne_zero h)

/-- Total squared norm of the post-read states over a set `s` of accepted answers. Distinct
answers give orthogonal post-read states, so the masses add over `s`. -/
@[expose]
noncomputable def readMass (fallback : Y) (s : Finset Y) (v : Option Y → ℂ) : ℝ :=
  ∑ y ∈ s, ∑ u, ‖readBranch fallback y v u‖ ^ 2

/-- The read mass of one answer is the mass of its post-read state. -/
theorem readMass_singleton (fallback : Y) (y : Y) (v : Option Y → ℂ) :
    readMass fallback {y} v = ∑ u, ‖readBranch fallback y v u‖ ^ 2 := by
  rw [readMass, Finset.sum_singleton]

section nonempty

variable [Nonempty Y]

/-- The read mass is the squared decompressed mass on the contents whose read answer lies in
the accepted set. -/
theorem readMass_eq (fallback : Y) (s : Finset Y) (v : Option Y → ℂ) :
    readMass fallback s v =
      ∑ u, if u.getD fallback ∈ s then ‖(cellCompress Y *ᵥ v) u‖ ^ 2 else 0 := by
  have unit : (cellCompress Y)ᴴ * cellCompress Y = 1 := by
    rw [conjTranspose_cellCompress, cellCompress_mul_self]
  unfold readMass readBranch
  simp_rw [sum_norm_mulVec_sq_eq_of_conjTranspose_mul_self unit]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : u.getD fallback ∈ s <;> simp [apply_ite, eq_comm, h]

/-- The entire classical read preserves the incoming probability mass. -/
theorem readMass_univ (fallback : Y) (v : Option Y → ℂ) :
    readMass fallback Finset.univ v = ∑ u, ‖v u‖ ^ 2 := by
  simpa only [readMass_eq, Finset.mem_univ, ite_true] using
    sum_norm_mulVec_sq_eq_of_conjTranspose_mul_self
      (by rw [conjTranspose_cellCompress, cellCompress_mul_self]) v

/-- Exact charge on an entirely empty cell, for any accepted set of answers. -/
theorem readMass_empty (fallback : Y) (s : Finset Y) (z : ℂ) :
    readMass fallback s (Pi.single none z) =
      (s.card : ℝ) / Fintype.card Y * ‖z‖ ^ 2 := by
  have hN : ‖cellAmp Y‖ ^ 2 = (Fintype.card Y : ℝ)⁻¹ := by
    rw [sq, ← norm_mul, cellAmp_mul_self, norm_inv, Complex.norm_natCast]
  rw [readMass_eq, Fintype.sum_option]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_pow, hN, div_eq_mul_inv, mul_assoc]

/-! ## Drift of a bounded weight under a classical read -/

private theorem weighted_read (fallback : Y) (w : Y → ℝ) (ψ : Option Y → ℂ) :
    ∑ y, w y * readMass fallback {y} ψ =
      ∑ u, w (u.getD fallback) * ‖(cellCompress Y *ᵥ ψ) u‖ ^ 2 := by
  simp only [readMass_eq, Finset.mul_sum, Finset.mem_singleton]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp [mul_ite, Finset.sum_ite_eq]

private theorem weighted_empty (fallback : Y) (w : Y → ℝ) (z : ℂ) :
    ∑ u, w (u.getD fallback) * ‖(cellCompress Y *ᵥ Pi.single none z) u‖ ^ 2 =
      (𝔼 y, w y) * ‖z‖ ^ 2 := by
  rw [← weighted_read]
  simp only [readMass_empty, Finset.card_singleton, Nat.cast_one, Fintype.expect_eq_sum_div_card,
    div_eq_mul_inv, ← Finset.sum_mul]
  ring

private theorem centered_cross (a b : ℂ) (w : ℝ) (hw : |w| ≤ 1) :
    w * ‖a + b‖ ^ 2 ≤ w * ‖a‖ ^ 2 + 2 * (|w| * ‖a‖) * ‖b‖ + ‖b‖ ^ 2 := by
  have plus := norm_add_le a b
  have minus : ‖a‖ - ‖b‖ ≤ ‖a + b‖ := by
    have := norm_sub_le (a + b) b
    simpa using (sub_le_iff_le_add.mpr this)
  have mixed : 2 * ‖a‖ * ‖b‖ ≥ ‖a‖ ^ 2 - ‖a + b‖ ^ 2 := by
    by_cases h : ‖b‖ ≤ ‖a‖
    · nlinarith [pow_le_pow_left₀ (sub_nonneg.mpr h) minus 2, sq_nonneg ‖b‖]
    · nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) (norm_nonneg a),
        sq_nonneg ‖a + b‖, mul_nonneg (norm_nonneg a) (norm_nonneg b)]
  rcases le_total 0 w with h | h
  · rw [abs_of_nonneg h] at *
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) plus 2) h,
      mul_le_mul_of_nonneg_right hw (sq_nonneg ‖b‖)]
  · rw [abs_of_nonpos h]
    nlinarith [mul_le_mul_of_nonpos_left mixed h, sq_nonneg ‖b‖]

/-- Drift of a bounded weight in a classical read. The empty-sector term is the uniform answer
mean. Coherence with occupied contents costs at most twice the product of the uniform standard
deviation, the empty amplitude and the occupied norm. -/
theorem weighted_read_drift (fallback : Y) (w : Y → ℝ)
    (hw : ∀ y, w y ∈ Set.Icc 0 1) (ψ : Option Y → ℂ) :
    let μ := 𝔼 y, w y
    let occupied := ∑ y, ‖ψ (some y)‖ ^ 2
    ∑ y, w y * readMass fallback {y} ψ ≤
      μ * (∑ u, ‖ψ u‖ ^ 2) +
        2 * Real.sqrt ((𝔼 y, (w y - μ) ^ 2) * ‖ψ none‖ ^ 2) * Real.sqrt occupied + occupied := by
  classical
  intro μ occupied
  have unit : (cellCompress Y)ᴴ * cellCompress Y = 1 := by
    rw [conjTranspose_cellCompress, cellCompress_mul_self]
  let a : Option Y → ℂ := Pi.single none (ψ none)
  let b : Option Y → ℂ := fun u => u.elim 0 (fun y => ψ (some y))
  let A := cellCompress Y *ᵥ a
  let C := cellCompress Y *ᵥ b
  let g (u : Option Y) := w (u.getD fallback) - μ
  have hab : ψ = a + b := by ext i; cases i <;> simp [a, b]
  have normC : ∑ u, ‖C u‖ ^ 2 = occupied := by
    rw [show C = cellCompress Y *ᵥ b from rfl,
      sum_norm_mulVec_sq_eq_of_conjTranspose_mul_self unit, Fintype.sum_option]
    simp [occupied, b]
  have hμ : μ ∈ Set.Icc 0 1 :=
    ⟨Finset.expect_nonneg (fun y _ => (hw y).1),
      Finset.expect_le Finset.univ_nonempty (fun y _ => (hw y).2)⟩
  have hg (u) : |g u| ≤ 1 := abs_le.mpr
    ⟨by dsimp [g]; linarith [(hw (u.getD fallback)).1, hμ.2],
      by dsimp [g]; linarith [(hw (u.getD fallback)).2, hμ.1]⟩
  have zeroMean : (𝔼 y, (w y - μ)) = 0 := by
    rw [Finset.expect_sub_distrib, Fintype.expect_const, sub_self]
  have empty : ∑ u, g u * ‖A u‖ ^ 2 = 0 := by
    rw [show (∑ u, g u * ‖A u‖ ^ 2) = _ from weighted_empty fallback (fun y => w y - μ) (ψ none),
      zeroMean, zero_mul]
  have varEq : ∑ u, (|g u| * ‖A u‖) ^ 2 = (𝔼 y, (w y - μ) ^ 2) * ‖ψ none‖ ^ 2 := by
    simp only [mul_pow, sq_abs]
    exact weighted_empty fallback (fun y => (w y - μ) ^ 2) (ψ none)
  have cross := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun u => |g u| * ‖A u‖) (fun u => ‖C u‖)
  rw [varEq, normC] at cross
  have drift := Finset.sum_le_sum (s := Finset.univ)
    (fun u _ => centered_cross (A u) (C u) (g u) (hg u))
  simp only [Finset.sum_add_distrib, empty, zero_add, normC] at drift
  have factor (u) : 2 * (|g u| * ‖A u‖) * ‖C u‖ = 2 * (|g u| * ‖A u‖ * ‖C u‖) := by ring
  simp_rw [factor] at drift
  rw [← Finset.mul_sum] at drift
  have split (u : Option Y) :
      w (u.getD fallback) * ‖(cellCompress Y *ᵥ ψ) u‖ ^ 2 =
        μ * ‖(cellCompress Y *ᵥ ψ) u‖ ^ 2 + g u * ‖A u + C u‖ ^ 2 := by
    rw [hab, mulVec_add, Pi.add_apply]
    dsimp only [A, C, g]
    ring
  rw [weighted_read, Finset.sum_congr rfl (fun u _ => split u), Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_norm_mulVec_sq_eq_of_conjTranspose_mul_self unit]
  linarith

end nonempty

/-! ## Weighted phase queries -/

section phase

variable [AddCommGroup Y]

private theorem row_error (χ : AddChar Y ℂ) (ψ : Option Y → ℂ) (y : Y) :
    ‖(phaseCell Y χ *ᵥ ψ) (some y) - χ y * ψ (some y)‖ ^ 2 ≤
      (6 / Fintype.card Y) * ∑ u, ‖ψ u‖ ^ 2 := by
  classical
  let r (u : Option Y) := phaseCell Y χ (some y) u - if u = some y then χ y else 0
  have hr : ∑ u, ‖r u‖ ^ 2 ≤ 6 / Fintype.card Y := by
    by_cases hχ : χ = 0
    · have hzero (u : Option Y) : r u = 0 := by
        by_cases h : u = some y
        · subst h; simp [r, hχ]
        · simp [r, hχ, h, one_apply_ne (Ne.symm h)]
      simp only [hzero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero]
      positivity
    · exact sum_norm_phaseCell_sub_sq_le hχ y
  have hd : (phaseCell Y χ *ᵥ ψ) (some y) - χ y * ψ (some y) = ∑ u, r u * ψ u := by
    simp [r, sub_mul, Finset.sum_sub_distrib, ite_mul, Matrix.mulVec, dotProduct]
  rw [hd]
  have ht := norm_sum_le Finset.univ (fun u => r u * ψ u)
  simp only [norm_mul] at ht
  exact ((pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)).trans
    (mul_le_mul_of_nonneg_right hr (by positivity))

/-- For a coherent query in a fixed address and response-character fibre, the increase in
the weighted filled norm costs at most the square root of six times the mean weight, times the
norm of the entire incoming fibre. -/
theorem phaseCell_weighted_le (χ : AddChar Y ℂ) (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y)
    (ψ : Option Y → ℂ) :
    Real.sqrt (∑ y, w y * ‖(phaseCell Y χ *ᵥ ψ) (some y)‖ ^ 2) ≤
      Real.sqrt (∑ y, w y * ‖ψ (some y)‖ ^ 2) +
        Real.sqrt (6 * (𝔼 y, w y) * ∑ u, ‖ψ u‖ ^ 2) := by
  let out (y : Y) := (phaseCell Y χ *ᵥ ψ) (some y)
  let ref (y : Y) := χ y * ψ (some y)
  let scale (v : Y → ℂ) : EuclideanSpace ℂ Y := WithLp.toLp 2 fun y => (√(w y) : ℂ) * v y
  have normScale (v : Y → ℂ) : ‖scale v‖ = √(∑ y, w y * ‖v y‖ ^ 2) := by
    simp [scale, EuclideanSpace.norm_eq, mul_pow, Real.sq_sqrt (hw _)]
  have hdecomp : scale out = scale ref + scale (out - ref) := by
    ext y
    change _ * out y = _ * ref y + _ * (out y - ref y)
    ring
  have herror : ∑ y, w y * ‖out y - ref y‖ ^ 2 ≤
      6 * (𝔼 y, w y) * ∑ u, ‖ψ u‖ ^ 2 := by
    calc
      _ ≤ ∑ y, w y * ((6 / Fintype.card Y) * ∑ u, ‖ψ u‖ ^ 2) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (row_error χ ψ y) (hw y)
      _ = _ := by rw [← Finset.sum_mul, Fintype.expect_eq_sum_div_card]; ring
  change √(∑ y, w y * ‖out y‖ ^ 2) ≤ _
  rw [← normScale, hdecomp]
  apply (norm_add_le ..).trans
  simp only [normScale, ref, norm_mul, AddChar.norm_apply, one_mul, Pi.sub_apply]
  exact add_le_add le_rfl (Real.sqrt_le_sqrt herror)

end phase

end Quantum
