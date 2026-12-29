/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The allowed-answer embedding of one cell

A cell of a random table holds an answer `a ∈ Y`. Uniform over all answers it is the unit vector
`u`; uniform over an allowed set `A ⊆ Y` it is the unit vector `e`, and `⟪u, e⟫ = √(|A| / |Y|)`.
The allowed-answer embedding sends `e` to `u` and fixes the vectors of the allowed span orthogonal
to `e`:

`embed e u v = v + ⟪v, e⟫ • (u - e)`.

This file collects the inner-product facts about this embedding and the plane geometry of the
hybrid argument that uses it. The matrix version on a product of cells, and its use against a
routed table oracle, is in `VCVio.Quantum.Oracle.Compressed.AllowedTable`.

## Main results

* `AllowedCell.embed_start`, `AllowedCell.embed_norm_sq`: the embedding sends `e` to `u` and is
  isometric on the vectors whose overlap with `u` factors through `e`.
* `AllowedCell.two_coefficients` (real) and `AllowedCell.two_projections` (over `ℝ` or `ℂ`):
  two nearly orthogonal directions carry at most `1 + t` times the squared norm.
* `AllowedCell.query_sq`: a self-adjoint isometry `U` commutes with the embedding up to squared
  error `4 (1 - ⟪u, e⟫) (1 + t)`, where `t` bounds `|⟪e, U e⟫|`.
* `AllowedCell.density_correction` and `AllowedCell.cellCost_le`: with at most a fraction `p` of
  forbidden answers, that error is at most `2 p / (1 - p) ^ 2`.
* `AllowedCell.double_block`: two unit vectors each `r`-close to a third are `(2 r² - 1)`-close.
* `AllowedCell.swap_sq`: the squared distance between two equal-norm vectors with overlap
  `‖x‖² - p` is `2 p`.
-/

public section

namespace Quantum

open scoped RealInnerProductSpace

namespace AllowedCell

/-! ## The embedding in a real inner-product space -/

section real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The allowed-answer embedding with source direction `e` and target direction `u`: it adds the
`e`-coefficient of `v` times `u - e`, so `e ↦ u` and vectors orthogonal to `e` are fixed. -/
@[expose] noncomputable def embed (e u v : E) : E := v + ⟪v, e⟫ • (u - e)

/-- The embedding sends the uniform allowed vector to the uniform full vector. -/
theorem embed_start (e u : E) (he : ‖e‖ = 1) : embed e u e = u := by
  simp [embed, he]

/-- The embedding preserves the norm of every vector whose overlap with `u` is carried by its
`e`-coefficient, in particular of every vector in the span of the allowed answers. -/
theorem embed_norm_sq (e u v : E) (he : ‖e‖ = 1) (hu : ‖u‖ = 1)
    (hv : ⟪v, u⟫ = ⟪v, e⟫ * ⟪u, e⟫) : ‖embed e u v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [embed, norm_add_sq_real, real_inner_smul_right, inner_sub_right, hv, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_sq_real, he, hu]
  ring

/-- The coefficients of `v` along two unit vectors whose overlap is at most `t` in absolute value
have total square at most `(1 + t) ‖v‖²`. -/
theorem two_coefficients (v e d : E) (he : ‖e‖ = 1) (hd : ‖d‖ = 1)
    (t : ℝ) (ht : 0 ≤ t) (hed : |⟪e, d⟫| ≤ t) :
    ⟪v, e⟫ ^ 2 + ⟪v, d⟫ ^ 2 ≤ (1 + t) * ‖v‖ ^ 2 := by
  let a := ⟪v, e⟫
  let b := ⟪v, d⟫
  have cross : 2*a*b*⟪e, d⟫ ≤ t * (a^2+b^2) := by
    have h := abs_le.mp hed
    linarith only [mul_nonneg (sq_nonneg (a+b)) (sub_nonneg.mpr h.2),
      mul_nonneg (sq_nonneg (a-b)) (show 0 ≤ t + ⟪e, d⟫ by linarith)]
  have h := sq_nonneg ‖(1+t) • v - (a • e + b • d)‖
  simp only [norm_sub_sq_real, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, he, hd, inner_add_right, real_inner_smul_left, real_inner_smul_right] at h
  apply le_of_mul_le_mul_left _ (show 0 < 1+t by linarith)
  dsimp [a, b] at *
  linarith only [h, cross]

/-- A self-adjoint isometry `U` (a diagonal sign operator in one response Fourier block) commutes
with the embedding up to squared error `4 (1 - ⟪u, e⟫) (1 + t) ‖v‖²`, where `t` bounds the overlap
of `e` with `U e`. -/
theorem query_sq (U : E →ₗ[ℝ] E) (iso : ∀ x, ‖U x‖ = ‖x‖)
    (symm : ∀ x y, ⟪U x, y⟫ = ⟪x, U y⟫)
    (e u v : E) (he : ‖e‖ = 1) (hu : ‖u‖ = 1)
    (t : ℝ) (ht : 0 ≤ t) (hed : |⟪e, U e⟫| ≤ t) :
    ‖U (embed e u v) - embed e u (U v)‖ ^ 2 ≤
      4 * (1 - ⟪u, e⟫) * (1 + t) * ‖v‖ ^ 2 := by
  have h := two_coefficients v e (U e) he ((iso e).trans he) t ht hed
  rw [embed, embed, map_add, map_smul, add_sub_add_left_eq_sub, symm v e]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2) ?_
  rw [norm_smul, norm_smul, iso, ← add_mul, mul_pow]
  have h' : (‖⟪v, e⟫‖ + ‖⟪v, U e⟫‖)^2 ≤ 2 * ((1+t)*‖v‖^2) := by
    simp only [Real.norm_eq_abs]
    nlinarith only [h, sq_abs ⟪v, e⟫, sq_abs ⟪v, U e⟫,
      sq_nonneg (|⟪v, e⟫| - |⟪v, U e⟫|)]
  refine le_trans (mul_le_mul_of_nonneg_right h' (sq_nonneg _)) ?_
  rw [norm_sub_sq_real, hu, he]
  exact le_of_eq (by ring)

/-- Two unit vectors whose real overlaps with a third unit vector are at least `r ≥ 0` have real
overlap at least `2 r² - 1`: the cosine-doubling bound for adjacent blocks. -/
theorem double_block (x y z : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (r : ℝ) (hr : 0 ≤ r) (hxy : r ≤ ⟪x, y⟫) (hzy : r ≤ ⟪z, y⟫) :
    2*r^2 - 1 ≤ ⟪x, z⟫ := by
  have h := sq_nonneg ‖(x + z) - (2*r) • y‖
  rw [norm_sub_sq_real, norm_add_sq_real, real_inner_smul_right, inner_add_left,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hx, hy, hz] at h
  linarith only [h, mul_le_mul_of_nonneg_left hxy hr, mul_le_mul_of_nonneg_left hzy hr]

/-- Two vectors of equal norm whose overlap falls short of the squared norm by `p` are at squared
distance `2 p`: a fresh ancillary swap costs twice the incoming nonvacuum mass. -/
theorem swap_sq (x y : E) (h : ‖y‖ = ‖x‖) (p : ℝ)
    (hoverlap : ⟪x, y⟫ = ‖x‖ ^ 2 - p) : ‖x-y‖^2 = 2*p := by
  rw [norm_sub_sq_real, h, hoverlap]
  ring

end real

/-! ## Two projections over `ℝ` or `ℂ` -/

section rclike

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- If `p` and `q` are the components of `z` along two subspaces (`re ⟪p, z⟫ = ‖p‖²` and
`re ⟪q, z⟫ = ‖q‖²`) whose overlap is controlled by `t`, then `‖p‖² + ‖q‖² ≤ (1 + t) ‖z‖²`. This is
the complex, subspace form of `AllowedCell.two_coefficients`. -/
theorem two_projections (z p q : E) (t : ℝ) (ht : 0 ≤ t)
    (hp : RCLike.re (inner 𝕜 p z) = ‖p‖ ^ 2) (hq : RCLike.re (inner 𝕜 q z) = ‖q‖ ^ 2)
    (hpq : ‖inner 𝕜 p q‖ ≤ t * (‖p‖ * ‖q‖)) :
    ‖p‖ ^ 2 + ‖q‖ ^ 2 ≤ (1 + t) * ‖z‖ ^ 2 := by
  set S := ‖p‖ ^ 2 + ‖q‖ ^ 2
  have hS : 0 ≤ S := by positivity
  have hpz : S ≤ ‖p + q‖ * ‖z‖ := by
    have h := (RCLike.re_le_norm (inner 𝕜 (p + q) z)).trans (norm_inner_le_norm (p + q) z)
    rwa [inner_add_left, map_add, hp, hq] at h
  have hsum : ‖p + q‖ ^ 2 ≤ (1 + t) * S := by
    rw [@norm_add_sq 𝕜]
    have h1 := (RCLike.re_le_norm (inner 𝕜 p q)).trans hpq
    nlinarith only [h1, ht, sq_nonneg (‖p‖ - ‖q‖)]
  have hsq : S ^ 2 ≤ (1 + t) * S * ‖z‖ ^ 2 := by
    calc S ^ 2 ≤ (‖p + q‖ * ‖z‖) ^ 2 := pow_le_pow_left₀ hS hpz 2
      _ = ‖p + q‖ ^ 2 * ‖z‖ ^ 2 := mul_pow _ _ _
      _ ≤ (1 + t) * S * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right hsum (sq_nonneg _)
  rcases hS.eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · nlinarith only [hsq, hpos]

end rclike

/-! ## The density correction -/

/-- With a fraction `p < 1` of forbidden answers and `r² = 1 - p` (so `r = ⟪u, e⟫`), the error
`4 (1 - r) (1 + p / (1 - p))` of `AllowedCell.query_sq` is at most `2 p / (1 - p) ^ 2`. -/
theorem density_correction (p r : ℝ) (hp : 0 ≤ p) (hp' : p < 1) (hr : 0 ≤ r)
    (hsq : r ^ 2 = 1 - p) :
    4*(1-r)*(1+p/(1-p)) ≤ 2*p/(1-p)^2 := by
  have h : 0 < 1-p := by linarith
  have hle : r ≤ 1 := by nlinarith
  have hr' : 1-p ≤ r := by nlinarith
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ 1+r-2*(1-p) by linarith)]

/-- The single-cell commutator cost for `k` allowed answers out of `N` is `4 (1 - √(k / N)) (1 +
(N - k) / k)`. The first factor after four is the overlap loss of the uniform states. -/
@[expose] noncomputable def cellCost (k N : ℝ) : ℝ :=
  4 * (1 - Real.sqrt (k / N)) * (1 + (N - k) / k)

/-- If at most `p N` of `N` answers are forbidden, with `0 ≤ p < 1`, the commutator cost of the
cell is at most `2 p / (1 - p) ^ 2`. -/
theorem cellCost_le (k N p : ℝ) (hk : 0 < k) (hkN : k ≤ N) (hp : 0 ≤ p) (hp1 : p < 1)
    (hforb : N - k ≤ p * N) : cellCost k N ≤ 2 * p / (1 - p) ^ 2 := by
  have hN : 0 < N := hk.trans_le hkN
  set p' := (N - k) / N with hp'
  have hp'0 : 0 ≤ p' := div_nonneg (by linarith) hN.le
  have hp'p : p' ≤ p := (div_le_iff₀ hN).mpr hforb
  have hp'1 : p' < 1 := hp'p.trans_lt hp1
  have hkN' : k / N = 1 - p' := by
    rw [hp']
    field_simp
    ring
  have hfrac : (N - k) / k = p' / (1 - p') := by
    rw [← hkN', hp']
    field_simp
  have hcorr := density_correction p' (Real.sqrt (k / N)) hp'0 hp'1 (Real.sqrt_nonneg _)
    (by rw [Real.sq_sqrt (div_nonneg hk.le hN.le), hkN'])
  rw [cellCost, hfrac]
  refine hcorr.trans ?_
  have h1 : 0 < 1 - p := by linarith
  have h2 : (1 - p) ^ 2 ≤ (1 - p') ^ 2 := pow_le_pow_left₀ h1.le (by linarith) 2
  calc 2 * p' / (1 - p') ^ 2 ≤ 2 * p / (1 - p') ^ 2 := by gcongr
    _ ≤ 2 * p / (1 - p) ^ 2 := div_le_div_of_nonneg_left (by linarith) (by positivity) h2

end AllowedCell

end Quantum
