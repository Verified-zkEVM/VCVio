/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module
public import LatticeCrypto.Falcon.BasisCoords
import all LatticeCrypto.Falcon.PackedFFT
import LatticeCrypto.Falcon.FFTStagesL2

/-!
# Klein's identity for ffSampling

Each sampler call of `ffSamplingWith samp κ t tree` draws one integer `z_ℓ` at a leaf standard
deviation `σ_ℓ` and a centre `c_ℓ` that the recursion computes from `t` and the integers drawn
before it. `FalconTree.leafSqDev tree t z` is the sum of the `4 · 2^κ` terms `(z_ℓ - c_ℓ)² / σ_ℓ²`
along the execution that outputs `z`; it is defined for every pair `z`.

**Klein's identity.** Under the exact ffLDL⋆ tree of a positive Gram matrix `G`, the exponent is
the Gram form of the deviation: `leafSqDev = gramForm G (t - z) / (2^κ σ²)`. At a leaf the
centre of the `t₀` draws is `t₀ + ℓ (t₁ - z₁)`, the LDL⋆ step of the Gram form, and each merge
contributes a factor `2`. Under the true tree of a key with the NTRU equation, Parseval makes this
`‖ψ(t - z)‖² / σ²` for the basis coordinates `ψ` (`leafSqDev_trueTree_eq_basisCoeff`). This is
the identity behind the numerator of [GPV08] Lemma 4.5 and [FGdG+25] Section F.3.

Not proved here: the output law of `ffSampling` under any leaf sampler.

## References

- [GPV08]: Gentry, Peikert, Vaikuntanathan. "How to Use a Short Basis: Trapdoors for Hard
  Lattices and New Cryptographic Constructions." Full version (2008) of the STOC 2008 paper
  "Trapdoors for Hard Lattices and New Cryptographic Constructions." Lemma 4.5.
- [FGdG+25]: Fouque, Gajland, de Groote, Janneck, Kiltz. "A Closer Look at Falcon."
  ePrint 2024/1769. Section F.3.
-/

public section

open OracleComp LatticeCrypto
open scoped ComplexConjugate

namespace Falcon

variable {p : Params}

private theorem norm_sq_eq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-! ## The Gram form -/

/-- The quadratic form `Σⱼ (g00ⱼ ‖w₀ⱼ‖² + g11ⱼ ‖w₁ⱼ‖² + 2 Re(w₀ⱼ conj w₁ⱼ conj g10ⱼ))` of the
self-adjoint Gram matrix `[[g00, g10⋆], [g10, g11]]`. -/
@[expose] noncomputable def gramForm {k : ℕ} (g00 g10 g11 : RealFFTPoly k) (w : FFTPair k) : ℝ :=
  ∑ j, ((RealFFTPoly.coord g00 j).re * ‖RealFFTPoly.coord w.1 j‖ ^ 2 +
    (RealFFTPoly.coord g11 j).re * ‖RealFFTPoly.coord w.2 j‖ ^ 2 +
    2 * (RealFFTPoly.coord w.1 j * conj (RealFFTPoly.coord w.2 j) *
      conj (RealFFTPoly.coord g10 j)).re)

/-- **The LDL⋆ identity of the direct form**: with `ℓ = g10 / g00` and
`D11 = g11 - g10 g10⋆ / g00`, the form at `(E₀ - ℓ E₁, E₁)` is `g00 ‖E₀‖² + D11 ‖E₁‖²`. -/
private theorem gramForm_ldl {k : ℕ} {g00 g10 g11 : RealFFTPoly k} (h : PosGram g00 g10 g11)
    (E : FFTPair k) :
    gramForm g00 g10 g11
        (E.1 - Primitives.mulFFT (RealFFTPoly.divFFT g10 g00) E.2, E.2) =
      gramForm g00 0 (g11 - Primitives.mulFFT g10
        (RealFFTPoly.divFFT (RealFFTPoly.adjFFT g10) g00)) E := by
  rw [gramForm, gramForm]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨h00, -, hx, -⟩ := h j
  rw [coord_d11 h j, RealFFTPoly.coord_zero, RealFFTPoly.coord_sub, RealFFTPoly.coord_mulFFT,
    RealFFTPoly.coord_divFFT]
  simp only [map_zero, mul_zero, Complex.zero_re, add_zero, Complex.ofReal_re,
    norm_sq_eq, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_apply, Complex.conj_re,
    Complex.conj_im, h00]
  field_simp
  ring

/-- **The split identity of the direct form**: for real slot weights `x`, the weighted squared
norm of `mergeFFT y` is twice the form of the split Gram matrix at `y`. -/
private theorem gramForm_mergeFFT {k : ℕ} (x : RealFFTPoly (k + 1))
    (hx : ∀ J, (RealFFTPoly.coord x J).im = 0) (y : FFTPair k) :
    gramForm x 0 0 (Primitives.mergeFFT y.1 y.2, 0) =
      2 * gramForm (Primitives.splitFFT x).1 (RealFFTPoly.adjFFT (Primitives.splitFFT x).2)
        (Primitives.splitFFT x).1 y := by
  rw [gramForm, gramForm, sum_two_pow_succ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(RealFFTPoly.coord_mergeFFT_two _ _ i).1, (RealFFTPoly.coord_mergeFFT_two _ _ i).2,
    RealFFTPoly.coord_splitFFT_fst, RealFFTPoly.coord_adjFFT, RealFFTPoly.coord_splitFFT_snd]
  have h0 := hx ⟨2 * i.1, by omega⟩
  have h1 := hx ⟨2 * i.1 + 1, by omega⟩
  have hcs := Real.cos_sq_add_sin_sq (Primitives.splitAngle i)
  simp only [RealFFTPoly.coord_zero, map_zero, mul_zero, Complex.zero_re, add_zero,
    norm_sq_eq, Complex.zero_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.conj_conj, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, h0, h1]
  linear_combination ((RealFFTPoly.coord x ⟨2 * i.1, by omega⟩).re +
    (RealFFTPoly.coord x ⟨2 * i.1 + 1, by omega⟩).re) *
      ((RealFFTPoly.coord y.2 i).re ^ 2 + (RealFFTPoly.coord y.2 i).im ^ 2) * hcs

/-- The merge recursion inverts the split recursion. -/
private theorem RealFFTPoly.ofCoeffs_toCoeffs :
    ∀ (k : ℕ) (v : RealFFTPoly k), RealFFTPoly.ofCoeffs k (RealFFTPoly.toCoeffs k v) = v
  | 0, v => by
    refine RealFFTPoly.ext_coord fun j => ?_
    rw [slot_zero j, RealFFTPoly.ofCoeffs, RealFFTPoly.coord_pack]
    apply Complex.ext <;>
      simp [RealFFTPoly.toCoeffs, RealFFTPoly.coord, RealFFTPoly.re, RealFFTPoly.im]
  | k + 1, v => by
    rw [RealFFTPoly.ofCoeffs]
    conv_rhs => rw [← RealFFTPoly.mergeFFT_splitFFT v]
    congr 1
    · conv_rhs => rw [← RealFFTPoly.ofCoeffs_toCoeffs k (Primitives.splitFFT v).1]
      congr 1
      funext i
      simp only [RealFFTPoly.toCoeffs]
      split_ifs with hc
      · congr 1
        ext
        simp
      · exact absurd (by omega) hc
    · conv_rhs => rw [← RealFFTPoly.ofCoeffs_toCoeffs k (Primitives.splitFFT v).2]
      congr 1
      funext i
      simp only [RealFFTPoly.toCoeffs]
      split_ifs with hc
      · exact absurd hc (by omega)
      · congr 1
        ext
        simp only
        omega

/-- Parseval for the coefficients of `w · B`, `B = [[g, -f], [G, -F]]`. -/
private theorem sum_sq_toCoeffs_basis {k : ℕ} (g f G F : RealFFTPoly k) (w : FFTPair k) :
    ∑ i, (RealFFTPoly.toCoeffs k (Primitives.mulFFT w.1 g + Primitives.mulFFT w.2 G) i ^ 2 +
        RealFFTPoly.toCoeffs k (-(Primitives.mulFFT w.1 f + Primitives.mulFFT w.2 F)) i ^ 2) =
      gramForm (Primitives.mulFFT g (RealFFTPoly.adjFFT g) +
          Primitives.mulFFT f (RealFFTPoly.adjFFT f))
        (Primitives.mulFFT G (RealFFTPoly.adjFFT g) + Primitives.mulFFT F (RealFFTPoly.adjFFT f))
        (Primitives.mulFFT G (RealFFTPoly.adjFFT G) + Primitives.mulFFT F (RealFFTPoly.adjFFT F))
        w / 2 ^ k := by
  have hpar : ∀ v : RealFFTPoly k, ∑ i, RealFFTPoly.toCoeffs k v i ^ 2 =
      (∑ j, ‖RealFFTPoly.coord v j‖ ^ 2) / 2 ^ k := fun v => by
    rw [eq_div_iff (by positivity)]
    conv_rhs => rw [← RealFFTPoly.ofCoeffs_toCoeffs k v]
    rw [FFTStages.sum_norm_coord_ofCoeffs_sq]
    ring
  rw [Finset.sum_add_distrib, hpar, hpar, ← add_div, ← Finset.sum_add_distrib, gramForm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [RealFFTPoly.coord_neg, RealFFTPoly.coord_add, RealFFTPoly.coord_mulFFT,
    RealFFTPoly.coord_adjFFT, norm_neg, norm_sq_eq, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, map_add,
    map_mul, Complex.conj_conj]
  ring

/-- **Parseval for the basis coordinates**: `Σᵢ ψᵢ(w)² = 2^(-κ) · w (B B⋆) w⋆`. -/
private theorem sum_sq_basisCoeff (sk : SecretKey p) (w : FFTPair p.fftDepth) :
    ∑ i, (basisCoeffFst sk i w ^ 2 + basisCoeffSnd sk i w ^ 2) =
      gramForm (gramFFT p sk).1 (gramFFT p sk).2.1 (gramFFT p sk).2.2 w / 2 ^ p.fftDepth :=
  sum_sq_toCoeffs_basis _ _ _ _ w

/-! ## The exponent along an execution -/

/-- **The Klein exponent** of `ffSampling` on `tree` at target `t` and output `z`: the sum over the
sampler calls of `(z_ℓ - c_ℓ)² / σ_ℓ²`. At a leaf the `t₁` draws have centres `t₁` and width
`σ₁`, the `t₀` draws centres `t₀ + l01 · (t₁ - z₁)` and width `σ₀`; at a node the right subtree
runs on the splits of `t₁` and `z₁`, the left one on the splits of `t₀ + ℓ · (t₁ - z₁)` and `z₀`,
as in `ffSamplingWith`. -/
@[expose] noncomputable def FalconTree.leafSqDev :
    {κ : ℕ} → FalconTree κ → FFTPair κ → FFTPair κ → ℝ
  | _, .leaf σ₀ σ₁ ℓRe ℓIm, t, z =>
      ((RealFFTPoly.re z.2 ⟨0, by norm_num⟩ - RealFFTPoly.re t.2 ⟨0, by norm_num⟩) ^ 2 +
          (RealFFTPoly.im z.2 ⟨0, by norm_num⟩ - RealFFTPoly.im t.2 ⟨0, by norm_num⟩) ^ 2) /
          σ₁ ^ 2 +
        ((RealFFTPoly.re z.1 ⟨0, by norm_num⟩ - (RealFFTPoly.re t.1 ⟨0, by norm_num⟩ +
            ((RealFFTPoly.re t.2 ⟨0, by norm_num⟩ - RealFFTPoly.re z.2 ⟨0, by norm_num⟩) * ℓRe -
              (RealFFTPoly.im t.2 ⟨0, by norm_num⟩ - RealFFTPoly.im z.2 ⟨0, by norm_num⟩) *
                ℓIm))) ^ 2 +
          (RealFFTPoly.im z.1 ⟨0, by norm_num⟩ - (RealFFTPoly.im t.1 ⟨0, by norm_num⟩ +
            ((RealFFTPoly.re t.2 ⟨0, by norm_num⟩ - RealFFTPoly.re z.2 ⟨0, by norm_num⟩) * ℓIm +
              (RealFFTPoly.im t.2 ⟨0, by norm_num⟩ - RealFFTPoly.im z.2 ⟨0, by norm_num⟩) *
                ℓRe))) ^ 2) / σ₀ ^ 2
  | _, .node ℓ left right, t, z =>
      right.leafSqDev (Primitives.splitFFT t.2) (Primitives.splitFFT z.2) +
        left.leafSqDev (Primitives.splitFFT (t.1 + Primitives.adjustTarget ℓ t.2 z.2))
          (Primitives.splitFFT z.1)

/-! ## Klein's identity under ffLDL⋆ -/

/-- **Klein's identity.** Under the exact ffLDL⋆ tree at `σ` of a positive Gram matrix
`G = [[g00, g10⋆], [g10, g11]]`, for every target `t` and every pair `z`, the Klein exponent is
`gramForm G (t - z) / (2^κ σ²)`: at a leaf the corrected centre is the LDL⋆ step of the Gram
form, and every merge doubles the form. -/
private theorem leafSqDev_ffLDL (σ : ℝ) :
    ∀ (κ : ℕ) {g00 g10 g11 : RealFFTPoly κ}, PosGram g00 g10 g11 → ∀ t z : FFTPair κ,
      (ffLDL σ κ g00 g10 g11).leafSqDev t z = gramForm g00 g10 g11 (t - z) / (2 ^ κ * σ ^ 2)
  | 0, g00, g10, g11, h, t, z => by
    obtain ⟨h00, -, hx, -⟩ := h ⟨0, by norm_num⟩
    have hd := d11_pos h ⟨0, by norm_num⟩
    simp only [RealFFTPoly.coord_re, RealFFTPoly.coord_im] at h00 hx hd
    have hℓ : RealFFTPoly.coord g10 ⟨0, by norm_num⟩ / RealFFTPoly.coord g00 ⟨0, by norm_num⟩ =
        ⟨RealFFTPoly.re g10 ⟨0, by norm_num⟩ / RealFFTPoly.re g00 ⟨0, by norm_num⟩,
          RealFFTPoly.im g10 ⟨0, by norm_num⟩ / RealFFTPoly.re g00 ⟨0, by norm_num⟩⟩ := by
      have ha : RealFFTPoly.coord g00 ⟨0, by norm_num⟩ =
          ((RealFFTPoly.re g00 ⟨0, by norm_num⟩ : ℝ) : ℂ) :=
        Complex.ext (by simp) (by rw [RealFFTPoly.coord_im, Complex.ofReal_im]; exact h00)
      rw [ha]
      exact Complex.ext (by rw [Complex.div_ofReal_re, RealFFTPoly.coord_re])
        (by rw [Complex.div_ofReal_im, RealFFTPoly.coord_im])
    rw [ffLDL, FalconTree.leafSqDev, div_pow, div_pow, Real.sq_sqrt hd.le, Real.sq_sqrt hx.le,
      div_div_eq_mul_div, div_div_eq_mul_div, ← add_div, pow_zero (2 : ℝ), one_mul]
    congr 1
    rw [gramForm, Fintype.sum_eq_single ⟨0, by norm_num⟩ fun j hj => absurd (slot_zero j) hj,
      hℓ]
    simp only [norm_sq_eq, RealFFTPoly.coord_re, RealFFTPoly.coord_im,
      Prod.fst_sub, Prod.snd_sub, RealFFTPoly.coord_sub, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    have hx0 := hx.ne'
    field_simp
    ring
  | k + 1, g00, g10, g11, h, t, z => by
    have hg0 : ∀ J, (RealFFTPoly.coord g00 J).im = 0 ∧ 0 < (RealFFTPoly.coord g00 J).re :=
      fun J => ⟨(h J).1, (h J).2.2.1⟩
    rw [ffLDL, FalconTree.leafSqDev]
    set D := g11 - Primitives.mulFFT g10 (RealFFTPoly.divFFT (RealFFTPoly.adjFFT g10) g00)
      with hDdef
    have hD : ∀ J, (RealFFTPoly.coord D J).im = 0 ∧ 0 < (RealFFTPoly.coord D J).re := fun J => by
      rw [hDdef, coord_d11 h J, Complex.ofReal_im, Complex.ofReal_re]
      exact ⟨rfl, d11_pos h J⟩
    rw [leafSqDev_ffLDL σ k (posGram_split D hD), leafSqDev_ffLDL σ k (posGram_split g00 hg0)]
    set tb := t.1 + Primitives.adjustTarget (RealFFTPoly.divFFT g10 g00) t.2 z.2 with htb
    have hsplit : ∀ u v : RealFFTPoly (k + 1), u - v = Primitives.mergeFFT
        (Primitives.splitFFT u - Primitives.splitFFT v).1
        (Primitives.splitFFT u - Primitives.splitFFT v).2 := fun u v => by
      rw [Prod.fst_sub, Prod.snd_sub, RealFFTPoly.mergeFFT_sub, RealFFTPoly.mergeFFT_splitFFT,
        RealFFTPoly.mergeFFT_splitFFT]
    have he : t - z = ((tb - z.1) - Primitives.mulFFT (RealFFTPoly.divFFT g10 g00) (t.2 - z.2),
        t.2 - z.2) := by
      refine Prod.ext (RealFFTPoly.ext_coord fun j => ?_) rfl
      rw [htb]
      simp only [Prod.fst_sub, Primitives.adjustTarget, RealFFTPoly.coord_sub,
        RealFFTPoly.coord_add, RealFFTPoly.coord_mulFFT]
      ring
    have hG : gramForm g00 g10 g11 (t - z) =
        gramForm g00 0 0 (tb - z.1, 0) + gramForm D 0 0 (t.2 - z.2, 0) := by
      rw [he, gramForm_ldl h (tb - z.1, t.2 - z.2), ← hDdef, gramForm, gramForm, gramForm,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [RealFFTPoly.coord_zero, map_zero, mul_zero, Complex.zero_re, norm_zero]
      ring
    rw [hG, hsplit tb z.1, hsplit t.2 z.2, gramForm_mergeFFT g00 (fun J => (hg0 J).1),
      gramForm_mergeFFT D (fun J => (hD J).1), pow_succ]
    ring

/-- **Klein's identity under the true tree**: for a key with the NTRU equation, the Klein exponent
is the Gram form of the key's basis at `t - z` over `2^κ σ²`. -/
private theorem leafSqDev_trueTree (hn : 2 * 2 ^ p.fftDepth = p.n) (sk : SecretKey p)
    (hntru : ntruEquation p sk.f sk.g sk.capF sk.capG) (t z : FFTPair p.fftDepth) :
    (trueTree p sk).leafSqDev t z =
      gramForm (gramFFT p sk).1 (gramFFT p sk).2.1 (gramFFT p sk).2.2 (t - z) /
        (2 ^ p.fftDepth * p.sigma ^ 2) :=
  leafSqDev_ffLDL p.sigma p.fftDepth (posGram_gramFFT hn sk hntru) t z

/-- **Klein's identity in the basis coordinates**: under the true tree of a key with the NTRU
equation, the Klein exponent is `‖ψ(t - z)‖² / σ²`, for the basis coordinates `ψ`. -/
theorem leafSqDev_trueTree_eq_basisCoeff (hn : 2 * 2 ^ p.fftDepth = p.n) (sk : SecretKey p)
    (hntru : ntruEquation p sk.f sk.g sk.capF sk.capG) (t z : FFTPair p.fftDepth) :
    (trueTree p sk).leafSqDev t z =
      (∑ i, (basisCoeffFst sk i (t - z) ^ 2 + basisCoeffSnd sk i (t - z) ^ 2)) / p.sigma ^ 2 := by
  rw [leafSqDev_trueTree hn sk hntru, sum_sq_basisCoeff, div_div]

end Falcon

end
