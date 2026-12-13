/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module
public import LatticeCrypto.Falcon.PrecisionTrueTree
import all LatticeCrypto.Falcon.PackedFFT

/-!
# Basis coordinates of a Falcon preimage

Write `ψ(w) = w · B` for `B = [[g, -f], [G, -F]]`, read coefficientwise (`basisCoeffFst`,
`basisCoeffSnd`). At exact FFT fields, for an integer pair `z`, `ψ(t - z)` is the integer lift of
the output of `fromFFTPreimage` (`fromFFTPreimage_eq_basisCoeff`).
-/

public section

open LatticeCrypto

namespace Falcon

variable {p : Params}

/-! ## The basis coordinates -/

/-- Coefficient `i` of `w₀ g + w₁ G`, the first polynomial of `w · B`. -/
@[expose] noncomputable def basisCoeffFst (sk : SecretKey p) (i : Fin (2 * 2 ^ p.fftDepth))
    (w : FFTPair p.fftDepth) : ℝ :=
  RealFFTPoly.toCoeffs p.fftDepth (Primitives.mulFFT w.1 (Primitives.exactFftInt p sk.g) +
    Primitives.mulFFT w.2 (Primitives.exactFftInt p sk.capG)) i

/-- Coefficient `i` of `-(w₀ f + w₁ F)`, the second polynomial of `w · B`. -/
@[expose] noncomputable def basisCoeffSnd (sk : SecretKey p) (i : Fin (2 * 2 ^ p.fftDepth))
    (w : FFTPair p.fftDepth) : ℝ :=
  RealFFTPoly.toCoeffs p.fftDepth (-(Primitives.mulFFT w.1 (Primitives.exactFftInt p sk.f) +
    Primitives.mulFFT w.2 (Primitives.exactFftInt p sk.capF))) i

private theorem ofCoeffs_sub {k : ℕ} (a b : Fin (2 * 2 ^ k) → ℝ) :
    RealFFTPoly.ofCoeffs k (fun i => a i - b i) =
      RealFFTPoly.ofCoeffs k a - RealFFTPoly.ofCoeffs k b := by
  refine RealFFTPoly.ext_coord fun j => ?_
  rw [RealFFTPoly.coord_sub, show (fun i => a i - b i) = fun i => a i + -b i from
    funext fun i => sub_eq_add_neg _ _, RealFFTPoly.ofCoeffs_add, RealFFTPoly.ofCoeffs_neg,
    RealFFTPoly.coord_add, RealFFTPoly.coord_neg]
  ring

private theorem exactFftTarget_eq (hn : 2 * 2 ^ p.fftDepth = p.n) (c : Rq p.n) :
    Primitives.exactFftTarget p c =
      RealFFTPoly.ofCoeffs p.fftDepth fun i => (((c.get (Fin.cast hn i)).val : ℕ) : ℝ) := by
  simp [Primitives.exactFftTarget, hn]

/-- At exact fields the target satisfies `t · B = (c, 0)` slotwise. -/
private theorem coord_basis_toFFTTarget (hn : 2 * 2 ^ p.fftDepth = p.n) (prims : Primitives p)
    (hex : prims.ExactFFT hn) (htgt : prims.fftTarget = Primitives.exactFftTarget p)
    (sk : SecretKey p) (hntru : ntruEquation p sk.f sk.g sk.capF sk.capG) (c : Rq p.n)
    (j : Fin (2 ^ p.fftDepth)) :
    RealFFTPoly.coord (Primitives.mulFFT (toFFTTarget p prims c sk).1
        (Primitives.exactFftInt p sk.g) +
      Primitives.mulFFT (toFFTTarget p prims c sk).2 (Primitives.exactFftInt p sk.capG)) j =
        RealFFTPoly.coord (Primitives.exactFftTarget p c) j ∧
      RealFFTPoly.coord (-(Primitives.mulFFT (toFFTTarget p prims c sk).1
        (Primitives.exactFftInt p sk.f) +
      Primitives.mulFFT (toFFTTarget p prims c sk).2 (Primitives.exactFftInt p sk.capF))) j =
        0 := by
  have hneg : ∀ u : IntPoly p.n, RealFFTPoly.coord (prims.fftInt (-u)) j =
      -RealFFTPoly.coord (Primitives.exactFftInt p u) j := fun u => by
    rw [hex.fftInt_eq, Primitives.exactFftInt_eq p hn, ← RealFFTPoly.coord_neg,
      ← RealFFTPoly.ofCoeffs_neg]
    congr 2
    funext i
    rw [Poly.get_neg, Int.cast_neg]
  have hq := ntru_coord hn sk hntru j
  have hq0 : ((modulus : ℕ) : ℂ) ≠ 0 := by norm_num [modulus]
  have he : (((1 : ℝ) / ((modulus : ℕ) : ℝ) : ℝ) : ℂ) * ((modulus : ℕ) : ℂ) = 1 := by
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    exact one_div_mul_cancel hq0
  simp only [toFFTTarget, RealFFTPoly.coord_add, RealFFTPoly.coord_neg,
    RealFFTPoly.coord_mulFFT, RealFFTPoly.coord_scaleFFT, hneg, htgt, Complex.ofReal_neg]
  constructor
  · linear_combination
      ((((1 : ℝ) / ((modulus : ℕ) : ℝ) : ℝ) : ℂ) *
        RealFFTPoly.coord (Primitives.exactFftTarget p c) j) * hq +
      RealFFTPoly.coord (Primitives.exactFftTarget p c) j * he
  · ring

/-- The integer coordinates `ψ(t - z)` of a near preimage, first half: `c - (a g + b G)`. -/
private noncomputable def nearFst (hn : 2 * 2 ^ p.fftDepth = p.n) (sk : SecretKey p)
    (c : Rq p.n) (a b : Fin (2 * 2 ^ p.fftDepth) → ℤ) (i : Fin (2 * 2 ^ p.fftDepth)) : ℤ :=
  ((c.get (Fin.cast hn i)).val : ℤ) -
    (intPolyMul (Poly.ofPi fun i => a (Fin.cast hn.symm i)) sk.g +
      intPolyMul (Poly.ofPi fun i => b (Fin.cast hn.symm i)) sk.capG).get (Fin.cast hn i)

/-- The integer coordinates `ψ(t - z)` of a near preimage, second half: `a f + b F`. -/
private noncomputable def nearSnd (hn : 2 * 2 ^ p.fftDepth = p.n) (sk : SecretKey p)
    (a b : Fin (2 * 2 ^ p.fftDepth) → ℤ) (i : Fin (2 * 2 ^ p.fftDepth)) : ℤ :=
  (intPolyMul (Poly.ofPi fun i => a (Fin.cast hn.symm i)) sk.f +
    intPolyMul (Poly.ofPi fun i => b (Fin.cast hn.symm i)) sk.capF).get (Fin.cast hn i)

/-- At exact fields, for an integer pair `z`, both polynomials of `(t - z) · B` are the packed
FFTs of the integer vectors `nearFst`, `nearSnd`, and `fromFFTPreimage` is their reduction. -/
private theorem basis_sub_eq (hn : 2 * 2 ^ p.fftDepth = p.n) (prims : Primitives p)
    (hex : prims.ExactFFT hn) (htgt : prims.fftTarget = Primitives.exactFftTarget p)
    (sk : SecretKey p) (hntru : ntruEquation p sk.f sk.g sk.capF sk.capG) (c : Rq p.n)
    (z : FFTPair p.fftDepth) (a b : Fin (2 * 2 ^ p.fftDepth) → ℤ)
    (ha : z.1 = RealFFTPoly.ofCoeffs p.fftDepth (fun i => (a i : ℝ)))
    (hb : z.2 = RealFFTPoly.ofCoeffs p.fftDepth (fun i => (b i : ℝ))) :
    Primitives.mulFFT (toFFTTarget p prims c sk - z).1 (Primitives.exactFftInt p sk.g) +
        Primitives.mulFFT (toFFTTarget p prims c sk - z).2 (Primitives.exactFftInt p sk.capG) =
      RealFFTPoly.ofCoeffs p.fftDepth (fun i => (nearFst hn sk c a b i : ℝ)) ∧
    -(Primitives.mulFFT (toFFTTarget p prims c sk - z).1 (Primitives.exactFftInt p sk.f) +
        Primitives.mulFFT (toFFTTarget p prims c sk - z).2 (Primitives.exactFftInt p sk.capF)) =
      RealFFTPoly.ofCoeffs p.fftDepth (fun i => (nearSnd hn sk a b i : ℝ)) ∧
    ∀ i, (fromFFTPreimage p prims c sk z).1.get (Fin.cast hn i) = (nearFst hn sk c a b i : Coeff) ∧
      (fromFFTPreimage p prims c sk z).2.get (Fin.cast hn i) = (nearSnd hn sk a b i : Coeff) := by
  have hZ₀ : Primitives.mulFFT z.1 (Primitives.exactFftInt p sk.g) +
      Primitives.mulFFT z.2 (Primitives.exactFftInt p sk.capG) =
      RealFFTPoly.ofCoeffs p.fftDepth fun i =>
        (((intPolyMul (Poly.ofPi fun i => a (Fin.cast hn.symm i)) sk.g +
          intPolyMul (Poly.ofPi fun i => b (Fin.cast hn.symm i)) sk.capG).get
            (Fin.cast hn i) : ℤ) : ℝ) := by
    rw [ha, hb, Primitives.exactFftInt_eq p hn, Primitives.exactFftInt_eq p hn]
    exact (ofCoeffs_latticePoint p hn a b sk.g sk.capG).symm
  have hZ₁ : Primitives.mulFFT z.1 (Primitives.exactFftInt p sk.f) +
      Primitives.mulFFT z.2 (Primitives.exactFftInt p sk.capF) =
      RealFFTPoly.ofCoeffs p.fftDepth fun i => (nearSnd hn sk a b i : ℝ) := by
    rw [ha, hb, Primitives.exactFftInt_eq p hn, Primitives.exactFftInt_eq p hn]
    exact (ofCoeffs_latticePoint p hn a b sk.f sk.capF).symm
  have hS₀ : RealFFTPoly.ofCoeffs p.fftDepth (fun i => (nearFst hn sk c a b i : ℝ)) =
      Primitives.exactFftTarget p c -
        (Primitives.mulFFT z.1 (Primitives.exactFftInt p sk.g) +
          Primitives.mulFFT z.2 (Primitives.exactFftInt p sk.capG)) := by
    rw [hZ₀, exactFftTarget_eq hn, ← ofCoeffs_sub]
    congr 1
    funext i
    simp only [nearFst]
    push_cast
    rfl
  refine ⟨?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · rw [hS₀]
    refine RealFFTPoly.ext_coord fun j => ?_
    have h1 := (coord_basis_toFFTTarget hn prims hex htgt sk hntru c j).1
    simp only [Prod.fst_sub, Prod.snd_sub, RealFFTPoly.coord_add, RealFFTPoly.coord_sub,
      RealFFTPoly.coord_mulFFT] at h1 ⊢
    linear_combination h1
  · rw [← hZ₁]
    refine RealFFTPoly.ext_coord fun j => ?_
    have h1 := (coord_basis_toFFTTarget hn prims hex htgt sk hntru c j).2
    simp only [Prod.fst_sub, Prod.snd_sub, RealFFTPoly.coord_add, RealFFTPoly.coord_sub,
      RealFFTPoly.coord_neg, RealFFTPoly.coord_mulFFT] at h1 ⊢
    linear_combination h1
  · have hR : prims.ifftRound (Primitives.mulFFT z.1 (prims.fftInt sk.g) +
        Primitives.mulFFT z.2 (prims.fftInt sk.capG)) =
        intPolyMul (Poly.ofPi fun i => a (Fin.cast hn.symm i)) sk.g +
          intPolyMul (Poly.ofPi fun i => b (Fin.cast hn.symm i)) sk.capG := by
      rw [ha, hb, hex.fftInt_eq, hex.fftInt_eq, ← ofCoeffs_latticePoint p hn a b sk.g sk.capG,
        hex.ifftRound_eq, RealFFTPoly.toCoeffs_ofCoeffs]
      apply Poly.ext_get_eq
      intro i
      simp [round_intCast]
    simp only [fromFFTPreimage]
    rw [hR, Rq.get_sub, toRq_get, nearFst]
    push_cast
    rw [ZMod.natCast_zmod_val]
  · have hR : prims.ifftRound (-(Primitives.mulFFT z.1 (prims.fftInt sk.f) +
        Primitives.mulFFT z.2 (prims.fftInt sk.capF))) =
        -(intPolyMul (Poly.ofPi fun i => a (Fin.cast hn.symm i)) sk.f +
          intPolyMul (Poly.ofPi fun i => b (Fin.cast hn.symm i)) sk.capF) := by
      rw [ha, hb, hex.fftInt_eq, hex.fftInt_eq, ← ofCoeffs_latticePoint p hn a b sk.f sk.capF,
        ← RealFFTPoly.ofCoeffs_neg, hex.ifftRound_eq, RealFFTPoly.toCoeffs_ofCoeffs]
      apply Poly.ext_get_eq
      intro i
      rw [Poly.get_ofPi, Poly.get_neg, Fin.cast_cast, Fin.cast_eq_self, ← Int.cast_neg,
        round_intCast]
    simp only [fromFFTPreimage]
    rw [hR, Rq.get_neg, toRq_get, Poly.get_neg, Int.cast_neg, neg_neg, nearSnd]

/-- **The preimage is `ψ(t - z)` modulo `q`.** At exact fields, for an integer pair `z`,
`ψ(t - z)` is an integer vector whose reduction is `fromFFTPreimage c sk z`. -/
theorem fromFFTPreimage_eq_basisCoeff (hn : 2 * 2 ^ p.fftDepth = p.n) (prims : Primitives p)
    (hex : prims.ExactFFT hn) (htgt : prims.fftTarget = Primitives.exactFftTarget p)
    (sk : SecretKey p) (hntru : ntruEquation p sk.f sk.g sk.capF sk.capG) (c : Rq p.n)
    (z : FFTPair p.fftDepth)
    (hz : ∃ a b : Fin (2 * 2 ^ p.fftDepth) → ℤ,
      z.1 = RealFFTPoly.ofCoeffs p.fftDepth (fun i => (a i : ℝ)) ∧
      z.2 = RealFFTPoly.ofCoeffs p.fftDepth (fun i => (b i : ℝ))) :
    ∃ s₁ s₂ : Fin (2 * 2 ^ p.fftDepth) → ℤ,
      (∀ i, basisCoeffFst sk i (toFFTTarget p prims c sk - z) = s₁ i ∧
        basisCoeffSnd sk i (toFFTTarget p prims c sk - z) = s₂ i) ∧
      ∀ i, (fromFFTPreimage p prims c sk z).1.get (Fin.cast hn i) = (s₁ i : Coeff) ∧
        (fromFFTPreimage p prims c sk z).2.get (Fin.cast hn i) = (s₂ i : Coeff) := by
  obtain ⟨a, b, ha, hb⟩ := hz
  obtain ⟨h₁, h₂, hred⟩ := basis_sub_eq hn prims hex htgt sk hntru c z a b ha hb
  refine ⟨nearFst hn sk c a b, nearSnd hn sk a b, fun i => ⟨?_, ?_⟩, hred⟩
  · rw [basisCoeffFst, h₁, RealFFTPoly.toCoeffs_ofCoeffs]
  · rw [basisCoeffSnd, h₂, RealFFTPoly.toCoeffs_ofCoeffs]

end Falcon

end
