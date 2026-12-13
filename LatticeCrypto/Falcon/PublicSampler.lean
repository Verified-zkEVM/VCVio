/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module
public import LatticeCrypto.Falcon.PrecisionTrueTree
public import LatticeCrypto.Falcon.Security
import all LatticeCrypto.Falcon.PackedFFT
import all LatticeCrypto.Falcon.SamplerMinEntropy
import LatticeCrypto.Falcon.KleinIdentity

/-!
# Short preimages at honest keys, and unforgeability at the public ideal sampler

**Short preimages.** At an honest key, every target `c` has a short preimage
(`exists_short_preimage_of_honestKey`), by the nearest-plane path of `ffSampling` with the exact
FFT fields: every leaf returns the integer nearest to its centre, so each of the `4 · 2^κ` terms
`(z_ℓ - c_ℓ)² / σ_ℓ²` of the Klein exponent is at most `1 / (4 σmin²)`, and Klein's identity
(`leafSqDev_trueTree_eq_basisCoeff`) turns that into `‖ψ(t - z)‖² ≤ σ² 2^κ / σmin²` for the basis
coordinates `ψ` of the preimage. This is the nearest-plane bound `‖v - t‖² ≤ (1/4) Σᵢ ‖b̃ᵢ‖²` of
GPV08 (proof of Lemma 3.2) at Falcon's tree, where `‖b̃_ℓ‖ = σ / σ_ℓ`. Where
`σ² 2^κ / σmin² ≤ ⌊β²⌋`, `publicPSF` is correct at every honest key
(`correctAt_publicPSF_of_honestKey`); at Falcon-512 and Falcon-1024 the radius is about
`4.31 · 10⁶` and `8.61 · 10⁶` against `⌊β²⌋ = 34034726` and `70265242`
(`falcon512_correctAt_publicPSF`, `falcon1024_correctAt_publicPSF`).

**Unforgeability.** `euf_cma_collision_security_publicPSF` and its Falcon-512 and Falcon-1024
instances are `euf_cma_collision_security` at `publicPSF`, for every primitive bundle, with
`hCorrect`, `hReg` (exact, at `publicDomainSample`, which takes the public key only) and `hRes`
proved. The ideal attempt `publicAttempt` applies Falcon's norm check, so both attempts may reject:
`ε_step` is the per-attempt gap with both sides rejecting, and the rejection rate is carried by
`pRej`, for which `attemptRejectBound_publicAttempt` proves `1 - (W ^ (2n))⁻¹`, with
`W = gaussianTableTotal p` the total weight of the table.

## What is not proved

* The per-attempt gap `ε_step` between Falcon's attempt and `publicAttempt`
  (`attemptTransport`) and the guessing bound `εpp` of `publicPSF` (`idealSamplerGuessBound`)
  are hypotheses; neither is bounded at Falcon's parameters. The only proved `εpp` is `1`
  (`idealSamplerGuessBound_one`), at which the exact-match term is `qSign + qHash + 1`, so the
  bounds here are at least one with what is proved.
* The rejection rate is not bounded at Falcon's parameters: the only proved `pRej` is
  `1 - (W ^ (2n))⁻¹` (`attemptRejectBound_publicAttempt`), at which `ε_step / (1 - pRej)` is
  `W ^ (2n) · ε_step` and `pRej ^ maxAttempts` is close to one for every `maxAttempts` far below
  `W ^ (2n)`.
* The collision term is not bounded. `publicDomainSample` has no efficient algorithm given, so
  the reduction at it is not efficient and the collision term is not a hardness assumption.
* Keys are honest by hypothesis (`HonestKeys`): key generation is not covered.

## References

- GPV08: Gentry, Peikert, Vaikuntanathan. "How to Use a Short Basis: Trapdoors for Hard Lattices
  and New Cryptographic Constructions." Full version (2008) of the STOC 2008 paper "Trapdoors for
  Hard Lattices and New Cryptographic Constructions." Lemma 3.2 (proof), Lemma 5.2, Theorem 5.9.
- [FFO]: Ducas, Prest. "Fast Fourier Orthogonalization." ISSAC 2016, ePrint 2015/1014.
-/

public section

open OracleComp OracleSpec LatticeCrypto
open scoped ENNReal

namespace Falcon

variable {p : Params}

/-! ## Honest keys -/

variable (p) in
/-- An honestly generated key: valid, `f` invertible modulo `q`, the true tree of the basis, and
leaves in `[σmin, σmax]`. -/
structure HonestKey (pk : PublicKey p) (sk : SecretKey p) : Prop where
  /-- The NTRU equation and `f · h = g`. -/
  valid : validKeyPair p pk sk = true
  /-- `f` is invertible modulo `q`. -/
  unit : ∃ u : Rq p.n, negacyclicMul (IntPoly.toRq sk.f) u = 1
  /-- The tree is exact ffLDL⋆ of the basis. -/
  tree_eq : sk.tree = trueTree p sk
  /-- Both standard deviations of every leaf lie in `[σmin, σmax]`, the key condition of the
  Falcon specification. The upper bound `σmax` is the specification's and is not used by the
  proofs here. -/
  leavesIn : sk.tree.LeavesIn p.sigmaMin p.sigmaMax

variable (p) in
/-- Every key pair in the support of `hr.gen` is honest. -/
@[expose] def HonestKeys
    (hr : GenerableRelation (PublicKey p) (SecretKey p) (validKeyPair p)) : Prop :=
  ∀ pk sk, (pk, sk) ∈ support hr.gen → HonestKey p pk sk

/-! ## The nearest-plane path of ffSampling -/

/-- The integer sampler that returns the integer nearest to the centre. -/
private noncomputable def roundSampler (μ _σ : ℝ) : ProbComp ℤ := pure (round μ)

private theorem sq_round_sub_le (x : ℝ) : ((round x : ℤ) - x : ℝ) ^ 2 ≤ 1 / 4 := by
  have h := abs_sub_round x
  rw [← sq_abs, abs_sub_comm]
  nlinarith [abs_nonneg (x - round x)]

private theorem two_sq_div_le {u v σ σlo : ℝ} (hσ : 0 < σlo) (hle : σlo ≤ σ)
    (hu : u ≤ 1 / 4) (hv : v ≤ 1 / 4) :
    (u + v) / σ ^ 2 ≤ (1 / 2) / σlo ^ 2 := by
  have h2 : σlo ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ hσ.le hle 2
  have hs : 0 < σlo ^ 2 := by positivity
  calc (u + v) / σ ^ 2 ≤ (1 / 2) / σ ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ (1 / 2) / σlo ^ 2 := div_le_div_of_nonneg_left (by norm_num) hs h2

/-- **The nearest-plane path**: every output of `ffSamplingWith roundSampler` on a tree with
leaves at least `σlo > 0` is an integer pair with Klein exponent at most `2^κ / σlo²`. -/
private theorem roundSampler_path {σlo σhi : ℝ} (hσ : 0 < σlo) :
    ∀ (κ : ℕ) (t : FFTPair κ) (tree : FalconTree κ), tree.LeavesIn σlo σhi →
      ∀ z ∈ support (ffSamplingWith roundSampler κ t tree),
        (∃ a b : Fin (2 * 2 ^ κ) → ℤ, z.1 = RealFFTPoly.ofCoeffs κ (fun i => (a i : ℝ)) ∧
          z.2 = RealFFTPoly.ofCoeffs κ (fun i => (b i : ℝ))) ∧
        tree.leafSqDev t z ≤ 2 ^ κ / σlo ^ 2
  | 0, (t₀, t₁), .leaf σ₀ σ₁ ℓRe ℓIm, hl, z, hz => by
    obtain ⟨⟨h₀, -⟩, ⟨h₁, -⟩⟩ : (σlo ≤ σ₀ ∧ σ₀ ≤ σhi) ∧ (σlo ≤ σ₁ ∧ σ₁ ≤ σhi) := hl
    simp only [ffSamplingWith, roundSampler, pure_bind, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    refine ⟨⟨fun i => if i.1 = 0 then round (RealFFTPoly.re t₀ ⟨0, by omega⟩ +
          ((RealFFTPoly.re t₁ ⟨0, by omega⟩ - (round (RealFFTPoly.re t₁ ⟨0, by omega⟩) : ℤ)) *
              ℓRe -
            (RealFFTPoly.im t₁ ⟨0, by omega⟩ - (round (RealFFTPoly.im t₁ ⟨0, by omega⟩) : ℤ)) *
              ℓIm))
        else round (RealFFTPoly.im t₀ ⟨0, by omega⟩ +
          ((RealFFTPoly.re t₁ ⟨0, by omega⟩ - (round (RealFFTPoly.re t₁ ⟨0, by omega⟩) : ℤ)) *
              ℓIm +
            (RealFFTPoly.im t₁ ⟨0, by omega⟩ - (round (RealFFTPoly.im t₁ ⟨0, by omega⟩) : ℤ)) *
              ℓRe)),
      fun i => if i.1 = 0 then round (RealFFTPoly.re t₁ ⟨0, by omega⟩)
        else round (RealFFTPoly.im t₁ ⟨0, by omega⟩),
      by simp [RealFFTPoly.ofCoeffs], by simp [RealFFTPoly.ofCoeffs]⟩, ?_⟩
    have e : ∀ a b : ℤ, RealFFTPoly.pack (Vector.ofFn fun _ => (a : ℝ))
        (Vector.ofFn fun _ => (b : ℝ)) = leafPack a b := fun _ _ => rfl
    simp only [FalconTree.leafSqDev, e, leafPack_re, leafPack_im]
    exact (add_le_add (two_sq_div_le hσ h₁ (sq_round_sub_le _) (sq_round_sub_le _))
      (two_sq_div_le hσ h₀ (sq_round_sub_le _) (sq_round_sub_le _))).trans (le_of_eq (by ring))
  | k + 1, (t₀, t₁), .node ℓ left right, hl, z, hz => by
    obtain ⟨hlL, hlR⟩ : left.LeavesIn σlo σhi ∧ right.LeavesIn σlo σhi := hl
    simp only [ffSamplingWith, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨z₁, hz₁, z₀, hz₀, rfl⟩ := hz
    obtain ⟨⟨a₁, b₁, ea₁, eb₁⟩, hd₁⟩ := roundSampler_path hσ k _ right hlR z₁ hz₁
    obtain ⟨⟨a₀, b₀, ea₀, eb₀⟩, hd₀⟩ := roundSampler_path hσ k _ left hlL z₀ hz₀
    refine ⟨⟨RealFFTPoly.interleave k a₀ b₀, RealFFTPoly.interleave k a₁ b₁, ?_, ?_⟩, ?_⟩
    · rw [RealFFTPoly.interleave_cast, RealFFTPoly.ofCoeffs_interleave, ← ea₀, ← eb₀]
    · rw [RealFFTPoly.interleave_cast, RealFFTPoly.ofCoeffs_interleave, ← ea₁, ← eb₁]
    · simp only [FalconTree.leafSqDev, RealFFTPoly.splitFFT_mergeFFT, Prod.mk.eta]
      calc _ ≤ 2 ^ k / σlo ^ 2 + 2 ^ k / σlo ^ 2 := add_le_add hd₁ hd₀
        _ = 2 ^ (k + 1) / σlo ^ 2 := by ring

/-- At `σ = 0` no leaf of ffLDL⋆ is at least `σlo > 0`. -/
private theorem not_leavesIn_ffLDL_zero {σlo σhi : ℝ} (hσ : 0 < σlo) :
    ∀ (κ : ℕ) (g00 g10 g11 : RealFFTPoly κ), ¬ (ffLDL 0 κ g00 g10 g11).LeavesIn σlo σhi
  | 0, g00, g10, g11, h => by
    rw [ffLDL] at h
    obtain ⟨⟨h₀, -⟩, -⟩ := h
    rw [zero_div] at h₀
    linarith
  | k + 1, g00, g10, g11, h => by
    rw [ffLDL] at h
    exact not_leavesIn_ffLDL_zero hσ k _ _ _ h.1

private theorem pairL2NormSq_le_sum_sq (hn : 2 * 2 ^ p.fftDepth = p.n) (x : Rq p.n × Rq p.n)
    (s₁ s₂ : Fin (2 * 2 ^ p.fftDepth) → ℤ)
    (h : ∀ i, x.1.get (Fin.cast hn i) = (s₁ i : Coeff) ∧ x.2.get (Fin.cast hn i) = (s₂ i : Coeff)) :
    (pairL2NormSq x.1 x.2 : ℝ) ≤ ∑ i, ((s₁ i : ℝ) ^ 2 + (s₂ i : ℝ) ^ 2) := by
  have hc : ∀ (y : Coeff) (s : ℤ), y = (s : Coeff) →
      (LatticeCrypto.centeredRepr y).natAbs ^ 2 ≤ s.natAbs ^ 2 := by
    rintro y s rfl
    exact Nat.pow_le_pow_left (ZMod.natAbs_min_of_le_div_two _ _ _ (ZMod.coe_valMinAbs _)
      (ZMod.natAbs_valMinAbs_le _)) 2
  have hsum : ∀ f : Fin p.n → ℕ, ∑ i, f i = ∑ i : Fin (2 * 2 ^ p.fftDepth), f (Fin.cast hn i) :=
    fun f => (Fintype.sum_equiv (finCongr hn) _ _ fun i => by simp).symm
  have hle : pairL2NormSq x.1 x.2 ≤ ∑ i, ((s₁ i).natAbs ^ 2 + (s₂ i).natAbs ^ 2) := by
    change ∑ i : Fin p.n, (LatticeCrypto.centeredRepr (x.1.get i)).natAbs ^ 2 +
      ∑ i : Fin p.n, (LatticeCrypto.centeredRepr (x.2.get i)).natAbs ^ 2 ≤ _
    rw [hsum, hsum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => add_le_add (hc _ _ (h i).1) (hc _ _ (h i).2)
  calc (pairL2NormSq x.1 x.2 : ℝ) ≤ ((∑ i, ((s₁ i).natAbs ^ 2 + (s₂ i).natAbs ^ 2) : ℕ) : ℝ) := by
        exact_mod_cast hle
    _ = _ := by push_cast [Nat.cast_natAbs, Int.cast_abs, sq_abs]; rfl

/-! ## Short preimages -/

/-- **Every target has a short preimage at an honest key**: the nearest-plane bound of GPV08
(proof of Lemma 3.2) at the fast Fourier nearest plane of [FFO]. The nearest-plane path of
`ffSampling` with the exact FFT fields on the key's true tree reaches a preimage `x` of `c` with
`‖x‖₂² ≤ σ² 2^κ / σmin²`, which is at most `⌊β²⌋` under `hβ`. The conclusion concerns `pk` only;
the proof uses the secret key and a primitive bundle with the exact FFT fields that it builds. -/
theorem exists_short_preimage_of_honestKey (hn : 2 * 2 ^ p.fftDepth = p.n) (hσ : 0 < p.sigmaMin)
    (hβ : p.sigma ^ 2 * 2 ^ p.fftDepth / p.sigmaMin ^ 2 ≤ p.betaSquared)
    (pk : PublicKey p) (sk : SecretKey p) (hkey : HonestKey p pk sk) (c : Rq p.n) :
    ∃ x, (publicPSF p).eval pk x = c ∧ (publicPSF p).isShort x = true := by
  let prims' : Primitives p :=
    { publicKeyBytes := fun _ => ByteArray.empty
      hashToPoint := fun _ _ _ => default
      samplerZ := fun _ _ => pure 0
      fftTarget := Primitives.exactFftTarget p
      fftInt := Primitives.exactFftInt p
      ifftRound := Primitives.exactIfftRound p
      compress := fun _ _ => none
      decompress := fun _ _ => none
      nttOps := { toHat := fun _ => 0, fromHat := fun _ => default, mulHat := fun _ _ => 0 } }
  have hex : prims'.ExactFFT hn := Primitives.exactFFT_of_eq prims' hn rfl rfl
  have htgt : prims'.fftTarget = Primitives.exactFftTarget p := rfl
  have hn0 : 0 < p.n := by rw [← hn]; positivity
  have hcap := capRelation_of_validKeyPair p hn0 pk sk hkey.valid hkey.unit
  obtain ⟨hntru, hfh⟩ := (validKeyPair_eq_true_iff (p := p) pk sk).1 hkey.valid
  have hl := hkey.leavesIn
  have hσ0 : p.sigma ≠ 0 := fun h0 => by
    rw [hkey.tree_eq, trueTree, h0] at hl
    exact not_leavesIn_ffLDL_zero hσ _ _ _ _ hl
  set t := toFFTTarget p prims' c sk
  obtain ⟨z, hz⟩ := support_nonempty (ffSamplingWith roundSampler p.fftDepth t sk.tree)
  obtain ⟨hzint, hzdev⟩ := roundSampler_path hσ p.fftDepth t sk.tree hl z hz
  refine ⟨fromFFTPreimage p prims' c sk z,
    eval_fromFFTPreimage_of_landsOnLattice p prims' hn0 pk sk hfh hcap c z
      (landsOnLattice_of_exactFFT p prims' hn hex sk z hzint), ?_⟩
  obtain ⟨s₁, s₂, hψ, hred⟩ := fromFFTPreimage_eq_basisCoeff hn prims' hex htgt sk hntru c z hzint
  have hkl := leafSqDev_trueTree_eq_basisCoeff hn sk hntru t z
  rw [← hkey.tree_eq] at hkl
  have hsum : ∑ i, ((s₁ i : ℝ) ^ 2 + (s₂ i : ℝ) ^ 2) = p.sigma ^ 2 * sk.tree.leafSqDev t z := by
    rw [hkl, mul_div_cancel₀ _ (pow_ne_zero 2 hσ0)]
    exact Finset.sum_congr rfl fun i _ => by rw [(hψ i).1, (hψ i).2]
  have hle : (pairL2NormSq (fromFFTPreimage p prims' c sk z).1
      (fromFFTPreimage p prims' c sk z).2 : ℝ) ≤ p.betaSquared :=
    calc _ ≤ ∑ i, ((s₁ i : ℝ) ^ 2 + (s₂ i : ℝ) ^ 2) := pairL2NormSq_le_sum_sq hn _ s₁ s₂ hred
      _ = p.sigma ^ 2 * sk.tree.leafSqDev t z := hsum
      _ ≤ p.sigma ^ 2 * (2 ^ p.fftDepth / p.sigmaMin ^ 2) :=
          mul_le_mul_of_nonneg_left hzdev (sq_nonneg _)
      _ = p.sigma ^ 2 * 2 ^ p.fftDepth / p.sigmaMin ^ 2 := by ring
      _ ≤ p.betaSquared := hβ
  simp only [publicPSF, decide_eq_true_iff]
  exact_mod_cast hle

/-- **Correctness of the public ideal PSF at an honest key**, from
`exists_short_preimage_of_honestKey` and `correctAt_publicPSF`. -/
theorem correctAt_publicPSF_of_honestKey (hn : 2 * 2 ^ p.fftDepth = p.n) (hσ : 0 < p.sigmaMin)
    (hβ : p.sigma ^ 2 * 2 ^ p.fftDepth / p.sigmaMin ^ 2 ≤ p.betaSquared)
    (pk : PublicKey p) (sk : SecretKey p) (hkey : HonestKey p pk sk) :
    (publicPSF p).CorrectAt pk sk :=
  correctAt_publicPSF p pk sk
    (exists_short_preimage_of_honestKey hn hσ hβ pk sk hkey)

/-! ## Falcon-512 and Falcon-1024 -/

/-- Falcon-512 has `n = 2 · 2^κ` for its tree depth `κ = 8`. -/
theorem falcon512_two_mul_two_pow_fftDepth : 2 * 2 ^ falcon512.fftDepth = falcon512.n := by
  decide

/-- Falcon-1024 has `n = 2 · 2^κ` for its tree depth `κ = 9`. -/
theorem falcon1024_two_mul_two_pow_fftDepth : 2 * 2 ^ falcon1024.fftDepth = falcon1024.n := by
  decide

private theorem falcon512_sigmaMin_pos : 0 < falcon512.sigmaMin := by
  rw [show falcon512.sigmaMin = 12778336969128337 / 10000000000000000 from rfl]
  norm_num

private theorem falcon1024_sigmaMin_pos : 0 < falcon1024.sigmaMin := by
  rw [show falcon1024.sigmaMin = 1298280334344292 / 1000000000000000 from rfl]
  norm_num

/-- `σ² 2^κ / σmin² ≈ 4.31 · 10⁶ ≤ ⌊β²⌋ = 34034726` at Falcon-512. -/
private theorem falcon512_radius_le :
    falcon512.sigma ^ 2 * 2 ^ falcon512.fftDepth / falcon512.sigmaMin ^ 2 ≤
      falcon512.betaSquared := by
  rw [show falcon512.fftDepth = 8 by decide,
    show falcon512.sigma = 1657366171829776 / 10000000000000 from rfl,
    show falcon512.sigmaMin = 12778336969128337 / 10000000000000000 from rfl,
    show falcon512.betaSquared = 34034726 from rfl]
  norm_num

/-- `σ² 2^κ / σmin² ≈ 8.61 · 10⁶ ≤ ⌊β²⌋ = 70265242` at Falcon-1024. -/
private theorem falcon1024_radius_le :
    falcon1024.sigma ^ 2 * 2 ^ falcon1024.fftDepth / falcon1024.sigmaMin ^ 2 ≤
      falcon1024.betaSquared := by
  rw [show falcon1024.fftDepth = 9 by decide,
    show falcon1024.sigma = 16838857144654395 / 100000000000000 from rfl,
    show falcon1024.sigmaMin = 1298280334344292 / 1000000000000000 from rfl,
    show falcon1024.betaSquared = 70265242 from rfl]
  norm_num

/-- **`publicPSF` is correct at every honest Falcon-512 key**:
`σ² 2^κ / σmin² ≈ 4.31 · 10⁶ ≤ ⌊β²⌋ = 34034726`. -/
theorem falcon512_correctAt_publicPSF
    (pk : PublicKey falcon512) (sk : SecretKey falcon512) (hkey : HonestKey falcon512 pk sk) :
    (publicPSF falcon512).CorrectAt pk sk :=
  correctAt_publicPSF_of_honestKey falcon512_two_mul_two_pow_fftDepth
    falcon512_sigmaMin_pos falcon512_radius_le pk sk hkey

/-- **`publicPSF` is correct at every honest Falcon-1024 key**:
`σ² 2^κ / σmin² ≈ 8.61 · 10⁶ ≤ ⌊β²⌋ = 70265242`. -/
theorem falcon1024_correctAt_publicPSF
    (pk : PublicKey falcon1024) (sk : SecretKey falcon1024) (hkey : HonestKey falcon1024 pk sk) :
    (publicPSF falcon1024).CorrectAt pk sk :=
  correctAt_publicPSF_of_honestKey falcon1024_two_mul_two_pow_fftDepth
    falcon1024_sigmaMin_pos falcon1024_radius_le pk sk hkey

/-! ## Unforgeability at the public ideal sampler -/

/-- **EUF-CMA bound of the Falcon rejection-loop signer at the public ideal sampler.**
`euf_cma_collision_security` with the ideal sampler `publicPSF p`, the ideal attempt
`publicAttempt` (the table conditioned on the target, then Falcon's norm check), and the domain
sampler `publicDomainSample`, which takes the public key only. `hCorrect`
(`correctAt_publicPSF_of_honestKey`), `hReg` (`evalDistEq_publicDomainSample`, exact) and `hRes`
(`idealAttemptResamples_publicAttempt`) are discharged at honest keys where
`σ² 2^κ / σmin² ≤ ⌊β²⌋`, for every primitive bundle `prims`. The hypotheses left are
`HonestKeys`, the query bound `hQ`, the per-attempt gap `attemptTransport … publicAttempt ε_step`,
the rejection bound `attemptRejectBound … publicAttempt pRej` with `pRej < 1`, and the guessing
bound `idealSamplerGuessBound … (publicPSF p) εpp`. Both attempts may reject, so `ε_step` is the
per-attempt gap with both sides rejecting and the rejection rate enters only through `pRej`, as in
`euf_cma_collision_security`. `exists_attemptRejectBound_publicAttempt` gives a `pRej` in
`[0, 1)` with `hRej`.

Not proved: no `ε_step` below one is proved for Falcon's attempt against `publicAttempt`; the only
`pRej` proved is `1 - (W ^ (2n))⁻¹` (`W = gaussianTableTotal p`), at which `ε_step / (1 - pRej)`
is `W ^ (2n) · ε_step` and `pRej ^ maxAttempts` is close to one for every `maxAttempts` far below
`W ^ (2n)`; the only guessing bound proved is `εpp = 1` (`idealSamplerGuessBound_one`), at which
the exact-match term is `qSign + qHash + 1`; the collision term is not bounded, and since
`publicDomainSample` has no efficient algorithm, the reduction `GPVHashAndSign.reduction` at it is
not efficient, so that term is not a hardness assumption. With what is proved the bound is
therefore at least one. Key generation is not covered (`HonestKeys`). -/
theorem euf_cma_collision_security_publicPSF (hn : 2 * 2 ^ p.fftDepth = p.n)
    (prims : Primitives p) (hσ : 0 < p.sigmaMin)
    (hβ : p.sigma ^ 2 * 2 ^ p.fftDepth / p.sigmaMin ^ 2 ≤ p.betaSquared)
    (Salt : Type) [DecidableEq Salt] [SampleableType Salt] [Fintype Salt] [Nonempty Salt]
    (hr : GenerableRelation (PublicKey p) (SecretKey p) (validKeyPair p))
    (hkeys : HonestKeys p hr) (qSign qHash maxAttempts : ℕ) (ε_step pRej : ℝ) (hε : 0 ≤ ε_step)
    (hRej0 : 0 ≤ pRej) (hRej1 : pRej < 1) (εpp : ℝ≥0∞)
    (adv : SignatureAlg.UnforgeableAdversary
      (falconRetrySignatureAlg p prims Salt maxAttempts hr))
    (hAttempt : attemptTransport p prims hr publicAttempt ε_step)
    (hRej : attemptRejectBound p hr publicAttempt pRej)
    (hQ : ∀ pk, GPVHashAndSign.signHashQueryBound
      (M := List Byte) (Salt := Salt) (Range := Rq p.n)
      (S' := Salt × (Rq p.n × Rq p.n))
      (α := List Byte × (Salt × (Rq p.n × Rq p.n))) (oa := adv.main pk)
      (qSign := qSign) (qHash := qHash))
    (hGuess : idealSamplerGuessBound p hr (publicPSF p) εpp) :
    SignatureAlg.unforgeableAdvantage
        (GPVHashAndSign.runtime (Range := Rq p.n) (List Byte) Salt) adv ≤
      SIS.advantage (ntruPSFCollisionProblem p prims hr)
          (GPVHashAndSign.reduction (publicPSF p) hr (List Byte) Salt
            (GPVHashAndSign.appendForgeQuery (publicPSF p) hr (List Byte) Salt ⟨adv.main⟩)
            publicDomainSample) +
        ((qSign + (qHash + 1) : ℕ) : ℝ≥0∞) * εpp +
        GPVHashAndSign.collisionBound Salt qSign (qHash + 1) +
        ENNReal.ofReal (qSign * (ε_step / (1 - pRej) + pRej ^ maxAttempts)) := by
  have hCorrect : ∀ pk sk, (pk, sk) ∈ support hr.gen → (publicPSF p).CorrectAt pk sk :=
    fun pk sk hmem => correctAt_publicPSF_of_honestKey hn hσ hβ pk sk (hkeys pk sk hmem)
  exact euf_cma_collision_security p prims Salt hr qSign qHash maxAttempts ε_step pRej hε hRej0
    hRej1 εpp adv publicAttempt (publicPSF p) (fun _ _ => rfl) (fun _ => rfl) hCorrect
    publicDomainSample
    (fun pk sk hmem => evalDistEq_publicDomainSample p pk sk (hCorrect pk sk hmem)) hAttempt
    hRej (idealAttemptResamples_publicAttempt p hr) hQ hGuess

/-- **EUF-CMA bound at Falcon-512 at the public ideal sampler**:
`euf_cma_collision_security_publicPSF` with `σ² 2^κ / σmin² ≤ ⌊β²⌋` discharged, for every
primitive bundle. Conditional on `HonestKeys`, the query bound, `attemptTransport … ε_step`,
`attemptRejectBound … pRej` with `pRej < 1` (`exists_attemptRejectBound_publicAttempt` with
`falcon512_correctAt_publicPSF` gives one) and `idealSamplerGuessBound … εpp`, as there. -/
theorem falcon512_euf_cma_collision_security_publicPSF (prims : Primitives falcon512)
    (Salt : Type) [DecidableEq Salt] [SampleableType Salt] [Fintype Salt] [Nonempty Salt]
    (hr : GenerableRelation (PublicKey falcon512) (SecretKey falcon512) (validKeyPair falcon512))
    (hkeys : HonestKeys falcon512 hr) (qSign qHash maxAttempts : ℕ) (ε_step pRej : ℝ)
    (hε : 0 ≤ ε_step) (hRej0 : 0 ≤ pRej) (hRej1 : pRej < 1) (εpp : ℝ≥0∞)
    (adv : SignatureAlg.UnforgeableAdversary
      (falconRetrySignatureAlg falcon512 prims Salt maxAttempts hr))
    (hAttempt : attemptTransport falcon512 prims hr publicAttempt ε_step)
    (hRej : attemptRejectBound falcon512 hr publicAttempt pRej)
    (hQ : ∀ pk, GPVHashAndSign.signHashQueryBound
      (M := List Byte) (Salt := Salt) (Range := Rq falcon512.n)
      (S' := Salt × (Rq falcon512.n × Rq falcon512.n))
      (α := List Byte × (Salt × (Rq falcon512.n × Rq falcon512.n))) (oa := adv.main pk)
      (qSign := qSign) (qHash := qHash))
    (hGuess : idealSamplerGuessBound falcon512 hr (publicPSF falcon512) εpp) :
    SignatureAlg.unforgeableAdvantage
        (GPVHashAndSign.runtime (Range := Rq falcon512.n) (List Byte) Salt) adv ≤
      SIS.advantage (ntruPSFCollisionProblem falcon512 prims hr)
          (GPVHashAndSign.reduction (publicPSF falcon512) hr (List Byte) Salt
            (GPVHashAndSign.appendForgeQuery (publicPSF falcon512) hr (List Byte) Salt
              ⟨adv.main⟩)
            publicDomainSample) +
        ((qSign + (qHash + 1) : ℕ) : ℝ≥0∞) * εpp +
        GPVHashAndSign.collisionBound Salt qSign (qHash + 1) +
        ENNReal.ofReal (qSign * (ε_step / (1 - pRej) + pRej ^ maxAttempts)) :=
  euf_cma_collision_security_publicPSF falcon512_two_mul_two_pow_fftDepth prims
    falcon512_sigmaMin_pos falcon512_radius_le Salt hr hkeys qSign qHash maxAttempts ε_step pRej
    hε hRej0 hRej1 εpp adv hAttempt hRej hQ hGuess

/-- **EUF-CMA bound at Falcon-1024 at the public ideal sampler**:
`euf_cma_collision_security_publicPSF` with `σ² 2^κ / σmin² ≤ ⌊β²⌋` discharged, for every
primitive bundle. Conditional on `HonestKeys`, the query bound, `attemptTransport … ε_step`,
`attemptRejectBound … pRej` with `pRej < 1` (`exists_attemptRejectBound_publicAttempt` with
`falcon1024_correctAt_publicPSF` gives one) and `idealSamplerGuessBound … εpp`, as there. -/
theorem falcon1024_euf_cma_collision_security_publicPSF (prims : Primitives falcon1024)
    (Salt : Type) [DecidableEq Salt] [SampleableType Salt] [Fintype Salt] [Nonempty Salt]
    (hr : GenerableRelation (PublicKey falcon1024) (SecretKey falcon1024)
      (validKeyPair falcon1024))
    (hkeys : HonestKeys falcon1024 hr) (qSign qHash maxAttempts : ℕ) (ε_step pRej : ℝ)
    (hε : 0 ≤ ε_step) (hRej0 : 0 ≤ pRej) (hRej1 : pRej < 1) (εpp : ℝ≥0∞)
    (adv : SignatureAlg.UnforgeableAdversary
      (falconRetrySignatureAlg falcon1024 prims Salt maxAttempts hr))
    (hAttempt : attemptTransport falcon1024 prims hr publicAttempt ε_step)
    (hRej : attemptRejectBound falcon1024 hr publicAttempt pRej)
    (hQ : ∀ pk, GPVHashAndSign.signHashQueryBound
      (M := List Byte) (Salt := Salt) (Range := Rq falcon1024.n)
      (S' := Salt × (Rq falcon1024.n × Rq falcon1024.n))
      (α := List Byte × (Salt × (Rq falcon1024.n × Rq falcon1024.n))) (oa := adv.main pk)
      (qSign := qSign) (qHash := qHash))
    (hGuess : idealSamplerGuessBound falcon1024 hr (publicPSF falcon1024) εpp) :
    SignatureAlg.unforgeableAdvantage
        (GPVHashAndSign.runtime (Range := Rq falcon1024.n) (List Byte) Salt) adv ≤
      SIS.advantage (ntruPSFCollisionProblem falcon1024 prims hr)
          (GPVHashAndSign.reduction (publicPSF falcon1024) hr (List Byte) Salt
            (GPVHashAndSign.appendForgeQuery (publicPSF falcon1024) hr (List Byte) Salt
              ⟨adv.main⟩)
            publicDomainSample) +
        ((qSign + (qHash + 1) : ℕ) : ℝ≥0∞) * εpp +
        GPVHashAndSign.collisionBound Salt qSign (qHash + 1) +
        ENNReal.ofReal (qSign * (ε_step / (1 - pRej) + pRej ^ maxAttempts)) :=
  euf_cma_collision_security_publicPSF falcon1024_two_mul_two_pow_fftDepth prims
    falcon1024_sigmaMin_pos falcon1024_radius_le Salt hr hkeys qSign qHash maxAttempts ε_step pRej
    hε hRej0 hRej1 εpp adv hAttempt hRej hQ hGuess

end Falcon

end
