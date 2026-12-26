/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module

public import LatticeCrypto.MLKEM.KPKE
public import LatticeCrypto.MLKEM.Correctness.NoiseIdentity
public import LatticeCrypto.MLKEM.Correctness.FailureCertificate.MLKEM512
public import LatticeCrypto.MLKEM.Correctness.FailureCertificate.MLKEM768
public import LatticeCrypto.MLKEM.Correctness.FailureCertificate.MLKEM1024
public import LatticeCrypto.MLKEM.Concrete.NTT
public import VCVio.CryptoFoundations.FujisakiOkamoto.Defs

/-!
# K-PKE δ-correctness from a per-coefficient failure premise

This module bounds the expected-maximum decryption-failure probability `δ` of the concrete ML-KEM
K-PKE `KPKE.asExplicitCoins` by a per-coefficient premise, `KPKE.CoefficientFailureBound`. Here
`δ` is the one in the `deltaCorrect` predicate of `AsymmEncAlg.ExplicitCoins`: the expectation over
the key pair of the failure probability of the worst message under fresh uniform coins. The module
then takes the premise at the counts computed in `FailureCertificate` for the three ML-KEM
parameter sets.

## Main definitions

* `KPKE.noiseOf`: the decryption noise polynomial for a key seed, coins, and an additive term.
* `KPKE.coeffFails`: the event that one coefficient of one message bit decodes wrongly.
* `KPKE.coeffFailProb`: the probability of `KPKE.coeffFails` over the coins for a fixed seed.
* `KPKE.CoefficientFailureBound`: the premise, bounding the two bit-specific failure probabilities
  of each coefficient over uniform seed and coins by given fractions `F₀/D` and `F₁/D`.

## Main statements

* `KPKE.deltaCorrect_of_coefficientFailureBound`: the premise gives `deltaCorrect δ` for any
  `δ` at least `256 · (F₀/D + F₁/D)`.
* `KPKE.deltaCorrect_mlkem512`, `KPKE.deltaCorrect_mlkem768`, `KPKE.deltaCorrect_mlkem1024`:
  the same at each ML-KEM parameter set, with `δ = 2 · fips203FailureBound E`, given the
  premise at that set.

## Status of the premise

`KPKE.CoefficientFailureBound` is an **unproved** premise about the given `prims`. It bounds, for
each coefficient, the two bit-specific failure probabilities over uniform seed and coins by the
computed fractions. It asserts no independence and no equality of distributions. The comparison with
the computed fractions is not derived here from a noise model, a compression heuristic, or the
ML-KEM definitions.

## Comparison with FIPS 203

The bounds `2 · fips203FailureBound E` are twice the numerical thresholds in FIPS 203, Table 1. The
factor two comes from adding the failure probabilities of both bit values, which gives a bound for
every message. Table 1 gives decapsulation failure rates of ML-KEM. The results here concern
decryption failure of K-PKE and do not prove a decapsulation failure rate.

## References

The approach (decryption-failure bounds from the coefficient distributions of the noise) follows
Barbosa et al. and the BAIF `secure-messaging` development (`Beneficial-AI-Foundation/
secure-messaging` at `ce61ea080e33`); the code here is written independently.
-/

public section

open scoped ENNReal
open MeasureTheory
open MLKEM.Concrete
open MLKEM.Correctness.FailureCertificate
open MLKEM.Correctness.CoefficientModel

namespace MLKEM
namespace KPKE

variable {params : Params}

/-! ## Coefficient access -/

/-- Coefficient of a sum of ring elements. -/
theorem get_add_rq (a b : Rq) (i : Fin ringDegree) : (a + b).get i = a.get i + b.get i :=
  LatticeCrypto.NegacyclicRing.coeff_add coeffRing a b i

/-- Coefficient of a difference of ring elements. -/
theorem get_sub_rq (a b : Rq) (i : Fin ringDegree) : (a - b).get i = a.get i - b.get i :=
  LatticeCrypto.NegacyclicRing.coeff_sub coeffRing a b i

/-- Coefficient of the compression `compress 1` under the concrete encoding. -/
theorem compress1_get (x : Rq) (i : Fin ringDegree) :
    ((concreteEncoding params).compress1 x).get i = compress 1 (x.get i) := by
  simp only [concreteEncoding, compressPoly, Vector.get_eq_getElem]
  exact Vector.getElem_map (f := compress 1) (xs := x) i.isLt

/-- Coefficient of the decompression `decompress 1` under the concrete encoding. -/
theorem decompress1_get (x : Rq) (i : Fin ringDegree) :
    ((concreteEncoding params).decompress1 x).get i = decompress 1 (x.get i) := by
  simp only [concreteEncoding, decompressPoly, Vector.get_eq_getElem]
  exact Vector.getElem_map (f := decompress 1) (xs := x) i.isLt

/-! ## Single-coefficient noise model -/

/-- The polynomial whose coefficient `i` is `decompress 1 b` and whose other coefficients vanish. -/
@[expose] def unitMu (i : Fin ringDegree) (b : Coeff) : Rq :=
  Vector.ofFn fun j => if j = i then decompress 1 b else 0

/-- Decryption noise for key seed `d`, encryption coins `r`, and an additive term `μ` added to
the `v`-part of the decryption. The seed fixes `Â`, `s`, `e` and the coins fix `y`, `e₁`, `e₂`,
sampled exactly as `keygenFromSeed` and `encrypt` sample them. -/
@[expose] noncomputable def noiseOf (ring : NTTRingOps)
    (prims : Primitives params (concreteEncoding params)) (d : Seed32) (r : Coins) (μ : Rq) :
    Rq :=
  let ρσ := prims.gKeygen d
  let aHat := prims.publicMatrix ρσ.1
  let s := prims.sampleVecEta1 ρσ.2 0
  let e := prims.sampleVecEta1 ρσ.2 params.k
  let tHat := ring.matVecMul aHat (ring.nttVec s) + ring.nttVec e
  let y := prims.sampleVecEta1 r 0
  let e1 := prims.sampleVecEta2 r params.k
  let e2 := prims.prfEta2 r (2 * params.k)
  noisePoly (concreteEncoding params) s e y e1 e2 (cipherU ring aHat y e1)
    (cipherV ring tHat y e2 + μ)

/-- `roundingV` of the concrete encoding acts coefficientwise. -/
theorem roundingV_concrete_get (v : Rq) (i : Fin ringDegree) :
    (roundingV (concreteEncoding params) v).get i =
      decompress params.dv (compress params.dv (v.get i)) - v.get i := by
  unfold roundingV
  rw [get_sub_rq]
  congr 1
  simp only [concreteEncoding, compressPoly, decompressPoly, Vector.get_eq_getElem]
  rw [Vector.getElem_map]
  exact congrArg (decompress params.dv)
    (Vector.getElem_map (f := compress params.dv) (xs := v) i.isLt)

/-- Coefficient `i` of the noise polynomial depends on the `v`-argument only through coefficient
`i`. -/
theorem noisePoly_get_eq_of_get_eq (s e y e1 : RqVec params.k) (e2 : Rq) (u : RqVec params.k)
    (v v' : Rq) (i : Fin ringDegree) (h : v.get i = v'.get i) :
    (noisePoly (concreteEncoding params) s e y e1 e2 u v).get i =
      (noisePoly (concreteEncoding params) s e y e1 e2 u v').get i := by
  have hdiff : noisePoly (concreteEncoding params) s e y e1 e2 u v -
      noisePoly (concreteEncoding params) s e y e1 e2 u v' =
      roundingV (concreteEncoding params) v - roundingV (concreteEncoding params) v' := by
    unfold noisePoly
    abel
  have h1 : (roundingV (concreteEncoding params) v).get i =
      (roundingV (concreteEncoding params) v').get i := by
    rw [roundingV_concrete_get, roundingV_concrete_get, h]
  have hget : (noisePoly (concreteEncoding params) s e y e1 e2 u v -
      noisePoly (concreteEncoding params) s e y e1 e2 u v').get i =
      (roundingV (concreteEncoding params) v - roundingV (concreteEncoding params) v').get i := by
    rw [hdiff]
  rw [get_sub_rq, get_sub_rq, h1, sub_self] at hget
  exact sub_eq_zero.1 hget

/-- The noise coefficient `i` depends on the additive term `μ` only through `μ.get i`. -/
theorem noiseOf_get_eq_of_get_eq (ring : NTTRingOps)
    (prims : Primitives params (concreteEncoding params)) (d : Seed32) (r : Coins) (μ μ' : Rq)
    (i : Fin ringDegree) (h : μ.get i = μ'.get i) :
    (noiseOf ring prims d r μ).get i = (noiseOf ring prims d r μ').get i := by
  simp only [noiseOf]
  apply noisePoly_get_eq_of_get_eq
  rw [get_add_rq, get_add_rq, h]

/-- Coefficient `i` of `unitMu i b` is `decompress 1 b`. -/
theorem unitMu_get_self (i : Fin ringDegree) (b : Coeff) :
    (unitMu i b).get i = decompress 1 b := by
  simp [unitMu]

/-- The event that coefficient `i` of a single message bit `b` decodes wrongly, for key seed
`d` and coins `r`. Only the `i`-th coefficient of the additive term is nonzero. -/
@[expose] def coeffFails (ring : NTTRingOps) (prims : Primitives params (concreteEncoding params))
    (d : Seed32) (r : Coins) (i : Fin ringDegree) (b : Coeff) : Prop :=
  compress 1 (decompress 1 b + (noiseOf ring prims d r (unitMu i b)).get i) ≠ b

/-- The decoded message of the decryption of `encrypt` of `msg`, computed from the seed `d`
and the coins `r`, before comparing with `msg`. -/
@[expose] noncomputable def decryptBits (ring : NTTRingOps)
    (prims : Primitives params (concreteEncoding params))
    (d : Seed32) (r : Coins) (msg : Message) : Message :=
  (concreteEncoding params).byteEncode1 ((concreteEncoding params).compress1
    ((concreteEncoding params).decompress1 ((concreteEncoding params).byteDecode1 msg) +
      noiseOf ring prims d r ((concreteEncoding params).decompress1
        ((concreteEncoding params).byteDecode1 msg))))

/-! ## Identification of the decryption output -/

/-- Decryption of the encryption of `msg` under the key generated from seed `d` equals
`decryptBits`. -/
theorem decrypt_encrypt_eq_decryptBits (ring : NTTRingOps) [NTTRingLaws ring]
    (hL : (concreteEncoding params).Laws)
    (prims : Primitives params (concreteEncoding params)) (d : Seed32) (r : Coins)
    (msg : Message) :
    decrypt ring (concreteEncoding params)
      (keygenFromSeed ring (concreteEncoding params) prims d).2
      (encrypt ring (concreteEncoding params) prims
        (keygenFromSeed ring (concreteEncoding params) prims d).1 msg r) =
      decryptBits ring prims d r msg := by
  rw [decrypt_eq_byteEncode1_compress1_decryptPoly]
  unfold decryptBits
  congr 2
  simp only [keygenFromSeed, keygenCore, encrypt, noiseOf]
  rw [(concreteEncoding params).byteDecode12Vec_byteEncode12Vec]
  exact decryptPoly_eq_decompress1_add_noise ring (concreteEncoding params) hL _ _ _ _ _ _ _

/-! ## Coefficient extraction from a failing message -/

/-- If the decoded output differs from `msg`, some coefficient of the compressed value differs
from the corresponding coefficient of the encoded message. -/
theorem exists_coeff_ne_of_byteEncode1_ne (hL : (concreteEncoding params).Laws) (x : Rq)
    (msg : Message)
    (h : (concreteEncoding params).byteEncode1 ((concreteEncoding params).compress1 x) ≠ msg) :
    ∃ i : Fin ringDegree, ((concreteEncoding params).compress1 x).get i ≠
      ((concreteEncoding params).byteDecode1 msg).get i := by
  by_contra hall
  simp only [not_exists, ne_eq, not_not] at hall
  apply h
  have hx : (concreteEncoding params).compress1 x = (concreteEncoding params).byteDecode1 msg :=
    LatticeCrypto.Poly.ext_get_eq hall
  rw [hx, hL.byteEncode1_byteDecode1]

/-- A coefficient whose value has `val < 2` is `0` or `1`. -/
theorem coeff_eq_zero_or_one (x : Coeff) (hx : x.val < 2) : x = 0 ∨ x = 1 := by
  have hv : x.val = 0 ∨ x.val = 1 := by omega
  rcases hv with h | h
  · left
    rw [← ZMod.natCast_zmod_val x, h]
    simp
  · right
    rw [← ZMod.natCast_zmod_val x, h]
    simp

/-- A decryption failure of `msg` produces a failing coefficient event at a coefficient of the
bit of `msg`. -/
theorem exists_coeffFails_of_decryptBits_ne (ring : NTTRingOps)
    (hL : (concreteEncoding params).Laws)
    (prims : Primitives params (concreteEncoding params)) (d : Seed32) (r : Coins) (msg : Message)
    (h : decryptBits ring prims d r msg ≠ msg) :
    ∃ i : Fin ringDegree,
      coeffFails ring prims d r i (((concreteEncoding params).byteDecode1 msg).get i) := by
  unfold decryptBits at h
  obtain ⟨i, hi⟩ := exists_coeff_ne_of_byteEncode1_ne hL _ msg h
  refine ⟨i, ?_⟩
  have hloc : (noiseOf ring prims d r ((concreteEncoding params).decompress1
      ((concreteEncoding params).byteDecode1 msg))).get i =
      (noiseOf ring prims d r
        (unitMu i (((concreteEncoding params).byteDecode1 msg).get i))).get i :=
    noiseOf_get_eq_of_get_eq ring prims d r _ _ i (by
      rw [decompress1_get, unitMu_get_self])
  unfold coeffFails
  rw [← hloc]
  rw [compress1_get, get_add_rq, decompress1_get] at hi
  exact hi

/-! ## Probability layer -/

/-- The probability that coefficient `i` of bit value `b` fails, for a fixed key seed `d`. -/
@[expose] noncomputable def coeffFailProb (ring : NTTRingOps)
    (prims : Primitives params (concreteEncoding params)) (i : Fin ringDegree) (b : Coeff)
    (d : Seed32) : ℝ≥0∞ :=
  prEvent (do
    let r ← $ᵗ Coins
    pure (coeffFails ring prims d r i b))

/-- The probability of a predicate after a uniform draw is the integral of its indicator over
the draw's distribution. -/
theorem prEvent_uniform_eq_lintegral {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (mx : ProbComp α) (P : α → Prop) [DecidablePred P] :
    prEvent (do
      let x ← mx
      pure (P x)) = ∫⁻ x, (if P x then 1 else 0) ∂evalDist mx := by
  rw [prEvent_bind_of_discrete]
  simp only [prEvent_pure_prop]

/-- The `Pr{let r ← mx}[P r]` notation denotes the probability of the explicit `do`-block that
ends in `pure (P r)`. -/
theorem prEvent_draw_eq_bind {α : Type} (mx : ProbComp α) (P : α → Prop) :
    Pr{let r ← mx}[P r] = prEvent (do
      let r ← mx
      pure (P r)) :=
  congrArg prEvent (bind_pure_comp _ _).symm

/-- The joint probability of a two-stage draw is the integral, over the first draw, of the
probability of the second stage. -/
theorem lintegral_prEvent_bind_eq {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (mx : ProbComp α) (g : α → ProbComp Prop) :
    ∫⁻ x, prEvent (g x) ∂evalDist mx = prEvent (mx >>= g) :=
  (prEvent_bind_of_discrete mx g).symm

/-- For a fixed seed, the decryption-failure probability of a message is at most the sum over
coefficients of the coefficient-failure probabilities at the bit values. -/
theorem prEvent_decryptBits_ne_le (ring : NTTRingOps)
    (hL : (concreteEncoding params).Laws)
    (prims : Primitives params (concreteEncoding params)) (d : Seed32) (msg : Message) :
    prEvent (do
      let r ← $ᵗ Coins
      pure (decryptBits ring prims d r msg ≠ msg)) ≤
      ∑ i : Fin ringDegree, (coeffFailProb ring prims i 0 d + coeffFailProb ring prims i 1 d) := by
  classical
  let : MeasurableSpace Coins := ⊤
  let : DiscreteMeasurableSpace Coins := ⟨fun _ => trivial⟩
  rw [prEvent_uniform_eq_lintegral]
  calc ∫⁻ r, (if decryptBits ring prims d r msg ≠ msg then (1 : ℝ≥0∞) else 0)
        ∂evalDist ($ᵗ Coins)
      ≤ ∫⁻ r, ∑ i : Fin ringDegree,
          (if coeffFails ring prims d r i (((concreteEncoding params).byteDecode1 msg).get i)
            then (1 : ℝ≥0∞) else 0) ∂evalDist ($ᵗ Coins) := by
        refine lintegral_mono fun r => ?_
        by_cases h : decryptBits ring prims d r msg = msg
        · simp [h]
        · obtain ⟨i, hi⟩ := exists_coeffFails_of_decryptBits_ne ring hL prims d r msg h
          calc (if decryptBits ring prims d r msg ≠ msg then (1 : ℝ≥0∞) else 0) = 1 := by
                simp [h]
            _ = (if coeffFails ring prims d r i (((concreteEncoding params).byteDecode1 msg).get i)
                  then (1 : ℝ≥0∞) else 0) := by simp [hi]
            _ ≤ _ := Finset.single_le_sum
                (f := fun j => if coeffFails ring prims d r j
                    (((concreteEncoding params).byteDecode1 msg).get j)
                  then (1 : ℝ≥0∞) else 0)
                (fun _ _ => zero_le) (Finset.mem_univ i)
    _ = ∑ i : Fin ringDegree, ∫⁻ r,
          (if coeffFails ring prims d r i (((concreteEncoding params).byteDecode1 msg).get i)
            then (1 : ℝ≥0∞) else 0) ∂evalDist ($ᵗ Coins) :=
        lintegral_finsetSum _ fun _ _ => Measurable.of_discrete
    _ = ∑ i : Fin ringDegree, prEvent (do
          let r ← $ᵗ Coins
          pure (coeffFails ring prims d r i
            (((concreteEncoding params).byteDecode1 msg).get i))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [prEvent_uniform_eq_lintegral]
    _ = ∑ i : Fin ringDegree, coeffFailProb ring prims i
          (((concreteEncoding params).byteDecode1 msg).get i) d := rfl
    _ ≤ ∑ i : Fin ringDegree,
          (coeffFailProb ring prims i 0 d + coeffFailProb ring prims i 1 d) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rcases coeff_eq_zero_or_one _ (by
          simpa using (byteDecode1_get_val_lt_two params msg i)) with h | h
        · rw [h]; exact le_self_add
        · rw [h]; exact le_add_self

/-! ## Failure premise -/

/-- Per-coefficient decryption-failure premise for the concrete K-PKE at the ring `ring` and
primitives `prims`, with counts `D` (total noise mass) and `F₀`, `F₁` (failing masses for bit `0`
and bit `1`).

Fix a coefficient `i` and a bit `b`. The probability over a uniform seed `d` and uniform coins `r`
that coefficient `i` decodes wrongly at bit `b` is at most `F_b / D`.

This premise is **unproved** at the computed counts. It bounds only these failure probabilities, for
the given `prims`. It asserts no independence and no equality of distributions. The comparison is
not derived from a noise model, a compression heuristic, or the ML-KEM definitions in Lean, and the
numerical certificates do not establish it. -/
@[expose] def CoefficientFailureBound (ring : NTTRingOps)
    (prims : Primitives params (concreteEncoding params)) (D F0 F1 : ℕ) : Prop :=
  ∀ i : Fin ringDegree,
    prEvent (do
      let d ← $ᵗ Seed32
      let r ← $ᵗ Coins
      pure (coeffFails ring prims d r i 0)) ≤ (F0 : ℝ≥0∞) / (D : ℝ≥0∞) ∧
    prEvent (do
      let d ← $ᵗ Seed32
      let r ← $ᵗ Coins
      pure (coeffFails ring prims d r i 1)) ≤ (F1 : ℝ≥0∞) / (D : ℝ≥0∞)

/-- For a fixed seed, the supremum over messages of the decryption-failure probability is at
most the sum over coefficients of the coefficient-failure probabilities at both bit values. -/
theorem iSup_decrypt_fail_le (ring : NTTRingOps) [NTTRingLaws ring]
    (hL : (concreteEncoding params).Laws)
    (prims : Primitives params (concreteEncoding params)) (d : Seed32) :
    (⨆ msg : Message, Pr{let r ← $ᵗ Coins}[(asExplicitCoins params ring
        (concreteEncoding params) prims).decrypt
        (keygenFromSeed ring (concreteEncoding params) prims d).2
        ((asExplicitCoins params ring (concreteEncoding params) prims).encrypt
          (keygenFromSeed ring (concreteEncoding params) prims d).1 msg r) ≠ some msg]) ≤
      ∑ i : Fin ringDegree, (coeffFailProb ring prims i 0 d + coeffFailProb ring prims i 1 d) := by
  refine iSup_le fun msg => ?_
  refine (le_of_eq (prEvent_draw_eq_bind _ _)).trans ?_
  simp only [asExplicitCoins, ne_eq, Option.some.injEq,
    decrypt_encrypt_eq_decryptBits ring hL prims]
  exact prEvent_decryptBits_ne_le ring hL prims d msg

/-- Under the per-coefficient premise, the expectation over the key pair of the worst-message K-PKE
decryption-failure probability, with fresh uniform coins, is at most `256 · (F₀ / D + F₁ / D)`. So
`deltaCorrect` holds for every bound at least that large. The factor `256` is the union over the
coefficients, and the sum of the two fractions covers both bit values. -/
theorem deltaCorrect_of_coefficientFailureBound (ring : NTTRingOps) [NTTRingLaws ring]
    (hL : (concreteEncoding params).Laws)
    (prims : Primitives params (concreteEncoding params)) (D F0 F1 : ℕ)
    (h : CoefficientFailureBound ring prims D F0 F1) (δ : ℝ≥0∞)
    (hδ : (ringDegree : ℝ≥0∞) * ((F0 : ℝ≥0∞) / (D : ℝ≥0∞) + (F1 : ℝ≥0∞) / (D : ℝ≥0∞)) ≤ δ) :
    (asExplicitCoins params ring (concreteEncoding params) prims).deltaCorrect δ := by
  have hkg : (asExplicitCoins params ring (concreteEncoding params) prims).keygen =
      (fun d => keygenFromSeed ring (concreteEncoding params) prims d) <$> ($ᵗ Seed32) := by
    simp [asExplicitCoins, map_eq_bind_pure_comp]
  let : MeasurableSpace Seed32 := ⊤
  let : DiscreteMeasurableSpace Seed32 := ⟨fun _ => trivial⟩
  let : MeasurableSpace (PublicKey params (concreteEncoding params) ×
      SecretKey params (concreteEncoding params)) := ⊤
  let : DiscreteMeasurableSpace (PublicKey params (concreteEncoding params) ×
      SecretKey params (concreteEncoding params)) := ⟨fun _ => trivial⟩
  have hcoeff : ∀ (i : Fin ringDegree) (b : Coeff),
      ∫⁻ d, coeffFailProb ring prims i b d ∂evalDist ($ᵗ Seed32) =
        prEvent (do
          let d ← $ᵗ Seed32
          let r ← $ᵗ Coins
          pure (coeffFails ring prims d r i b)) := by
    intro i b
    unfold coeffFailProb
    exact lintegral_prEvent_bind_eq ($ᵗ Seed32)
      (fun d => do
        let r ← $ᵗ Coins
        pure (coeffFails ring prims d r i b))
  have hint : ∀ i : Fin ringDegree,
      ∫⁻ d, (coeffFailProb ring prims i 0 d + coeffFailProb ring prims i 1 d)
        ∂evalDist ($ᵗ Seed32) ≤ (F0 : ℝ≥0∞) / (D : ℝ≥0∞) + (F1 : ℝ≥0∞) / (D : ℝ≥0∞) := by
    intro i
    rw [lintegral_add_left Measurable.of_discrete, hcoeff, hcoeff]
    exact add_le_add (h i).1 (h i).2
  unfold AsymmEncAlg.ExplicitCoins.deltaCorrect
  dsimp only
  rw [hkg]
  refine (le_of_eq (lintegral_evalDist_map_of_discrete _ _ _)).trans (le_trans ?_ hδ)
  refine (lintegral_mono fun d => iSup_decrypt_fail_le ring hL prims d).trans ?_
  refine (le_of_eq (lintegral_finsetSum _ fun _ _ => Measurable.of_discrete)).trans ?_
  calc ∑ i : Fin ringDegree, ∫⁻ d, (coeffFailProb ring prims i 0 d + coeffFailProb ring prims i 1 d)
        ∂evalDist ($ᵗ Seed32)
      ≤ ∑ _i : Fin ringDegree, ((F0 : ℝ≥0∞) / (D : ℝ≥0∞) + (F1 : ℝ≥0∞) / (D : ℝ≥0∞)) :=
        Finset.sum_le_sum fun i _ => hint i
    _ = (ringDegree : ℝ≥0∞) * ((F0 : ℝ≥0∞) / (D : ℝ≥0∞) + (F1 : ℝ≥0∞) / (D : ℝ≥0∞)) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_add]

/-- Splitting a sum of two failure fractions over a common denominator. -/
theorem mul_add_div_eq_of_add (k a b D : ℝ≥0∞) : k * (a / D + b / D) = k * (a + b) / D := by
  simp only [div_eq_mul_inv]
  ring

/-- ML-KEM-512 K-PKE δ-correctness: `deltaCorrect` with `δ = 2 · 2^(-694/5)`, given the
per-coefficient premise at the ML-KEM-512 noise counts. The bound is twice the numerical threshold
in FIPS 203, Table 1. It concerns K-PKE decryption with fresh uniform coins, not the decapsulation
failure rate of ML-KEM. -/
theorem deltaCorrect_mlkem512
    (prims : Primitives mlkem512 (concreteEncoding mlkem512))
    (hModel : CoefficientFailureBound concreteNTTRingOps prims (noiseTotal 2 3 2 10 4)
      (failBitMass 17300 0 packed512) (failBitMass 17300 1 packed512)) :
    (asExplicitCoins mlkem512 concreteNTTRingOps (concreteEncoding mlkem512) prims).deltaCorrect
      (2 * fips203FailureBound 694) := by
  have : NTTRingLaws concreteNTTRingOps := concreteNTTRingLaws
  have hL : (concreteEncoding mlkem512).Laws :=
    concreteEncodingLaws mlkem512 (by decide) (by decide) (by decide) (by decide)
  refine deltaCorrect_of_coefficientFailureBound concreteNTTRingOps hL prims _ _ _ hModel _ ?_
  refine le_trans (le_of_eq ?_) failureRatio512
  have hrd : ((ringDegree : ℕ) : ℝ≥0∞) = ((256 : ℕ) : ℝ≥0∞) := by simp [ringDegree]
  have hF : ((failMass 17300 packed512 : ℕ) : ℝ≥0∞) =
      (failBitMass 17300 0 packed512 : ℝ≥0∞) + (failBitMass 17300 1 packed512 : ℝ≥0∞) := by
    rw [failMass, Nat.cast_add]
  rw [hrd, mul_add_div_eq_of_add, hF]

/-- ML-KEM-768 K-PKE δ-correctness: `deltaCorrect` with `δ = 2 · 2^(-824/5)`, given the
per-coefficient premise at the ML-KEM-768 noise counts. The bound is twice the numerical threshold
in FIPS 203, Table 1. It concerns K-PKE decryption with fresh uniform coins, not the decapsulation
failure rate of ML-KEM. -/
theorem deltaCorrect_mlkem768
    (prims : Primitives mlkem768 (concreteEncoding mlkem768))
    (hModel : CoefficientFailureBound concreteNTTRingOps prims (noiseTotal 3 2 2 10 4)
      (failBitMass 21300 0 packed768) (failBitMass 21300 1 packed768)) :
    (asExplicitCoins mlkem768 concreteNTTRingOps (concreteEncoding mlkem768) prims).deltaCorrect
      (2 * fips203FailureBound 824) := by
  have : NTTRingLaws concreteNTTRingOps := concreteNTTRingLaws
  have hL : (concreteEncoding mlkem768).Laws :=
    concreteEncodingLaws mlkem768 (by decide) (by decide) (by decide) (by decide)
  refine deltaCorrect_of_coefficientFailureBound concreteNTTRingOps hL prims _ _ _ hModel _ ?_
  refine le_trans (le_of_eq ?_) failureRatio768
  have hrd : ((ringDegree : ℕ) : ℝ≥0∞) = ((256 : ℕ) : ℝ≥0∞) := by simp [ringDegree]
  have hF : ((failMass 21300 packed768 : ℕ) : ℝ≥0∞) =
      (failBitMass 21300 0 packed768 : ℝ≥0∞) + (failBitMass 21300 1 packed768 : ℝ≥0∞) := by
    rw [failMass, Nat.cast_add]
  rw [hrd, mul_add_div_eq_of_add, hF]

/-- ML-KEM-1024 K-PKE δ-correctness: `deltaCorrect` with `δ = 2 · 2^(-874/5)`, given the
per-coefficient premise at the ML-KEM-1024 noise counts. The bound is twice the numerical threshold
in FIPS 203, Table 1. It concerns K-PKE decryption with fresh uniform coins, not the decapsulation
failure rate of ML-KEM. -/
theorem deltaCorrect_mlkem1024
    (prims : Primitives mlkem1024 (concreteEncoding mlkem1024))
    (hModel : CoefficientFailureBound concreteNTTRingOps prims (noiseTotal 4 2 2 11 5)
      (failBitMass 28400 0 packed1024) (failBitMass 28400 1 packed1024)) :
    (asExplicitCoins mlkem1024 concreteNTTRingOps (concreteEncoding mlkem1024) prims).deltaCorrect
      (2 * fips203FailureBound 874) := by
  have : NTTRingLaws concreteNTTRingOps := concreteNTTRingLaws
  have hL : (concreteEncoding mlkem1024).Laws :=
    concreteEncodingLaws mlkem1024 (by decide) (by decide) (by decide) (by decide)
  refine deltaCorrect_of_coefficientFailureBound concreteNTTRingOps hL prims _ _ _ hModel _ ?_
  refine le_trans (le_of_eq ?_) failureRatio1024
  have hrd : ((ringDegree : ℕ) : ℝ≥0∞) = ((256 : ℕ) : ℝ≥0∞) := by simp [ringDegree]
  have hF : ((failMass 28400 packed1024 : ℕ) : ℝ≥0∞) =
      (failBitMass 28400 0 packed1024 : ℝ≥0∞) + (failBitMass 28400 1 packed1024 : ℝ≥0∞) := by
    rw [failMass, Nat.cast_add]
  rw [hrd, mul_add_div_eq_of_add, hF]

end KPKE
end MLKEM
