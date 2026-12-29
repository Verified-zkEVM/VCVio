/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module
public import LatticeCrypto.MLKEM.KPKE
public import LatticeCrypto.MLKEM.SecurityMLWE
public import VCVio.CryptoFoundations.AsymmEncAlg.INDCPA.GenericLift
public import VCVio.CryptoFoundations.AsymmEncAlg.INDCPA.OneTimeInterface
public import VCVio.OracleComp.QueryTracking.QueryBound.Exact

/-!
# IND-CPA security of the ideal K-PKE

This file defines the ideal K-PKE, a variant of the public-key encryption component of ML-KEM
(FIPS 203 Algorithms 13 and 14) in which the public matrix `Â` is uniform and part of the public
key, and the secret and noise vectors are drawn from CBD_η directly. FIPS 203 expands the matrix
from a seed with SampleNTT and derives the noise from seeds with PRF_η. The scheme calls the
key relation `KPKE.keygenCore` and the ciphertext computation `KPKE.encryptCore` that
`KPKE.keygenFromSeed` and `KPKE.encrypt` use.

Its one-time IND-CPA advantage is bounded by the advantages of two named reductions against the
Module-LWE problems `mlkemMLWEKeys` and `mlkemMLWEEnc`. The proof has three games:

1. The one-time IND-CPA game is the real experiment of `idealKPKE.keysReduction` against
   `mlkemMLWEKeys`.
2. Replacing `t̂` by a uniform vector gives its random experiment, which is the real experiment of
   `idealKPKE.encReduction` against `mlkemMLWEEnc`: the public key carries `ByteEncode_12(t̂)`,
   which encryption decodes back to `t̂`.
3. Replacing the noisy pair `(u, v)` by a uniform pair gives the random experiment of
   `idealKPKE.encReduction`. There the second component `v + μ` is uniform whatever the message,
   so the hidden bit is guessed with probability one half.

The advantages are Boolean biases (twice the textbook advantage), so the bound is
`2 * Adv(keys) + 2 * Adv(enc)`: in textbook terms the distance of the success probability from
one half is at most the sum of the two Module-LWE advantages. No law of the transform operations
`ring` and no law of `encoding` beyond its field `Encoding.byteDecode12Vec_byteEncode12Vec` is
used. The bound holds for every parameter record, so it applies at ML-KEM-768 with the FIPS 203
NTT and encoding (`Concrete.concreteNTTRingOps`, `Concrete.concreteEncoding`) with no further
hypothesis; it says nothing when the Module-LWE problems are easy, for example at `η = 0`.
Nothing here is proved about the seed-expanded K-PKE of FIPS 203.

Against an adversary making at most `q` challenge queries, the hybrid lift
`AsymmEncAlg.IND_CPA_Advantage_le_sum_oneTime_stepAdversary` bounds the IND-CPA advantage by the
sum of the one-time advantages of its `q` step adversaries, and the one-time bound applies to
each.

## Main definitions

* `MLKEM.idealKPKE`: the ideal K-PKE as an `AsymmEncAlg ProbComp`, with its encryption noise
  `MLKEM.idealKPKE.encryptNoise`.
* `MLKEM.idealKPKE.keysReduction`: the reduction to `mlkemMLWEKeys`.
* `MLKEM.idealKPKE.encReduction`: the reduction to `mlkemMLWEEnc`.
* `MLKEM.idealKPKE.keysReductionBody`, `MLKEM.idealKPKE.encReductionBody`: the bodies of the two
  reductions in any monad.
* `MLKEM.idealKPKE.keysReductionOpen`, `MLKEM.idealKPKE.encReductionOpen`: the same bodies as
  open code over `MLKEM.idealKPKE.reductionSpec`, the one-time adversary interface
  `AsymmEncAlg.oneTimeINDCPASpec` with two positions for the hidden bit and the encryption noise.

## Main statements

* `MLKEM.idealKPKE.IND_CPA_OneTime_Advantage_le`: the one-time IND-CPA advantage is at most
  twice the sum of the Module-LWE advantages of the two reductions.
* `MLKEM.idealKPKE.IND_CPA_Advantage_le_sum`: against an adversary making at most `q` challenge
  queries, the IND-CPA advantage is at most the sum of these bounds over the step adversaries
  `AsymmEncAlg.IND_CPA_stepAdversary adversary k`, `k < q`.
* `MLKEM.idealKPKE.keysReductionOpen_eval`, `MLKEM.idealKPKE.encReductionOpen_eval`: answering
  the adversary queries with `AsymmEncAlg.oneTimeINDCPAImpl` and the bit with
  `uniformSampleImpl` recovers the reductions. The key reduction uses
  `MLKEM.idealKPKE.encryptNoiseImpl` for the noise. The encryption reduction accepts any noise
  handler because it never queries that position (`MLKEM.idealKPKE.encReductionOpen_noNoise`).
* `MLKEM.idealKPKE.keysReductionOpen_exactQueryCount`,
  `MLKEM.idealKPKE.encReductionOpen_exactQueryCount`: every complete path makes four queries
  in the key reduction and three in the encryption reduction.
* `MLKEM.idealKPKE.keysReductionOpen_isTotalQueryBound`,
  `MLKEM.idealKPKE.encReductionOpen_isTotalQueryBound`: four and three are upper bounds
  for every state type, including an empty one.
* `MLKEM.idealKPKE.keysReductionOpen_isQueryBoundP_iff`,
  `MLKEM.idealKPKE.encReductionOpen_isQueryBoundP_iff`: when the adversary's state type is
  nonempty, the least budget for each capability is one, except that the encryption reduction
  needs no noise queries.

## References

* NIST FIPS 203, *Module-Lattice-Based Key-Encapsulation Mechanism Standard* (2024),
  Algorithms 13 and 14.
* R. Avanzi et al., *CRYSTALS-Kyber Algorithm Specifications and Supporting Documentation*
  (version 3.02, 2021), Section 4.4, equation (6): the bound
  `Adv^mlwe_{k,k,η₁} + Adv^mlwer_{k+1,k,η₁,η₂,d_u}`. Its first term is the advantage against
  `mlkemMLWEKeys`; `mlkemMLWEEnc` is its second problem without the compression, which is
  post-processing, so its advantage bounds that of the compressed problem. Section 4.3.1,
  Theorem 1, states the single-`η` form `2 · Adv^mlwe_{k+1,k,η}`, whose factor two counts the
  two game hops.
-/

public section

open OracleComp ENNReal

namespace MLKEM

variable (params : Params) (ring : NTTRingOps) (encoding : Encoding params)

/-- The encryption noise of `idealKPKE`: `y` from `cbdVec params.eta1`, `e₁` from
`cbdVec params.eta2` and `e₂` from `Concrete.cbdSample params.eta2`, the distributions of FIPS 203
Algorithm 14 sampled directly instead of derived from seeds. -/
@[expose] def idealKPKE.encryptNoise : ProbComp (RqVec params.k × RqVec params.k × Rq) := do
  let y ← cbdVec params.eta1 params.k
  let e1 ← cbdVec params.eta2 params.k
  let e2 ← Concrete.cbdSample params.eta2
  return (y, e1, e2)

/-- **The ideal K-PKE.** Key generation samples a uniform matrix `Â` and the secret and error
vectors `s` and `e` from `cbdVec params.eta1`, and applies `KPKE.keygenCore`; the public key is
`Â` with the serialized vector `t̂ = Â ∘ NTT(s) + NTT(e)`. Encryption decodes `t̂`, samples the
noise with `idealKPKE.encryptNoise`, and applies `KPKE.encryptCore`. Decryption is
`KPKE.decrypt`. This is K-PKE (FIPS 203 Algorithms 13 to 15) with the matrix uniform instead
of expanded from a seed and the noise sampled directly instead of derived from seeds. -/
@[expose] def idealKPKE :
    AsymmEncAlg ProbComp Message (TqMatrix params.k params.k × encoding.EncodedTHat)
      (KPKE.SecretKey params encoding) (KPKE.Ciphertext params encoding) where
  keygen := do
    let aHat ← $ᵗ (TqMatrix params.k params.k)
    let s ← cbdVec params.eta1 params.k
    let e ← cbdVec params.eta1 params.k
    let keys := KPKE.keygenCore ring encoding aHat s e
    return ((aHat, keys.1), keys.2)
  encrypt := fun pk msg => do
    let r ← idealKPKE.encryptNoise params
    return KPKE.encryptCore ring encoding pk.1 (encoding.byteDecode12Vec pk.2) r.1 r.2.1 r.2.2 msg
  decrypt := fun sk c => return some (KPKE.decrypt ring encoding sk c)

namespace idealKPKE

variable {params ring encoding}

/-- The challenge phase of `keysReduction` for the hidden bit `b`, in any monad: give the
adversary the public key `pk`, draw the encryption noise with `noise`, encrypt the chosen message
as `idealKPKE` does, and return whether the adversary guessed `b`. -/
@[expose] def keysReductionChallenge {m : Type → Type} [Monad m] {State : Type}
    (ring : NTTRingOps)
    (chooseMessages : TqMatrix params.k params.k × encoding.EncodedTHat →
      m (Message × Message × State))
    (noise : m (RqVec params.k × RqVec params.k × Rq))
    (distinguish : State → KPKE.Ciphertext params encoding → m Bool)
    (pk : TqMatrix params.k params.k × encoding.EncodedTHat) (b : Bool) : m Bool := do
  let z ← chooseMessages pk
  let r ← noise
  let b' ← distinguish z.2.2
    (KPKE.encryptCore ring encoding pk.1 (encoding.byteDecode12Vec pk.2) r.1 r.2.1 r.2.2
      (if b then z.1 else z.2.1))
  return (b == b')

/-- The body of `keysReduction`, in any monad: on a sample `(Â, t̂)`, draw the hidden bit with
`coin` and run `keysReductionChallenge` on the public key `(Â, ByteEncode_12(t̂))`. -/
@[expose] def keysReductionBody {m : Type → Type} [Monad m] {State : Type} (ring : NTTRingOps)
    (chooseMessages : TqMatrix params.k params.k × encoding.EncodedTHat →
      m (Message × Message × State))
    (coin : m Bool) (noise : m (RqVec params.k × RqVec params.k × Rq))
    (distinguish : State → KPKE.Ciphertext params encoding → m Bool)
    (sample : TqMatrix params.k params.k × TqVec params.k) : m Bool := do
  let b ← coin
  keysReductionChallenge ring chooseMessages noise distinguish
    (sample.1, encoding.byteEncode12Vec sample.2) b

/-- The body of `encReduction`, in any monad: on a sample `((Â, t̂), (u, v))`, draw the hidden
bit with `coin`, give the adversary the public key `(Â, ByteEncode_12(t̂))`, form the challenge
ciphertext from `(u, v)` and the chosen message with `KPKE.ciphertextOfUV`, and return whether
the adversary guessed the bit. -/
@[expose] def encReductionBody {m : Type → Type} [Monad m] {State : Type}
    (chooseMessages : TqMatrix params.k params.k × encoding.EncodedTHat →
      m (Message × Message × State))
    (coin : m Bool) (distinguish : State → KPKE.Ciphertext params encoding → m Bool)
    (sample : (TqMatrix params.k params.k × TqVec params.k) × (RqVec params.k × Rq)) :
    m Bool := do
  let b ← coin
  let z ← chooseMessages (sample.1.1, encoding.byteEncode12Vec sample.1.2)
  let b' ← distinguish z.2.2
    (KPKE.ciphertextOfUV encoding sample.2.1 sample.2.2 (if b then z.1 else z.2.1))
  return (b == b')

/-- **The reduction to the key problem.** On a sample `(Â, t̂)` of `mlkemMLWEKeys`, draw a hidden
bit, give the adversary the public key `(Â, ByteEncode_12(t̂))`, encrypt the chosen message as
`idealKPKE` does, and return whether the adversary guessed the bit (`keysReductionBody`). On real
samples this is the one-time IND-CPA game; on uniform samples `t̂` is uniform. -/
@[expose] def keysReduction
    (adv : AsymmEncAlg.IND_CPA_OneTime_Adversary (idealKPKE params ring encoding)) :
    LearningWithErrors.Adversary (mlkemMLWEKeys params ring) := fun sample =>
  keysReductionBody ring adv.chooseMessages ($ᵗ Bool) (encryptNoise params) adv.distinguish sample

/-- **The reduction to the encryption problem.** On a sample `((Â, t̂), (u, v))` of
`mlkemMLWEEnc`, draw a hidden bit, give the adversary the public key `(Â, ByteEncode_12(t̂))`,
form the challenge ciphertext from `(u, v)` and the chosen message with `KPKE.ciphertextOfUV`,
and return whether the adversary guessed the bit (`encReductionBody`). On real samples this is
the one-time IND-CPA game with `t̂` uniform; on uniform samples the ciphertext does not depend on
the message. -/
@[expose] def encReduction
    (adv : AsymmEncAlg.IND_CPA_OneTime_Adversary (idealKPKE params ring encoding)) :
    LearningWithErrors.Adversary (mlkemMLWEEnc params ring) := fun sample =>
  encReductionBody adv.chooseMessages ($ᵗ Bool) adv.distinguish sample

variable (adv : AsymmEncAlg.IND_CPA_OneTime_Adversary (idealKPKE params ring encoding))

/-! ## The three games -/

/-- The one-time IND-CPA game of `idealKPKE` has the distribution of the real experiment of
`keysReduction` against `mlkemMLWEKeys`. -/
theorem evalDist_IND_CPA_OneTime_Game_eq_realExperiment_keysReduction :
    𝒟[AsymmEncAlg.IND_CPA_OneTime_Game adv ProbCompRuntime.probComp] =
      𝒟[LearningWithErrors.realExperiment (mlkemMLWEKeys params ring) (keysReduction adv)] := by
  let rest := keysReductionChallenge ring adv.chooseMessages (encryptNoise params) adv.distinguish
  have hgame : AsymmEncAlg.IND_CPA_OneTime_Game adv ProbCompRuntime.probComp =
      (($ᵗ Bool) >>= fun b => (idealKPKE params ring encoding).keygen >>= fun keys =>
        rest keys.1 b) := by
    simp only [AsymmEncAlg.IND_CPA_OneTime_Game, ProbCompRuntime.probComp_liftProbComp,
      idealKPKE, bind_assoc, pure_bind]
    rfl
  have hreal : LearningWithErrors.realExperiment (mlkemMLWEKeys params ring)
      (keysReduction adv) =
      ((idealKPKE params ring encoding).keygen >>= fun keys => ($ᵗ Bool) >>= fun b =>
        rest keys.1 b) := by
    simp only [LearningWithErrors.realExperiment, LearningWithErrors.distr, mlkemMLWEKeys,
      keysReduction, keysReductionBody, idealKPKE, bind_assoc, pure_bind, bind_map_left]
    rfl
  rw [hgame, hreal]
  exact OracleComp.evalDist_bind_bind_swap _ _ _

/-- The random experiment of `keysReduction` against `mlkemMLWEKeys`, in which `t̂` is uniform,
has the distribution of the real experiment of `encReduction` against `mlkemMLWEEnc`. -/
theorem evalDist_randomExperiment_keysReduction_eq_realExperiment_encReduction :
    𝒟[LearningWithErrors.randomExperiment (mlkemMLWEKeys params ring) (keysReduction adv)] =
      𝒟[LearningWithErrors.realExperiment (mlkemMLWEEnc params ring) (encReduction adv)] := by
  let choose : TqMatrix params.k params.k → TqVec params.k →
      ProbComp (Bool × Message × Message × adv.State) := fun aHat tHat => do
    let b ← $ᵗ Bool
    let z ← adv.chooseMessages (aHat, encoding.byteEncode12Vec tHat)
    return (b, z)
  let guess : TqMatrix params.k params.k → TqVec params.k →
      Bool × Message × Message × adv.State → RqVec params.k × RqVec params.k × Rq →
      ProbComp Bool := fun aHat tHat z r => do
    let b' ← adv.distinguish z.2.2.2
      (KPKE.encryptCore ring encoding aHat tHat r.1 r.2.1 r.2.2 (if z.1 then z.2.1 else z.2.2.1))
    return (z.1 == b')
  have hrandom : LearningWithErrors.randomExperiment (mlkemMLWEKeys params ring)
      (keysReduction adv) =
      (($ᵗ TqMatrix params.k params.k) >>= fun aHat => ($ᵗ TqVec params.k) >>= fun tHat =>
        choose aHat tHat >>= fun z => encryptNoise params >>= fun r => guess aHat tHat z r) := by
    simp only [LearningWithErrors.randomExperiment, LearningWithErrors.uniformDistr,
      mlkemMLWEKeys, keysReduction, keysReductionBody, keysReductionChallenge,
      encoding.byteDecode12Vec_byteEncode12Vec, encryptNoise, choose, guess, bind_assoc,
      pure_bind]
  have hreal : LearningWithErrors.realExperiment (mlkemMLWEEnc params ring) (encReduction adv) =
      (($ᵗ TqMatrix params.k params.k) >>= fun aHat => ($ᵗ TqVec params.k) >>= fun tHat =>
        encryptNoise params >>= fun r => choose aHat tHat >>= fun z => guess aHat tHat z r) := by
    simp only [LearningWithErrors.realExperiment, LearningWithErrors.distr, mlkemMLWEEnc,
      encReduction, encReductionBody, SampleableType.uniformSample_prod_eq_bind, encryptNoise,
      choose, guess, bind_assoc, pure_bind]
    rfl
  rw [hrandom, hreal]
  refine evalDist_bind_congr _ _ _ fun aHat => evalDist_bind_congr _ _ _ fun tHat => ?_
  exact OracleComp.evalDist_bind_bind_swap _ _ _

/-- In the random experiment of `encReduction` against `mlkemMLWEEnc` the hidden bit is guessed
with probability one half: the second ciphertext component is formed from `v + μ` with `v`
uniform, which is uniform whatever the message. -/
theorem evalDist_randomExperiment_encReduction_apply_true :
    𝒟[LearningWithErrors.randomExperiment (mlkemMLWEEnc params ring) (encReduction adv)] {true} =
      1 / 2 := by
  let f : TqMatrix params.k params.k × TqVec params.k → Bool → ProbComp Bool :=
    fun challenge b => do
      let (m₁, m₂, state) ← adv.chooseMessages
        (challenge.1, encoding.byteEncode12Vec challenge.2)
      let uv ← $ᵗ (RqVec params.k × Rq)
      adv.distinguish state (KPKE.ciphertextOfUV encoding uv.1 uv.2 (if b then m₁ else m₂))
  have hf : ∀ challenge, 𝒟[f challenge true] = 𝒟[f challenge false] := by
    intro challenge
    refine evalDist_bind_congr _ _ _ fun z => ?_
    have hshift : ∀ (msg : Message) (g : RqVec params.k × Rq → ProbComp Bool),
        𝒟[($ᵗ (RqVec params.k × Rq)) >>= fun uv =>
            g (uv.1, uv.2 + encoding.decompress1 (encoding.byteDecode1 msg))] =
          𝒟[($ᵗ (RqVec params.k × Rq)) >>= g] := by
      intro msg g
      have hbij : Function.Bijective fun uv : RqVec params.k × Rq =>
          (uv.1, uv.2 + encoding.decompress1 (encoding.byteDecode1 msg)) :=
        (Equiv.prodCongr (Equiv.refl _)
          (Equiv.addRight (encoding.decompress1 (encoding.byteDecode1 msg)))).bijective
      simpa only [bind_map_left] using
        ((SampleableType.map_uniformSample_evalDistEq_of_bijective hbij).bind_left g).evalDist_eq
    let g : RqVec params.k × Rq → ProbComp Bool := fun w =>
      adv.distinguish z.2.2 { uEncoded := encoding.byteEncodeDUVec (encoding.compressDU w.1)
                              vEncoded := encoding.byteEncodeDV (encoding.compressDV w.2) }
    exact (hshift z.1 g).trans (hshift z.2.1 g).symm
  have hrandom : LearningWithErrors.randomExperiment (mlkemMLWEEnc params ring)
      (encReduction adv) = (($ᵗ (TqMatrix params.k params.k × TqVec params.k)) >>= fun challenge =>
        ($ᵗ (RqVec params.k × Rq)) >>= fun uv => ($ᵗ Bool) >>= fun b =>
          adv.chooseMessages (challenge.1, encoding.byteEncode12Vec challenge.2) >>= fun z =>
            adv.distinguish z.2.2
              (KPKE.ciphertextOfUV encoding uv.1 uv.2 (if b then z.1 else z.2.1)) >>= fun b' =>
              return (b == b')) := by
    simp only [LearningWithErrors.randomExperiment, LearningWithErrors.uniformDistr,
      mlkemMLWEEnc, encReduction, encReductionBody, bind_assoc, pure_bind]
  have hbeq : ∀ a b : Bool, (a == b) = decide (a = b) := by decide
  have hchallenge : ∀ challenge : TqMatrix params.k params.k × TqVec params.k,
      𝒟[($ᵗ (RqVec params.k × Rq)) >>= fun uv => ($ᵗ Bool) >>= fun b =>
          adv.chooseMessages (challenge.1, encoding.byteEncode12Vec challenge.2) >>= fun z =>
            adv.distinguish z.2.2
              (KPKE.ciphertextOfUV encoding uv.1 uv.2 (if b then z.1 else z.2.1)) >>= fun b' =>
              return (b == b')] {true} = 1 / 2 := by
    intro challenge
    calc _ = 𝒟[($ᵗ Bool) >>= fun b => f challenge b >>= fun b' =>
            return decide (b = b')] {true} := by
          congr 1
          refine (OracleComp.evalDist_bind_bind_swap ($ᵗ (RqVec params.k × Rq)) ($ᵗ Bool)
            _).trans ?_
          refine evalDist_bind_congr _ _ _ fun b => ?_
          refine (OracleComp.evalDist_bind_bind_swap ($ᵗ (RqVec params.k × Rq))
            (adv.chooseMessages (challenge.1, encoding.byteEncode12Vec challenge.2)) _).trans ?_
          simp only [f, bind_assoc, hbeq]
      _ = 1 / 2 := ProbComp.evalDist_decide_eq_uniformBool_half (f challenge) (hf challenge)
  rw [hrandom]
  calc _ = 𝒟[($ᵗ (TqMatrix params.k params.k × TqVec params.k)) >>= fun _ =>
          ($ᵗ Bool : ProbComp Bool)] {true} :=
        OracleComp.evalDist_bind_apply_congr_of_support _ _ _ (measurableSet_singleton _)
          fun challenge _ => by rw [hchallenge challenge]; simp
    _ = 1 / 2 := by simp

/-! ## The bound -/

/-- **One-time IND-CPA security of the ideal K-PKE.** For every parameter record, transform
operations `ring` and encoding `encoding`, the one-time IND-CPA advantage of every adversary
against `idealKPKE` is at most twice the `mlkemMLWEKeys` advantage of `keysReduction adv` plus
twice the `mlkemMLWEEnc` advantage of `encReduction adv`. The factor two comes from the Boolean
bias of the game, which is twice the textbook advantage. -/
theorem IND_CPA_OneTime_Advantage_le :
    AsymmEncAlg.IND_CPA_OneTime_Advantage (idealKPKE params ring encoding)
        ProbCompRuntime.probComp adv ≤
      2 * LearningWithErrors.advantage (mlkemMLWEKeys params ring) (keysReduction adv) +
        2 * LearningWithErrors.advantage (mlkemMLWEEnc params ring) (encReduction adv) := by
  rw [AsymmEncAlg.IND_CPA_OneTime_Advantage, ProbCompRuntime.probComp_evalDist,
    evalDist_IND_CPA_OneTime_Game_eq_realExperiment_keysReduction,
    NoisyLearning.advantage_eq_boolDist, NoisyLearning.advantage_eq_boolDist]
  have hrandom : 𝒟[LearningWithErrors.randomExperiment (mlkemMLWEEnc params ring)
      (encReduction adv)].boolBias = 0 := by
    rw [MeasureTheory.Measure.boolBias_eq_two_mul_absDiff_half_of_isProbabilityMeasure,
      evalDist_randomExperiment_encReduction_apply_true, ENNReal.absDiff_self, mul_zero]
  calc 𝒟[LearningWithErrors.realExperiment (mlkemMLWEKeys params ring)
          (keysReduction adv)].boolBias
      ≤ 𝒟[LearningWithErrors.randomExperiment (mlkemMLWEKeys params ring)
          (keysReduction adv)].boolBias +
        2 * 𝒟[LearningWithErrors.realExperiment (mlkemMLWEKeys params ring)
          (keysReduction adv)].boolDist
          𝒟[LearningWithErrors.randomExperiment (mlkemMLWEKeys params ring)
            (keysReduction adv)] :=
        MeasureTheory.Measure.boolBias_le_add_two_mul_boolDist _ _
    _ ≤ (𝒟[LearningWithErrors.randomExperiment (mlkemMLWEEnc params ring)
          (encReduction adv)].boolBias +
        2 * 𝒟[LearningWithErrors.realExperiment (mlkemMLWEEnc params ring)
          (encReduction adv)].boolDist
          𝒟[LearningWithErrors.randomExperiment (mlkemMLWEEnc params ring)
            (encReduction adv)]) +
        2 * 𝒟[LearningWithErrors.realExperiment (mlkemMLWEKeys params ring)
          (keysReduction adv)].boolDist
          𝒟[LearningWithErrors.randomExperiment (mlkemMLWEKeys params ring)
            (keysReduction adv)] := by
        gcongr
        rw [evalDist_randomExperiment_keysReduction_eq_realExperiment_encReduction]
        exact MeasureTheory.Measure.boolBias_le_add_two_mul_boolDist _ _
    _ = _ := by rw [hrandom, zero_add, add_comm]

/-- **IND-CPA security of the ideal K-PKE against `q` queries.** An adversary making at most `q`
challenge queries has IND-CPA advantage at most the sum over `k < q` of twice the
`mlkemMLWEKeys` advantage plus twice the `mlkemMLWEEnc` advantage of the two reductions applied to
the step adversary `AsymmEncAlg.IND_CPA_stepAdversary adversary k`. A step adversary whose run
stops before its `k`-th query submits the default message twice. -/
theorem IND_CPA_Advantage_le_sum
    (adversary : (idealKPKE params ring encoding).IND_CPA_Adversary) (q : ℕ)
    (hq : adversary.MakesAtMostQueries q) :
    (idealKPKE params ring encoding).IND_CPA_Advantage adversary ≤
      ∑ k ∈ Finset.range q,
        (2 * LearningWithErrors.advantage (mlkemMLWEKeys params ring)
            (keysReduction (AsymmEncAlg.IND_CPA_stepAdversary adversary k)) +
          2 * LearningWithErrors.advantage (mlkemMLWEEnc params ring)
            (encReduction (AsymmEncAlg.IND_CPA_stepAdversary adversary k))) :=
  (AsymmEncAlg.IND_CPA_Advantage_le_sum_oneTime_stepAdversary adversary q hq).trans
    (Finset.sum_le_sum fun _ _ => IND_CPA_OneTime_Advantage_le _)

/-! ## Query counts of the reductions

Both reductions draw the hidden bit and ask the adversary to choose messages. The key
reduction then draws the encryption noise. Both finish by asking the adversary to distinguish.
These counts treat each procedure and each draw as one query to `reductionSpec`.

If the adversary state type is empty, `chooseMessages` has no possible answer. Both reductions
then have a tight upper bound of two queries and no complete path. In this case
`OracleComp.QueryBound.ExactQueryCount` does not determine a unique count.
-/

/-- The oracle positions of the open reductions: the one-time adversary interface, the hidden bit,
and the encryption noise `(y, e₁, e₂)`. -/
abbrev reductionSpec (params : Params) (encoding : Encoding params) (State : Type) :=
  AsymmEncAlg.oneTimeINDCPASpec Message (TqMatrix params.k params.k × encoding.EncodedTHat) State
      (KPKE.Ciphertext params encoding) + coinSpec +
    (Unit →ₒ (RqVec params.k × RqVec params.k × Rq))

/-- The capability used by an oracle position of the open reductions: a procedure of the
adversary, the hidden bit, or the encryption noise. -/
inductive ReductionCapability
  | adversary (procedure : AsymmEncAlg.OneTimeINDCPACapability)
  | coin
  | noise
  deriving DecidableEq

/-- Classify an oracle position of the open reductions by its capability. -/
@[expose] def reductionCapability {State : Type} :
    (reductionSpec params encoding State).Domain → ReductionCapability
  | .inl (.inl (.chooseMessages _)) => .adversary .chooseMessages
  | .inl (.inl (.distinguish _ _)) => .adversary .distinguish
  | .inl (.inr _) => .coin
  | .inr _ => .noise

/-- `keysReduction` as open code: `keysReductionBody` with the hidden bit, the adversary's two
procedures and the encryption noise as oracle queries. -/
@[expose] def keysReductionOpen (ring : NTTRingOps) (State : Type)
    (sample : TqMatrix params.k params.k × TqVec params.k) :
    OracleComp (reductionSpec params encoding State) Bool :=
  keysReductionBody (encoding := encoding) ring
    (fun pk => (reductionSpec params encoding State).query (.inl (.inl (.chooseMessages pk))))
    ((reductionSpec params encoding State).query (.inl (.inr ())))
    ((reductionSpec params encoding State).query (.inr ()))
    (fun state c =>
      (reductionSpec params encoding State).query (.inl (.inl (.distinguish state c))))
    sample

/-- `encReduction` as open code: `encReductionBody` with the hidden bit and the adversary's two
procedures as oracle queries. -/
@[expose] def encReductionOpen (State : Type)
    (sample : (TqMatrix params.k params.k × TqVec params.k) × (RqVec params.k × Rq)) :
    OracleComp (reductionSpec params encoding State) Bool :=
  encReductionBody (encoding := encoding)
    (fun pk => (reductionSpec params encoding State).query (.inl (.inl (.chooseMessages pk))))
    ((reductionSpec params encoding State).query (.inl (.inr ())))
    (fun state c =>
      (reductionSpec params encoding State).query (.inl (.inl (.distinguish state c))))
    sample

/-- Answer the noise position of the open reductions with `encryptNoise`. -/
@[expose, simps] def encryptNoiseImpl (params : Params) :
    QueryImpl (Unit →ₒ (RqVec params.k × RqVec params.k × Rq)) ProbComp where
  toFun _ := encryptNoise params

/-- Answering `keysReductionOpen` with the adversary, a uniform bit and `encryptNoise` gives
`keysReduction`. -/
@[simp]
theorem keysReductionOpen_eval (sample : TqMatrix params.k params.k × TqVec params.k) :
    simulateQ (AsymmEncAlg.oneTimeINDCPAImpl adv + uniformSampleImpl (spec := coinSpec) +
        encryptNoiseImpl params) (keysReductionOpen ring adv.State sample) =
      keysReduction adv sample := rfl

/-- Answering `encReductionOpen` with the adversary and a uniform bit gives `encReduction`
for any noise handler. -/
@[simp]
theorem encReductionOpen_eval
    (noise : QueryImpl (Unit →ₒ (RqVec params.k × RqVec params.k × Rq)) ProbComp)
    (sample : (TqMatrix params.k params.k × TqVec params.k) × (RqVec params.k × Rq)) :
    simulateQ (AsymmEncAlg.oneTimeINDCPAImpl adv + uniformSampleImpl (spec := coinSpec) +
        noise) (encReductionOpen adv.State sample) =
      encReduction adv sample := rfl

/-- Every complete path of the open `keysReduction` makes four queries. -/
theorem keysReductionOpen_exactQueryCount (State : Type)
    (sample : TqMatrix params.k params.k × TqVec params.k) :
    QueryBound.ExactQueryCount (keysReductionOpen (encoding := encoding) ring State sample) 4 := by
  repeat' first | constructor | intro

/-- The open `keysReduction` makes at most four queries on every path. -/
theorem keysReductionOpen_isTotalQueryBound (State : Type)
    (sample : TqMatrix params.k params.k × TqVec params.k) :
    IsTotalQueryBound (keysReductionOpen (encoding := encoding) ring State sample) 4 := by
  rw [isTotalQueryBound_def]
  repeat' first | exact Nat.succ_pos _ | constructor | intro

/-- With a nonempty adversary state type, one is the least budget for each capability of
the open `keysReduction`. -/
theorem keysReductionOpen_isQueryBoundP_iff (State : Type) [Nonempty State]
    (sample : TqMatrix params.k params.k × TqVec params.k) (capability : ReductionCapability)
    (n : ℕ) :
    IsQueryBoundP (keysReductionOpen (encoding := encoding) ring State sample)
      (fun op => reductionCapability op = capability) n ↔ 1 ≤ n := by
  rw [isQueryBoundP_def]
  change (_ ∧ ∀ _ : Bool, _ ∧ ∀ _ : Message × Message × State,
    _ ∧ ∀ _ : RqVec params.k × RqVec params.k × Rq, _ ∧ ∀ _ : Bool, True) ↔ _
  rcases capability with (_ | _) | _ | _ <;> simp [reductionCapability, OracleSpec.query] <;> omega

/-- Every complete path of the open `encReduction` makes three queries. -/
theorem encReductionOpen_exactQueryCount (State : Type)
    (sample : (TqMatrix params.k params.k × TqVec params.k) × (RqVec params.k × Rq)) :
    QueryBound.ExactQueryCount (encReductionOpen (encoding := encoding) State sample) 3 := by
  repeat' first | constructor | intro

/-- The open `encReduction` makes at most three queries on every path. -/
theorem encReductionOpen_isTotalQueryBound (State : Type)
    (sample : (TqMatrix params.k params.k × TqVec params.k) × (RqVec params.k × Rq)) :
    IsTotalQueryBound (encReductionOpen (encoding := encoding) State sample) 3 := by
  rw [isTotalQueryBound_def]
  repeat' first | exact Nat.succ_pos _ | constructor | intro

/-- The open `encReduction` never queries the noise, for any adversary state type. -/
theorem encReductionOpen_noNoise (State : Type)
    (sample : (TqMatrix params.k params.k × TqVec params.k) × (RqVec params.k × Rq)) :
    IsQueryBoundP (encReductionOpen (encoding := encoding) State sample)
      (fun op => reductionCapability op = .noise) 0 := by
  rw [isQueryBoundP_def]
  change _ ∧ ∀ _ : Bool, _ ∧ ∀ _ : Message × Message × State, _ ∧ ∀ _ : Bool, True
  simp [reductionCapability, OracleSpec.query]

/-- With a nonempty adversary state type, the least budget for the open `encReduction` is
one for each adversary procedure and the hidden bit, and zero for the noise. -/
theorem encReductionOpen_isQueryBoundP_iff (State : Type) [Nonempty State]
    (sample : (TqMatrix params.k params.k × TqVec params.k) × (RqVec params.k × Rq))
    (capability : ReductionCapability) (n : ℕ) :
    IsQueryBoundP (encReductionOpen (encoding := encoding) State sample)
      (fun op => reductionCapability op = capability) n ↔ (capability ≠ .noise → 1 ≤ n) := by
  rw [isQueryBoundP_def]
  change (_ ∧ ∀ _ : Bool, _ ∧ ∀ _ : Message × Message × State, _ ∧ ∀ _ : Bool, True) ↔ _
  rcases capability with (_ | _) | _ | _ <;> simp [reductionCapability, OracleSpec.query] <;> omega

end idealKPKE

end MLKEM
