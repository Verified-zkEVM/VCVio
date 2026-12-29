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
# IND-CPA security of the K-PKE with a sourced public matrix

This file defines the K-PKE `sourcedKPKE`, a variant of the public-key encryption component of
ML-KEM (FIPS 203 Algorithms 13 and 14). Its public matrix `Â` is `matrix p` for a public value `p`
drawn uniformly from a type `Pub`, and its secret and noise vectors are drawn from CBD_η
directly. FIPS 203 expands each matrix entry from a seed and its indices with SampleNTT, and
computes each noise polynomial from a seed and a counter with PRF_η followed by SamplePolyCBD_η.
The ideal K-PKE `idealKPKE` is the case `Pub = TqMatrix` with `matrix = id`: the
matrix is uniform and part of the public key. The scheme calls the key relation `KPKE.keygenCore`
and the ciphertext computation `KPKE.encryptCore` that `KPKE.keygenFromSeed` and `KPKE.encrypt`
use.

Its one-time IND-CPA advantage is bounded by the advantages of two named reductions against the
Module-LWE problems `mlkemMLWEKeysOf` and `mlkemMLWEEncOf` for the same matrix source. The proof
has three games:

1. The one-time IND-CPA game is the real experiment of `sourcedKPKE.keysReduction` against
   `mlkemMLWEKeysOf`.
2. Replacing `t̂` by a uniform vector gives its random experiment, which is the real experiment of
   `sourcedKPKE.encReduction` against `mlkemMLWEEncOf`: the public key carries `ByteEncode_12(t̂)`,
   which encryption decodes back to `t̂`.
3. Replacing the noisy pair `(u, v)` by a uniform pair gives the random experiment of
   `sourcedKPKE.encReduction`. There the second component `v + μ` is uniform whatever the message,
   so the hidden bit is guessed with probability one half.

The advantages are Boolean biases, twice the textbook advantage, so the bound is
`2 * Adv(keys) + 2 * Adv(enc)`. In textbook terms, the distance of the success probability from
one half is at most the sum of the two Module-LWE advantages. No law of the transform operations
`ring` and no law of `encoding` beyond its field `Encoding.byteDecode12Vec_byteEncode12Vec` is
used. The bound holds for every parameter record, so it applies at ML-KEM-768 with the FIPS 203
NTT and encoding (`Concrete.concreteNTTRingOps`, `Concrete.concreteEncoding`) with no further
hypothesis. The inequality alone does not make the right-hand side small: a numerical conclusion
needs bounds on the advantages of the two named reductions. Nothing here is proved about the
seed-expanded K-PKE of FIPS 203.

Against an adversary making at most `q` challenge queries, the hybrid lift
`AsymmEncAlg.IND_CPA_Advantage_le_sum_oneTime_stepAdversary` bounds the IND-CPA advantage by the
sum of the one-time advantages of its `q` step adversaries, and the one-time bound applies to
each.

## Main definitions

* `MLKEM.sourcedKPKE`: the K-PKE with public matrix source `matrix : Pub → TqMatrix`, as an
  `AsymmEncAlg ProbComp`.
* `MLKEM.idealKPKE`: the ideal K-PKE, `sourcedKPKE` with `Pub = TqMatrix` and `matrix = id`, with
  its encryption noise `MLKEM.idealKPKE.encryptNoise`.
* `MLKEM.sourcedKPKE.keysReduction`, `MLKEM.sourcedKPKE.encReduction`: the reductions to
  `mlkemMLWEKeysOf` and `mlkemMLWEEncOf`.
* `MLKEM.idealKPKE.keysReduction`, `MLKEM.idealKPKE.encReduction`: the reductions for the ideal
  K-PKE, to `mlkemMLWEKeys` and `mlkemMLWEEnc`.
* `MLKEM.sourcedKPKE.keysReductionBody`, `MLKEM.sourcedKPKE.encReductionBody`: the bodies of the
  two reductions in any monad.
* `MLKEM.idealKPKE.keysReductionOpen`, `MLKEM.idealKPKE.encReductionOpen`: the same bodies as
  open code over `MLKEM.idealKPKE.reductionSpec`, the one-time adversary interface
  `AsymmEncAlg.oneTimeINDCPASpec` with two positions for the hidden bit and the encryption noise.

## Main statements

* `MLKEM.sourcedKPKE.IND_CPA_OneTime_Advantage_le`: for every matrix source, the one-time IND-CPA
  advantage is at most twice the sum of the Module-LWE advantages of the two reductions.
* `MLKEM.sourcedKPKE.IND_CPA_Advantage_le_sum`: the same bound summed over the step adversaries
  against an adversary making at most `q` challenge queries.
* `MLKEM.idealKPKE.IND_CPA_OneTime_Advantage_le` and `MLKEM.idealKPKE.IND_CPA_Advantage_le_sum`:
  the same statements for the ideal K-PKE against `mlkemMLWEKeys` and `mlkemMLWEEnc`.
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

/-- **The K-PKE with a sourced public matrix.** Key generation samples a uniform public value `p`
from `Pub` and the secret and error vectors `s` and `e` from `cbdVec params.eta1`. It applies
`KPKE.keygenCore` to the matrix `matrix p`, and the public key is `p` with the serialized vector
`t̂ = matrix p ∘ NTT(s) + NTT(e)`. Encryption decodes `t̂`, samples the noise with
`idealKPKE.encryptNoise`, and applies `KPKE.encryptCore` to `matrix p`. Decryption is
`KPKE.decrypt`. This is K-PKE (FIPS 203 Algorithms 13 to 15) with the matrix obtained from a
uniform public value instead of from a seed, and the noise sampled directly instead of derived
from seeds. -/
@[expose] def sourcedKPKE {Pub : Type} [SampleableType Pub]
    (matrix : Pub → TqMatrix params.k params.k) :
    AsymmEncAlg ProbComp Message (Pub × encoding.EncodedTHat)
      (KPKE.SecretKey params encoding) (KPKE.Ciphertext params encoding) where
  keygen := do
    let p ← $ᵗ Pub
    let s ← cbdVec params.eta1 params.k
    let e ← cbdVec params.eta1 params.k
    let keys := KPKE.keygenCore ring encoding (matrix p) s e
    return ((p, keys.1), keys.2)
  encrypt := fun pk msg => do
    let r ← idealKPKE.encryptNoise params
    return KPKE.encryptCore ring encoding (matrix pk.1) (encoding.byteDecode12Vec pk.2)
      r.1 r.2.1 r.2.2 msg
  decrypt := fun sk c => return some (KPKE.decrypt ring encoding sk c)

/-- **The ideal K-PKE.** Key generation samples a uniform matrix `Â` and the secret and error
vectors `s` and `e` from `cbdVec params.eta1`, and applies `KPKE.keygenCore`. The public key is
`Â` with the serialized vector `t̂ = Â ∘ NTT(s) + NTT(e)`. This is `sourcedKPKE` with the uniform
matrix itself as the public value. -/
@[expose] def idealKPKE :
    AsymmEncAlg ProbComp Message (TqMatrix params.k params.k × encoding.EncodedTHat)
      (KPKE.SecretKey params encoding) (KPKE.Ciphertext params encoding) :=
  sourcedKPKE params ring encoding (Pub := TqMatrix params.k params.k) id

namespace sourcedKPKE

/-- The challenge phase of `keysReduction` for the hidden bit `b`, in any monad. It gives the
adversary the public key `pk`, draws the encryption noise with `noise`, encrypts the chosen
message as `sourcedKPKE` does, and returns whether the adversary guessed `b`. -/
@[expose] def keysReductionChallenge {m : Type → Type} [Monad m] {State Pub : Type}
    (matrix : Pub → TqMatrix params.k params.k)
    (chooseMessages : Pub × encoding.EncodedTHat → m (Message × Message × State))
    (noise : m (RqVec params.k × RqVec params.k × Rq))
    (distinguish : State → KPKE.Ciphertext params encoding → m Bool)
    (pk : Pub × encoding.EncodedTHat) (b : Bool) : m Bool := do
  let z ← chooseMessages pk
  let r ← noise
  let b' ← distinguish z.2.2
    (KPKE.encryptCore ring encoding (matrix pk.1) (encoding.byteDecode12Vec pk.2)
      r.1 r.2.1 r.2.2 (if b then z.1 else z.2.1))
  return (b == b')

/-- The body of `keysReduction`, in any monad: on a sample `(p, t̂)`, draw the hidden bit with
`coin` and run `keysReductionChallenge` on the public key `(p, ByteEncode_12(t̂))`. -/
@[expose] def keysReductionBody {m : Type → Type} [Monad m] {State Pub : Type}
    (matrix : Pub → TqMatrix params.k params.k)
    (chooseMessages : Pub × encoding.EncodedTHat → m (Message × Message × State))
    (coin : m Bool) (noise : m (RqVec params.k × RqVec params.k × Rq))
    (distinguish : State → KPKE.Ciphertext params encoding → m Bool)
    (sample : Pub × TqVec params.k) : m Bool := do
  let b ← coin
  keysReductionChallenge params ring encoding matrix chooseMessages noise distinguish
    (sample.1, encoding.byteEncode12Vec sample.2) b

/-- The body of `encReduction`, in any monad. On a sample `((p, t̂), (u, v))` it draws the hidden
bit with `coin` and gives the adversary the public key `(p, ByteEncode_12(t̂))`. It then forms the
challenge ciphertext from `(u, v)` and the chosen message with `KPKE.ciphertextOfUV`, and returns
whether the adversary guessed the bit. -/
@[expose] def encReductionBody {m : Type → Type} [Monad m] {State Pub : Type}
    (chooseMessages : Pub × encoding.EncodedTHat → m (Message × Message × State))
    (coin : m Bool) (distinguish : State → KPKE.Ciphertext params encoding → m Bool)
    (sample : (Pub × TqVec params.k) × (RqVec params.k × Rq)) : m Bool := do
  let b ← coin
  let z ← chooseMessages (sample.1.1, encoding.byteEncode12Vec sample.1.2)
  let b' ← distinguish z.2.2
    (KPKE.ciphertextOfUV encoding sample.2.1 sample.2.2 (if b then z.1 else z.2.1))
  return (b == b')

/-- **The reduction to the key problem.** On a sample `(p, t̂)` of `mlkemMLWEKeysOf`, draw a
hidden bit and give the adversary the public key `(p, ByteEncode_12(t̂))`. Then encrypt the chosen
message as `sourcedKPKE` does, and return whether the adversary guessed the bit
(`keysReductionBody`). On real samples this is the one-time IND-CPA game; on uniform samples `t̂`
is uniform. -/
@[expose] def keysReduction {Pub : Type} [SampleableType Pub]
    (matrix : Pub → TqMatrix params.k params.k)
    (adv : AsymmEncAlg.IND_CPA_OneTime_Adversary (sourcedKPKE params ring encoding matrix)) :
    LearningWithErrors.Adversary (mlkemMLWEKeysOf params ring matrix) := fun sample =>
  keysReductionBody params ring encoding matrix adv.chooseMessages ($ᵗ Bool)
    (idealKPKE.encryptNoise params) adv.distinguish sample

/-- **The reduction to the encryption problem.** On a sample `((p, t̂), (u, v))` of
`mlkemMLWEEncOf`, draw a hidden bit and give the adversary the public key `(p, ByteEncode_12(t̂))`.
Then form the challenge ciphertext from `(u, v)` and the chosen message with
`KPKE.ciphertextOfUV`, and return whether the adversary guessed the bit (`encReductionBody`). On
real samples this is the one-time IND-CPA game with `t̂` uniform; on uniform samples the
ciphertext does not depend on the message. -/
@[expose] def encReduction {Pub : Type} [SampleableType Pub]
    (matrix : Pub → TqMatrix params.k params.k)
    (adv : AsymmEncAlg.IND_CPA_OneTime_Adversary (sourcedKPKE params ring encoding matrix)) :
    LearningWithErrors.Adversary (mlkemMLWEEncOf params ring matrix) := fun sample =>
  encReductionBody params encoding adv.chooseMessages ($ᵗ Bool) adv.distinguish sample

/-! ## The three games -/

section Games

variable {Pub : Type} [SampleableType Pub] (matrix : Pub → TqMatrix params.k params.k)
  (adv : AsymmEncAlg.IND_CPA_OneTime_Adversary (sourcedKPKE params ring encoding matrix))

/-- The one-time IND-CPA game of `sourcedKPKE` has the distribution of the real experiment of
`keysReduction` against `mlkemMLWEKeysOf`. -/
theorem evalDist_IND_CPA_OneTime_Game_eq_realExperiment_keysReduction :
    𝒟[AsymmEncAlg.IND_CPA_OneTime_Game adv ProbCompRuntime.probComp] =
      𝒟[LearningWithErrors.realExperiment (mlkemMLWEKeysOf params ring matrix)
        (keysReduction params ring encoding matrix adv)] := by
  let rest := keysReductionChallenge params ring encoding matrix adv.chooseMessages
    (idealKPKE.encryptNoise params) adv.distinguish
  have hgame : AsymmEncAlg.IND_CPA_OneTime_Game adv ProbCompRuntime.probComp =
      (($ᵗ Bool) >>= fun b => (sourcedKPKE params ring encoding matrix).keygen >>= fun keys =>
        rest keys.1 b) := by
    simp only [AsymmEncAlg.IND_CPA_OneTime_Game, ProbCompRuntime.probComp_liftProbComp,
      sourcedKPKE, bind_assoc, pure_bind]
    rfl
  have hreal : LearningWithErrors.realExperiment (mlkemMLWEKeysOf params ring matrix)
      (keysReduction params ring encoding matrix adv) =
      ((sourcedKPKE params ring encoding matrix).keygen >>= fun keys => ($ᵗ Bool) >>= fun b =>
        rest keys.1 b) := by
    simp only [LearningWithErrors.realExperiment, LearningWithErrors.distr, mlkemMLWEKeysOf,
      keysReduction, keysReductionBody, sourcedKPKE, bind_assoc, pure_bind, bind_map_left]
    rfl
  rw [hgame, hreal]
  exact OracleComp.evalDist_bind_bind_swap _ _ _

/-- The random experiment of `keysReduction` against `mlkemMLWEKeysOf`, in which `t̂` is uniform,
has the distribution of the real experiment of `encReduction` against `mlkemMLWEEncOf`. -/
theorem evalDist_randomExperiment_keysReduction_eq_realExperiment_encReduction :
    𝒟[LearningWithErrors.randomExperiment (mlkemMLWEKeysOf params ring matrix)
        (keysReduction params ring encoding matrix adv)] =
      𝒟[LearningWithErrors.realExperiment (mlkemMLWEEncOf params ring matrix)
        (encReduction params ring encoding matrix adv)] := by
  let choose : Pub → TqVec params.k → ProbComp (Bool × Message × Message × adv.State) :=
    fun p tHat => do
      let b ← $ᵗ Bool
      let z ← adv.chooseMessages (p, encoding.byteEncode12Vec tHat)
      return (b, z)
  let guess : Pub → TqVec params.k →
      Bool × Message × Message × adv.State → RqVec params.k × RqVec params.k × Rq →
      ProbComp Bool := fun p tHat z r => do
    let b' ← adv.distinguish z.2.2.2
      (KPKE.encryptCore ring encoding (matrix p) tHat r.1 r.2.1 r.2.2
        (if z.1 then z.2.1 else z.2.2.1))
    return (z.1 == b')
  have hrandom : LearningWithErrors.randomExperiment (mlkemMLWEKeysOf params ring matrix)
      (keysReduction params ring encoding matrix adv) =
      (($ᵗ Pub) >>= fun p => ($ᵗ TqVec params.k) >>= fun tHat =>
        choose p tHat >>= fun z => idealKPKE.encryptNoise params >>= fun r =>
          guess p tHat z r) := by
    simp only [LearningWithErrors.randomExperiment, LearningWithErrors.uniformDistr,
      mlkemMLWEKeysOf, keysReduction, keysReductionBody, keysReductionChallenge,
      encoding.byteDecode12Vec_byteEncode12Vec, idealKPKE.encryptNoise, choose, guess, bind_assoc,
      pure_bind]
  have hreal : LearningWithErrors.realExperiment (mlkemMLWEEncOf params ring matrix)
      (encReduction params ring encoding matrix adv) =
      (($ᵗ Pub) >>= fun p => ($ᵗ TqVec params.k) >>= fun tHat =>
        idealKPKE.encryptNoise params >>= fun r => choose p tHat >>= fun z =>
          guess p tHat z r) := by
    simp only [LearningWithErrors.realExperiment, LearningWithErrors.distr, mlkemMLWEEncOf,
      encReduction, encReductionBody, SampleableType.uniformSample_prod_eq_bind,
      idealKPKE.encryptNoise, choose, guess, bind_assoc, pure_bind]
    rfl
  rw [hrandom, hreal]
  refine evalDist_bind_congr _ _ _ fun p => evalDist_bind_congr _ _ _ fun tHat => ?_
  exact OracleComp.evalDist_bind_bind_swap _ _ _

/-- In the random experiment of `encReduction` against `mlkemMLWEEncOf`, the hidden bit is guessed
with probability one half. The second ciphertext component is formed from `v + μ` with `v`
uniform, which is uniform whatever the message. -/
theorem evalDist_randomExperiment_encReduction_apply_true :
    𝒟[LearningWithErrors.randomExperiment (mlkemMLWEEncOf params ring matrix)
        (encReduction params ring encoding matrix adv)] {true} = 1 / 2 := by
  let f : Pub × TqVec params.k → Bool → ProbComp Bool :=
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
  have hrandom : LearningWithErrors.randomExperiment (mlkemMLWEEncOf params ring matrix)
      (encReduction params ring encoding matrix adv) =
      (($ᵗ (Pub × TqVec params.k)) >>= fun challenge =>
        ($ᵗ (RqVec params.k × Rq)) >>= fun uv => ($ᵗ Bool) >>= fun b =>
          adv.chooseMessages (challenge.1, encoding.byteEncode12Vec challenge.2) >>= fun z =>
            adv.distinguish z.2.2
              (KPKE.ciphertextOfUV encoding uv.1 uv.2 (if b then z.1 else z.2.1)) >>= fun b' =>
              return (b == b')) := by
    simp only [LearningWithErrors.randomExperiment, LearningWithErrors.uniformDistr,
      mlkemMLWEEncOf, encReduction, encReductionBody, bind_assoc, pure_bind]
  have hbeq : ∀ a b : Bool, (a == b) = decide (a = b) := by decide
  have hchallenge : ∀ challenge : Pub × TqVec params.k,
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
  calc _ = 𝒟[($ᵗ (Pub × TqVec params.k)) >>= fun _ =>
          ($ᵗ Bool : ProbComp Bool)] {true} :=
        OracleComp.evalDist_bind_apply_congr_of_support _ _ _ (measurableSet_singleton _)
          fun challenge _ => by rw [hchallenge challenge]; simp
    _ = 1 / 2 := by simp

/-! ## The bound -/

/-- **One-time IND-CPA security of the K-PKE with a sourced public matrix.** For every parameter
record, `ring`, `encoding` and matrix source `matrix`, the one-time IND-CPA advantage of every
adversary against `sourcedKPKE` is at most the sum of two terms. They are twice the
`mlkemMLWEKeysOf` advantage of `keysReduction` and twice the `mlkemMLWEEncOf` advantage of
`encReduction`. The factor two comes from the Boolean bias of the game, which is twice the
textbook advantage. -/
theorem IND_CPA_OneTime_Advantage_le :
    AsymmEncAlg.IND_CPA_OneTime_Advantage (sourcedKPKE params ring encoding matrix)
        ProbCompRuntime.probComp adv ≤
      2 * LearningWithErrors.advantage (mlkemMLWEKeysOf params ring matrix)
          (keysReduction params ring encoding matrix adv) +
        2 * LearningWithErrors.advantage (mlkemMLWEEncOf params ring matrix)
          (encReduction params ring encoding matrix adv) := by
  rw [AsymmEncAlg.IND_CPA_OneTime_Advantage, ProbCompRuntime.probComp_evalDist,
    evalDist_IND_CPA_OneTime_Game_eq_realExperiment_keysReduction,
    NoisyLearning.advantage_eq_boolDist, NoisyLearning.advantage_eq_boolDist]
  have hrandom : 𝒟[LearningWithErrors.randomExperiment (mlkemMLWEEncOf params ring matrix)
      (encReduction params ring encoding matrix adv)].boolBias = 0 := by
    rw [MeasureTheory.Measure.boolBias_eq_two_mul_absDiff_half_of_isProbabilityMeasure,
      evalDist_randomExperiment_encReduction_apply_true, ENNReal.absDiff_self, mul_zero]
  calc 𝒟[LearningWithErrors.realExperiment (mlkemMLWEKeysOf params ring matrix)
          (keysReduction params ring encoding matrix adv)].boolBias
      ≤ 𝒟[LearningWithErrors.randomExperiment (mlkemMLWEKeysOf params ring matrix)
          (keysReduction params ring encoding matrix adv)].boolBias +
        2 * 𝒟[LearningWithErrors.realExperiment (mlkemMLWEKeysOf params ring matrix)
          (keysReduction params ring encoding matrix adv)].boolDist
          𝒟[LearningWithErrors.randomExperiment (mlkemMLWEKeysOf params ring matrix)
            (keysReduction params ring encoding matrix adv)] :=
        MeasureTheory.Measure.boolBias_le_add_two_mul_boolDist _ _
    _ ≤ (𝒟[LearningWithErrors.randomExperiment (mlkemMLWEEncOf params ring matrix)
          (encReduction params ring encoding matrix adv)].boolBias +
        2 * 𝒟[LearningWithErrors.realExperiment (mlkemMLWEEncOf params ring matrix)
          (encReduction params ring encoding matrix adv)].boolDist
          𝒟[LearningWithErrors.randomExperiment (mlkemMLWEEncOf params ring matrix)
            (encReduction params ring encoding matrix adv)]) +
        2 * 𝒟[LearningWithErrors.realExperiment (mlkemMLWEKeysOf params ring matrix)
          (keysReduction params ring encoding matrix adv)].boolDist
          𝒟[LearningWithErrors.randomExperiment (mlkemMLWEKeysOf params ring matrix)
            (keysReduction params ring encoding matrix adv)] := by
        gcongr
        rw [evalDist_randomExperiment_keysReduction_eq_realExperiment_encReduction]
        exact MeasureTheory.Measure.boolBias_le_add_two_mul_boolDist _ _
    _ = _ := by rw [hrandom, zero_add, add_comm]

/-- **IND-CPA security of the K-PKE with a sourced public matrix against `q` queries.** For an
adversary making at most `q` challenge queries, the IND-CPA advantage is at most a sum over
`k < q`. Each summand is twice the `mlkemMLWEKeysOf` advantage plus twice the `mlkemMLWEEncOf`
advantage of the two reductions applied to the step adversary
`AsymmEncAlg.IND_CPA_stepAdversary adversary k`. A step adversary whose run stops before its
`k`-th query submits the default message twice. -/
theorem IND_CPA_Advantage_le_sum
    (adversary : (sourcedKPKE params ring encoding matrix).IND_CPA_Adversary) (q : ℕ)
    (hq : adversary.MakesAtMostQueries q) :
    (sourcedKPKE params ring encoding matrix).IND_CPA_Advantage adversary ≤
      ∑ k ∈ Finset.range q,
        (2 * LearningWithErrors.advantage (mlkemMLWEKeysOf params ring matrix)
            (keysReduction params ring encoding matrix
              (AsymmEncAlg.IND_CPA_stepAdversary adversary k)) +
          2 * LearningWithErrors.advantage (mlkemMLWEEncOf params ring matrix)
            (encReduction params ring encoding matrix
              (AsymmEncAlg.IND_CPA_stepAdversary adversary k))) :=
  (AsymmEncAlg.IND_CPA_Advantage_le_sum_oneTime_stepAdversary adversary q hq).trans
    (Finset.sum_le_sum fun _ _ => IND_CPA_OneTime_Advantage_le params ring encoding matrix _)

end Games

end sourcedKPKE

namespace idealKPKE

variable {params ring encoding}

/-- The reduction to `mlkemMLWEKeys` for the ideal K-PKE: `sourcedKPKE.keysReduction` with the
identity matrix source. On real samples this is the one-time IND-CPA game; on uniform samples
`t̂` is uniform. -/
@[expose] def keysReduction
    (adv : AsymmEncAlg.IND_CPA_OneTime_Adversary (idealKPKE params ring encoding)) :
    LearningWithErrors.Adversary (mlkemMLWEKeys params ring) :=
  sourcedKPKE.keysReduction params ring encoding (Pub := TqMatrix params.k params.k) id adv

/-- The reduction to `mlkemMLWEEnc` for the ideal K-PKE: `sourcedKPKE.encReduction` with the
identity matrix source. -/
@[expose] def encReduction
    (adv : AsymmEncAlg.IND_CPA_OneTime_Adversary (idealKPKE params ring encoding)) :
    LearningWithErrors.Adversary (mlkemMLWEEnc params ring) :=
  sourcedKPKE.encReduction params ring encoding (Pub := TqMatrix params.k params.k) id adv

/-- **One-time IND-CPA security of the ideal K-PKE.** The one-time IND-CPA advantage of every
adversary against `idealKPKE` is at most twice the `mlkemMLWEKeys` advantage of `keysReduction`
plus twice the `mlkemMLWEEnc` advantage of `encReduction`. This is
`sourcedKPKE.IND_CPA_OneTime_Advantage_le` at the identity matrix source. -/
theorem IND_CPA_OneTime_Advantage_le
    (adv : AsymmEncAlg.IND_CPA_OneTime_Adversary (idealKPKE params ring encoding)) :
    AsymmEncAlg.IND_CPA_OneTime_Advantage (idealKPKE params ring encoding)
        ProbCompRuntime.probComp adv ≤
      2 * LearningWithErrors.advantage (mlkemMLWEKeys params ring) (keysReduction adv) +
        2 * LearningWithErrors.advantage (mlkemMLWEEnc params ring) (encReduction adv) :=
  sourcedKPKE.IND_CPA_OneTime_Advantage_le params ring encoding (Pub := TqMatrix params.k params.k)
    id adv

/-- **IND-CPA security of the ideal K-PKE against `q` queries.** For an adversary making at most
`q` challenge queries, the IND-CPA advantage is at most a sum over `k < q`. Each summand is twice
the `mlkemMLWEKeys` advantage plus twice the `mlkemMLWEEnc` advantage of the two reductions
applied to the step adversary `AsymmEncAlg.IND_CPA_stepAdversary adversary k`. -/
theorem IND_CPA_Advantage_le_sum
    (adversary : (idealKPKE params ring encoding).IND_CPA_Adversary) (q : ℕ)
    (hq : adversary.MakesAtMostQueries q) :
    (idealKPKE params ring encoding).IND_CPA_Advantage adversary ≤
      ∑ k ∈ Finset.range q,
        (2 * LearningWithErrors.advantage (mlkemMLWEKeys params ring)
            (keysReduction (AsymmEncAlg.IND_CPA_stepAdversary adversary k)) +
          2 * LearningWithErrors.advantage (mlkemMLWEEnc params ring)
            (encReduction (AsymmEncAlg.IND_CPA_stepAdversary adversary k))) :=
  sourcedKPKE.IND_CPA_Advantage_le_sum params ring encoding (Pub := TqMatrix params.k params.k)
    id adversary q hq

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
  sourcedKPKE.keysReductionBody params ring encoding (Pub := TqMatrix params.k params.k) id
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
  sourcedKPKE.encReductionBody params encoding (Pub := TqMatrix params.k params.k)
    (fun pk => (reductionSpec params encoding State).query (.inl (.inl (.chooseMessages pk))))
    ((reductionSpec params encoding State).query (.inl (.inr ())))
    (fun state c =>
      (reductionSpec params encoding State).query (.inl (.inl (.distinguish state c))))
    sample

/-- Answer the noise position of the open reductions with `encryptNoise`. -/
@[expose, simps] def encryptNoiseImpl (params : Params) :
    QueryImpl (Unit →ₒ (RqVec params.k × RqVec params.k × Rq)) ProbComp where
  toFun _ := encryptNoise params

variable (adv : AsymmEncAlg.IND_CPA_OneTime_Adversary (idealKPKE params ring encoding))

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

end
