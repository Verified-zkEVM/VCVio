/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module

public import LatticeCrypto.MLKEM.SecurityExpansion
public import VCVio.CryptoFoundations.AsymmEncAlg.PRCPA

/-!
# Pseudorandom ciphertexts of the seed-expanded K-PKE

This file bounds the PR-CPA advantage (`AsymmEncAlg.ExplicitCoins.PR_CPA_Advantage`) of the
K-PKE of FIPS 203 Algorithms 13 and 14, `MLKEM.KPKE.asExplicitCoins`. The simulator is
`MLKEM.KPKE.uniformCiphertext`, which compresses and serializes a uniform pair `(u, v)` over
`R_q`. A distinguisher sees the public key and a uniform message. It also sees either an honest
encryption of that message or a simulated ciphertext. The bound is the sum of the advantages of
six named reductions against the two seed expansion problems and the two seeded Module-LWE
problems.

The proof joins seven games by the triangle inequality of `Measure.boolDist`:

1. the real experiment, written as the key generation noise and the encryption noise computed
   from seeds (`keygenExpansion`, `encExpansion`);
2. the ideal key generation noise;
3. the ideal encryption noise, which is the real experiment of `prKeysReduction` against
   `mlkemMLWEKeysSeeded`;
4. a uniform `t̂`, which is also the real experiment of `prEncReduction` against
   `mlkemMLWEEncSeeded`;
5. a uniform `(u, v)`: since `v + μ` is uniform whatever the message, this is the random
   experiment of `prKeysRestoreReduction`, in which the ciphertext is simulated;
6. the real `t̂` with the simulated ciphertext, the real experiment of `prKeysRestoreReduction`;
7. the real key generation noise with the simulated ciphertext, which is the ideal experiment.

The proof uses the public-key round trip `Encoding.byteDecode12Vec_byteEncode12Vec`.
It requires no further laws of `encoding` and no laws of `ring` or `prims`. A numerical
conclusion requires bounds on the advantages of the six reductions for the given distinguisher.

## Main definitions

* `MLKEM.KPKE.uniformCiphertext`: the simulator.
* `MLKEM.KPKE.prKeygenExpansionReduction`, `MLKEM.KPKE.prEncExpansionReduction`,
  `MLKEM.KPKE.prKeygenRestoreReduction`: the distinguishers of the expansion problems.
* `MLKEM.KPKE.prKeysReduction`, `MLKEM.KPKE.prEncReduction`,
  `MLKEM.KPKE.prKeysRestoreReduction`: the Module-LWE reductions.
* `MLKEM.KPKE.prCpaBound`: the sum of their six advantages.

## Main statement

* `MLKEM.KPKE.PR_CPA_Advantage_le`: the PR-CPA advantage of each distinguisher `D` is at most
  `prCpaBound ring prims D`.

## References

* NIST FIPS 203, *Module-Lattice-Based Key-Encapsulation Mechanism Standard* (2024),
  Algorithms 13 and 14.
-/

public section

open OracleComp ENNReal MeasureTheory

namespace MLKEM

namespace KPKE

variable {params : Params} (ring : NTTRingOps) {encoding : Encoding params}
  (prims : Primitives params encoding)
  (D : PublicKey params encoding → Message → Ciphertext params encoding → ProbComp Bool)

variable (encoding) in
/-- **The PR-CPA simulator of K-PKE.** Draw a uniform pair `(u, v)` over `R_q^k × R_q`, and
compress and serialize it as K-PKE encryption does (FIPS 203 Algorithm 14, lines 22-23). It sees
neither the public key nor the message.

The pair is uniform before compression. The output is not claimed to be uniform over ciphertext
byte strings. The proof of `PR_CPA_Advantage_le` shifts `v` by `μ = Decompress_1(ByteDecode_1(m))`
before compression, so it needs only the uniform pair. -/
@[expose]
def uniformCiphertext : ProbComp (Ciphertext params encoding) := do
  let uv ← $ᵗ (RqVec params.k × Rq)
  return { uEncoded := encoding.byteEncodeDUVec (encoding.compressDU uv.1)
           vEncoded := encoding.byteEncodeDV (encoding.compressDV uv.2) }

/-- The real challenge, given the key generation noise `x = (ρ, s, e)` and the encryption noise
`y`. Form the key pair, draw a uniform message and encrypt it with `y`. Then run `D` on the public
key, the message and the ciphertext. -/
@[expose]
def prChallenge (x : Seed32 × RqVec params.k × RqVec params.k)
    (y : RqVec params.k × RqVec params.k × Rq) : ProbComp Bool := do
  let keys := keygenCore ring encoding (prims.publicMatrix x.1) x.2.1 x.2.2
  let m ← $ᵗ Message
  D ⟨keys.1, x.1⟩ m
    (encryptCore ring encoding (prims.publicMatrix x.1) (encoding.byteDecode12Vec keys.1)
      y.1 y.2.1 y.2.2 m)

/-- The simulated challenge given the key generation noise `x = (ρ, s, e)`: form the key pair,
draw a uniform message and a ciphertext from `uniformCiphertext`, and run `D` on them. -/
@[expose]
def prSimChallenge (x : Seed32 × RqVec params.k × RqVec params.k) : ProbComp Bool := do
  let keys := keygenCore ring encoding (prims.publicMatrix x.1) x.2.1 x.2.2
  let m ← $ᵗ Message
  let c ← uniformCiphertext encoding
  D ⟨keys.1, x.1⟩ m c

/-- **The first distinguisher for the key generation expansion problem.** On a sample `x`, run
the real challenge with the real encryption noise. -/
@[expose]
def prKeygenExpansionReduction (x : Seed32 × RqVec params.k × RqVec params.k) : ProbComp Bool :=
  (encExpansion prims).real >>= prChallenge ring prims D x

/-- **The distinguisher for the encryption expansion problem.** On a sample `y`, run the real
challenge with the ideal key generation noise. -/
@[expose]
def prEncExpansionReduction (y : RqVec params.k × RqVec params.k × Rq) : ProbComp Bool :=
  (keygenExpansion prims).ideal >>= fun x => prChallenge ring prims D x y

/-- **The reduction to the seeded key problem.** On a sample `(ρ, t̂)`, draw the encryption noise
with `idealKPKE.encryptNoise` and a uniform message. Encrypt the message under `t̂` and the matrix
expanded from `ρ`. Then run `D` on the public key `⟨ByteEncode_12(t̂), ρ⟩`, the message and the
ciphertext. -/
@[expose]
def prKeysReduction : LearningWithErrors.Adversary (mlkemMLWEKeysSeeded ring prims) :=
  fun sample => do
    let r ← idealKPKE.encryptNoise params
    let m ← $ᵗ Message
    D ⟨encoding.byteEncode12Vec sample.2, sample.1⟩ m
      (encryptCore ring encoding (prims.publicMatrix sample.1) sample.2 r.1 r.2.1 r.2.2 m)

/-- **The reduction to the seeded encryption problem.** On a sample `((ρ, t̂), (u, v))`, draw a
uniform message and form the ciphertext from `(u, v)` and the message with `ciphertextOfUV`. Then
run `D` on the public key `⟨ByteEncode_12(t̂), ρ⟩`, the message and the ciphertext. -/
@[expose]
def prEncReduction : LearningWithErrors.Adversary (mlkemMLWEEncSeeded ring prims) :=
  fun sample => do
    let m ← $ᵗ Message
    D ⟨encoding.byteEncode12Vec sample.1.2, sample.1.1⟩ m
      (ciphertextOfUV encoding sample.2.1 sample.2.2 m)

/-- **The second reduction to the seeded key problem.** On a sample `(ρ, t̂)`, draw a uniform
message and a ciphertext from `uniformCiphertext`, and run `D` on the public key
`⟨ByteEncode_12(t̂), ρ⟩`, the message and the ciphertext. -/
@[expose]
def prKeysRestoreReduction : LearningWithErrors.Adversary (mlkemMLWEKeysSeeded ring prims) :=
  fun sample => do
    let m ← $ᵗ Message
    let c ← uniformCiphertext encoding
    D ⟨encoding.byteEncode12Vec sample.2, sample.1⟩ m c

/-- **The second distinguisher for the key generation expansion problem.** On a sample `x`, run
the simulated challenge. -/
@[expose]
def prKeygenRestoreReduction (x : Seed32 × RqVec params.k × RqVec params.k) : ProbComp Bool :=
  prSimChallenge ring prims D x

/-- **The PR-CPA bound of K-PKE.** The sum of the advantages of the six reductions of this file.
Three are against the two expansion problems: two against key generation, one against
encryption. The other three are against the seeded problems: two against the key problem, one
against the encryption problem. -/
@[expose]
noncomputable def prCpaBound : ℝ≥0∞ :=
  (keygenExpansion prims).advantage (prKeygenExpansionReduction ring prims D) +
    (encExpansion prims).advantage (prEncExpansionReduction ring prims D) +
    LearningWithErrors.advantage (mlkemMLWEKeysSeeded ring prims) (prKeysReduction ring prims D) +
    LearningWithErrors.advantage (mlkemMLWEEncSeeded ring prims) (prEncReduction ring prims D) +
    LearningWithErrors.advantage (mlkemMLWEKeysSeeded ring prims)
      (prKeysRestoreReduction ring prims D) +
    (keygenExpansion prims).advantage (prKeygenRestoreReduction ring prims D)

/-! ## The games -/

/-- The real challenge with key generation noise `kg` and encryption noise `en`. -/
private def prGame (kg : ProbComp (Seed32 × RqVec params.k × RqVec params.k))
    (en : ProbComp (RqVec params.k × RqVec params.k × Rq)) : ProbComp Bool :=
  kg >>= fun x => en >>= fun y => prChallenge ring prims D x y

/-- The simulated challenge with key generation noise `kg`. -/
private def prSimGame (kg : ProbComp (Seed32 × RqVec params.k × RqVec params.k)) :
    ProbComp Bool :=
  kg >>= prSimChallenge ring prims D

/-- The real PR-CPA experiment has the distribution of the game with the real key generation
noise and the real encryption noise. -/
private theorem evalDist_PR_CPA_RealExperiment :
    𝒟[(asExplicitCoins params ring encoding prims).PR_CPA_RealExperiment D] =
      𝒟[prGame ring prims D (keygenExpansion prims).real (encExpansion prims).real] := by
  simp only [AsymmEncAlg.ExplicitCoins.PR_CPA_RealExperiment, prGame, prChallenge,
    asExplicitCoins, keygenFromSeed, keygenExpansion, encExpansion, encrypt, bind_assoc,
    pure_bind]
  refine evalDist_bind_congr _ _ _ fun d => ?_
  exact OracleComp.evalDist_bind_bind_swap _ _ _

/-- The ideal PR-CPA experiment for `uniformCiphertext` is the simulated game with the real key
generation noise. -/
private theorem PR_CPA_IdealExperiment_eq :
    (asExplicitCoins params ring encoding prims).PR_CPA_IdealExperiment
        (uniformCiphertext encoding) D =
      prSimGame ring prims D (keygenExpansion prims).real := by
  simp only [AsymmEncAlg.ExplicitCoins.PR_CPA_IdealExperiment, prSimGame, prSimChallenge,
    asExplicitCoins, keygenFromSeed, keygenExpansion, bind_assoc, pure_bind]

/-- Replacing the key generation noise by its ideal counterpart changes the distribution of the
real challenge by the advantage of `prKeygenExpansionReduction`. -/
private theorem boolDist_prGame_keygen :
    (𝒟[prGame ring prims D (keygenExpansion prims).real (encExpansion prims).real]).boolDist
        𝒟[prGame ring prims D (keygenExpansion prims).ideal (encExpansion prims).real] =
      (keygenExpansion prims).advantage (prKeygenExpansionReduction ring prims D) :=
  rfl

/-- Replacing the encryption noise by its ideal counterpart changes the distribution of the real
challenge by the advantage of `prEncExpansionReduction`. -/
private theorem boolDist_prGame_enc :
    (𝒟[prGame ring prims D (keygenExpansion prims).ideal (encExpansion prims).real]).boolDist
        𝒟[prGame ring prims D (keygenExpansion prims).ideal (encExpansion prims).ideal] =
      (encExpansion prims).advantage (prEncExpansionReduction ring prims D) := by
  have hswap : ∀ en : ProbComp (RqVec params.k × RqVec params.k × Rq),
      𝒟[prGame ring prims D (keygenExpansion prims).ideal en] =
        𝒟[en >>= prEncExpansionReduction ring prims D] := fun en =>
    OracleComp.evalDist_bind_bind_swap _ _ _
  rw [hswap, hswap]
  rfl

/-- With the ideal noise the real challenge is the real experiment of `prKeysReduction`. -/
private theorem prGame_ideal_eq_realExperiment_prKeysReduction :
    prGame ring prims D (keygenExpansion prims).ideal (encExpansion prims).ideal =
      LearningWithErrors.realExperiment (mlkemMLWEKeysSeeded ring prims)
        (prKeysReduction ring prims D) := by
  simp only [prGame, prChallenge, keygenExpansion, encExpansion, keygenCore,
    LearningWithErrors.realExperiment, LearningWithErrors.distr, mlkemMLWEKeysSeeded,
    mlkemMLWEKeysOf, prKeysReduction, encoding.byteDecode12Vec_byteEncode12Vec, bind_assoc,
    pure_bind, bind_map_left]

/-- The random experiment of `prKeysReduction`, in which `t̂` is uniform, has the distribution of
the real experiment of `prEncReduction`. -/
private theorem evalDist_randomExperiment_prKeysReduction :
    𝒟[LearningWithErrors.randomExperiment (mlkemMLWEKeysSeeded ring prims)
        (prKeysReduction ring prims D)] =
      𝒟[LearningWithErrors.realExperiment (mlkemMLWEEncSeeded ring prims)
        (prEncReduction ring prims D)] := by
  congr 1
  simp only [LearningWithErrors.randomExperiment, LearningWithErrors.uniformDistr,
    LearningWithErrors.realExperiment, LearningWithErrors.distr, mlkemMLWEKeysSeeded,
    mlkemMLWEKeysOf, mlkemMLWEEncSeeded, mlkemMLWEEncOf, prKeysReduction, prEncReduction,
    idealKPKE.encryptNoise, encryptCore, SampleableType.uniformSample_prod_eq_bind,
    Prod.mk_add_mk, bind_assoc, pure_bind]

/-- A uniform pair `(u, v)` absorbs the message: adding `μ` to `v` leaves it uniform. -/
private theorem evalDist_uniform_shift (msg : Message)
    (g : RqVec params.k × Rq → ProbComp Bool) :
    𝒟[($ᵗ (RqVec params.k × Rq)) >>= fun uv =>
        g (uv.1, uv.2 + encoding.decompress1 (encoding.byteDecode1 msg))] =
      𝒟[($ᵗ (RqVec params.k × Rq)) >>= g] := by
  have hbij : Function.Bijective fun uv : RqVec params.k × Rq =>
      (uv.1, uv.2 + encoding.decompress1 (encoding.byteDecode1 msg)) :=
    (Equiv.prodCongr (Equiv.refl _)
      (Equiv.addRight (encoding.decompress1 (encoding.byteDecode1 msg)))).bijective
  simpa only [bind_map_left] using
    ((SampleableType.map_uniformSample_evalDistEq_of_bijective hbij).bind_left g).evalDist_eq

/-- The random experiment of `prEncReduction` has the distribution of the random experiment of
`prKeysRestoreReduction`, whose ciphertext is simulated. -/
private theorem evalDist_randomExperiment_prEncReduction :
    𝒟[LearningWithErrors.randomExperiment (mlkemMLWEEncSeeded ring prims)
        (prEncReduction ring prims D)] =
      𝒟[LearningWithErrors.randomExperiment (mlkemMLWEKeysSeeded ring prims)
        (prKeysRestoreReduction ring prims D)] := by
  simp only [LearningWithErrors.randomExperiment, LearningWithErrors.uniformDistr,
    mlkemMLWEKeysSeeded, mlkemMLWEKeysOf, mlkemMLWEEncSeeded, mlkemMLWEEncOf, prEncReduction,
    prKeysRestoreReduction, uniformCiphertext,
    SampleableType.uniformSample_prod_eq_bind Seed32 (TqVec params.k), bind_assoc, pure_bind]
  refine evalDist_bind_congr _ _ _ fun rho => evalDist_bind_congr _ _ _ fun tHat => ?_
  refine (OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
  refine evalDist_bind_congr _ _ _ fun m => ?_
  exact evalDist_uniform_shift m fun w =>
    D ⟨encoding.byteEncode12Vec tHat, rho⟩ m
      { uEncoded := encoding.byteEncodeDUVec (encoding.compressDU w.1)
        vEncoded := encoding.byteEncodeDV (encoding.compressDV w.2) }

/-- The real experiment of `prKeysRestoreReduction` is the simulated game with the ideal key
generation noise. -/
private theorem realExperiment_prKeysRestoreReduction_eq :
    LearningWithErrors.realExperiment (mlkemMLWEKeysSeeded ring prims)
        (prKeysRestoreReduction ring prims D) =
      prSimGame ring prims D (keygenExpansion prims).ideal := by
  simp only [prSimGame, prSimChallenge, keygenExpansion, keygenCore,
    LearningWithErrors.realExperiment, LearningWithErrors.distr, mlkemMLWEKeysSeeded,
    mlkemMLWEKeysOf, prKeysRestoreReduction, bind_assoc, pure_bind, bind_map_left]

/-- A chain of seven measures on `Bool` has end-to-end Boolean distance at most the sum of the
distances of its six adjacent pairs. -/
private theorem boolDist_le_add_six (μ₀ μ₁ μ₂ μ₃ μ₄ μ₅ μ₆ : Measure Bool) :
    μ₀.boolDist μ₆ ≤ μ₀.boolDist μ₁ + μ₁.boolDist μ₂ + μ₂.boolDist μ₃ + μ₃.boolDist μ₄ +
      μ₄.boolDist μ₅ + μ₅.boolDist μ₆ := by
  calc μ₀.boolDist μ₆ ≤ μ₀.boolDist μ₅ + μ₅.boolDist μ₆ := Measure.boolDist_triangle _ _ _
    _ ≤ μ₀.boolDist μ₄ + μ₄.boolDist μ₅ + μ₅.boolDist μ₆ := by
        gcongr; exact Measure.boolDist_triangle _ _ _
    _ ≤ μ₀.boolDist μ₃ + μ₃.boolDist μ₄ + μ₄.boolDist μ₅ + μ₅.boolDist μ₆ := by
        gcongr; exact Measure.boolDist_triangle _ _ _
    _ ≤ μ₀.boolDist μ₂ + μ₂.boolDist μ₃ + μ₃.boolDist μ₄ + μ₄.boolDist μ₅ +
          μ₅.boolDist μ₆ := by
        gcongr; exact Measure.boolDist_triangle _ _ _
    _ ≤ _ := by gcongr; exact Measure.boolDist_triangle _ _ _

/-! ## The bound -/

/-- **PR-CPA security of the seed-expanded K-PKE.** The proof uses the public-key round trip
bundled in `Encoding` and needs no additional hypotheses. The PR-CPA advantage of every
distinguisher `D` against the concrete K-PKE for the simulator
`uniformCiphertext` is at most `prCpaBound ring prims D`. That bound adds the advantages of
`prKeygenExpansionReduction` and `prKeygenRestoreReduction` against `keygenExpansion`, of
`prEncExpansionReduction` against `encExpansion`, of `prKeysReduction` and
`prKeysRestoreReduction` against `mlkemMLWEKeysSeeded`, and of `prEncReduction` against
`mlkemMLWEEncSeeded`.

The bound depends on `D`, because each of the six reductions runs `D`. When it is small, `D` accepts
an honest encryption and a key- and message-independent simulation with nearly the same probability.
Bounds for a class of distinguishers can be used in a separate key-hiding argument. The theorem is
not an anonymity statement for ML-KEM. -/
theorem PR_CPA_Advantage_le :
    (asExplicitCoins params ring encoding prims).PR_CPA_Advantage (uniformCiphertext encoding) D ≤
      prCpaBound ring prims D := by
  rw [AsymmEncAlg.ExplicitCoins.PR_CPA_Advantage, evalDist_PR_CPA_RealExperiment,
    PR_CPA_IdealExperiment_eq]
  refine (boolDist_le_add_six _
    𝒟[prGame ring prims D (keygenExpansion prims).ideal (encExpansion prims).real]
    𝒟[prGame ring prims D (keygenExpansion prims).ideal (encExpansion prims).ideal]
    𝒟[LearningWithErrors.randomExperiment (mlkemMLWEKeysSeeded ring prims)
      (prKeysReduction ring prims D)]
    𝒟[LearningWithErrors.randomExperiment (mlkemMLWEEncSeeded ring prims)
      (prEncReduction ring prims D)]
    𝒟[prSimGame ring prims D (keygenExpansion prims).ideal] _).trans (le_of_eq ?_)
  rw [boolDist_prGame_keygen, boolDist_prGame_enc,
    prGame_ideal_eq_realExperiment_prKeysReduction, ← NoisyLearning.advantage_eq_boolDist,
    evalDist_randomExperiment_prKeysReduction, ← NoisyLearning.advantage_eq_boolDist,
    evalDist_randomExperiment_prEncReduction, ← realExperiment_prKeysRestoreReduction_eq,
    Measure.boolDist_comm 𝒟[LearningWithErrors.randomExperiment
      (mlkemMLWEKeysSeeded ring prims) (prKeysRestoreReduction ring prims D)],
    ← NoisyLearning.advantage_eq_boolDist, realExperiment_prKeysRestoreReduction_eq,
    Measure.boolDist_comm 𝒟[prSimGame ring prims D (keygenExpansion prims).ideal]]
  rfl

end KPKE

end MLKEM

end
