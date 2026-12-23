/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module
public import LatticeCrypto.MLKEM.SecurityINDCPA

/-!
# IND-CPA security of the seed-expanded K-PKE

`MLKEM.KPKE.asExplicitCoins` is the K-PKE of FIPS 203 Algorithms 13 and 14. Key generation expands
a uniform seed `d` into the matrix seed `ρ` and the noise seed `σ` with `G`. The matrix is
`SampleNTT(ρ)`, and the secret and error vectors are `PRF_η₁(σ, ·)` outputs. Encryption derives
the ephemeral secret and the errors from its coins with PRF_η₁ and PRF_η₂. This file bounds
its one-time IND-CPA advantage by the advantages of two Module-LWE reductions and of two
distinguishers against the seed expansion.

Seed expansion is the difference between that scheme and `MLKEM.sourcedKPKE` at the matrix source
`Primitives.publicMatrix`, whose secrets, errors and encryption noise are drawn directly from
CBD_η. Each of the two places where FIPS 203 derives noise from a seed is one
`ExpansionProblem`:

* `keygenExpansion`: the matrix seed and the noise vectors `(ρ, s, e)` computed from a uniform seed
  `d` versus a uniform `ρ` with `s` and `e` drawn from `cbdVec`.
* `encExpansion`: the encryption noise `(y, e₁, e₂)` computed from uniform coins versus
  `idealKPKE.encryptNoise`.

The proof replaces the key generation noise and then the encryption noise by their ideal
counterparts, and then applies `sourcedKPKE.IND_CPA_OneTime_Advantage_le` to the relabelled
adversary `KPKE.relabelAdversary`. The three hops are one-time IND-CPA advantages, which are
Boolean biases, so the bound is `2 * (...)` over the advantages of the four problems.

No property of `ring`, `encoding` or `prims` is assumed. The bound says nothing when a problem is
easy. For instance, if `prims.prfEta1` is constant, the real `s` and `e` of `keygenExpansion` are
constant while the ideal ones are drawn from CBD. That problem is then easy to distinguish, and
its advantage absorbs the whole bound.

## Main definitions

* `MLKEM.ExpansionProblem`: a pair of distributions, one computed from a seed and one ideal.
* `MLKEM.keygenExpansion`, `MLKEM.encExpansion`: the key generation and encryption expansion
  problems of a primitive bundle.
* `MLKEM.KPKE.relabelAdversary`: the adversary of `sourcedKPKE` at the seeded matrix source
  obtained from an adversary against the concrete K-PKE.
* `MLKEM.KPKE.keygenExpansionReduction`, `MLKEM.KPKE.encExpansionReduction`: the distinguishers
  of the two expansion problems.

## Main statement

* `MLKEM.KPKE.IND_CPA_OneTime_Advantage_le`: the one-time IND-CPA advantage of the concrete
  K-PKE is at most twice the sum of the advantages of `sourcedKPKE.keysReduction`,
  `sourcedKPKE.encReduction`, `keygenExpansionReduction` and `encExpansionReduction`.

## References

* NIST FIPS 203, *Module-Lattice-Based Key-Encapsulation Mechanism Standard* (2024),
  Algorithms 13 and 14.
-/

public section

open OracleComp ENNReal

namespace MLKEM

/-- A seed expansion problem over the sample type `S`. `real` computes a sample from seeds as the
standard does, and `ideal` draws it directly from the distribution the security proof wants. -/
structure ExpansionProblem (S : Type) where
  /-- The sample computed from uniform seeds. -/
  real : ProbComp S
  /-- The sample drawn directly from the ideal distribution. -/
  ideal : ProbComp S

namespace ExpansionProblem

variable {S : Type}

/-- The advantage of the distinguisher `D` against `P`: the distance between the probabilities
that `D` answers `true` on a real and on an ideal sample (`Measure.boolDist`). -/
@[expose] noncomputable def advantage (P : ExpansionProblem S) (D : S → ProbComp Bool) : ℝ≥0∞ :=
  (𝒟[P.real >>= D]).boolDist 𝒟[P.ideal >>= D]

end ExpansionProblem

section Problems

variable {params : Params} {encoding : Encoding params} (prims : Primitives params encoding)

/-- **The key generation expansion problem.** The real sample is the matrix seed and the secret
and error vectors that FIPS 203 Algorithm 13 computes from a uniform seed `d`: `(ρ, σ) = G(d)`,
`s = PRF_η₁(σ, 0..k-1)` and `e = PRF_η₁(σ, k..2k-1)`. The ideal sample is a uniform `ρ` with `s`
and `e` drawn from `cbdVec params.eta1`. -/
@[expose] def keygenExpansion : ExpansionProblem (Seed32 × RqVec params.k × RqVec params.k) where
  real := do
    let d ← $ᵗ Seed32
    let (rho, sigma) := prims.gKeygen d
    return (rho, prims.sampleVecEta1 sigma 0, prims.sampleVecEta1 sigma params.k)
  ideal := do
    let rho ← $ᵗ Seed32
    let s ← cbdVec params.eta1 params.k
    let e ← cbdVec params.eta1 params.k
    return (rho, s, e)

/-- **The encryption expansion problem.** The real sample is the ephemeral secret and the errors
that FIPS 203 Algorithm 14 derives from uniform coins `r`: `y = PRF_η₁(r, 0..k-1)`,
`e₁ = PRF_η₂(r, k..2k-1)` and `e₂ = PRF_η₂(r, 2k)`. The ideal sample is `idealKPKE.encryptNoise`. -/
@[expose] def encExpansion : ExpansionProblem (RqVec params.k × RqVec params.k × Rq) where
  real := do
    let r ← $ᵗ Coins
    return (prims.sampleVecEta1 r 0, prims.sampleVecEta2 r params.k,
      prims.prfEta2 r (2 * params.k))
  ideal := idealKPKE.encryptNoise params

end Problems

/-- Independent samplers `kg` and `en` can be moved ahead of the hidden bit and of the
adversary's first phase `choose`, without changing the distribution of the game. -/
theorem evalDist_coin_game_swap {X Y Z : Type} (kg : ProbComp X) (en : ProbComp Y)
    (choose : X → ProbComp Z) (fin : X → Y → Bool → Z → ProbComp Bool) :
    𝒟[($ᵗ Bool) >>= fun b => kg >>= fun x => choose x >>= fun z =>
        en >>= fun y => fin x y b z] =
      𝒟[kg >>= fun x => en >>= fun y => ($ᵗ Bool) >>= fun b => choose x >>= fun z =>
        fin x y b z] := by
  refine (OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
  refine evalDist_bind_congr _ _ _ fun x => ?_
  refine Eq.trans (evalDist_bind_congr _ _ _ fun b => OracleComp.evalDist_bind_bind_swap _ _ _) ?_
  exact OracleComp.evalDist_bind_bind_swap _ _ _

namespace KPKE

variable {params : Params} (ring : NTTRingOps) {encoding : Encoding params}
  (prims : Primitives params encoding)

/-- The concrete K-PKE of `asExplicitCoins`, as an `AsymmEncAlg ProbComp`. -/
noncomputable abbrev concreteKPKE : AsymmEncAlg ProbComp Message (PublicKey params encoding)
    (SecretKey params encoding) (Ciphertext params encoding) :=
  (asExplicitCoins params ring encoding prims).toAsymmEncAlg ProbCompRuntime.probComp

/-- The adversary against `sourcedKPKE` at the matrix source `prims.publicMatrix` that runs an
adversary against the concrete K-PKE on the public key `⟨t̂, ρ⟩` for the pair `(ρ, t̂)`. -/
@[expose] def relabelAdversary (adv : AsymmEncAlg.IND_CPA_OneTime_Adversary
    (concreteKPKE ring prims)) :
    AsymmEncAlg.IND_CPA_OneTime_Adversary
      (sourcedKPKE params ring encoding (Pub := Seed32) prims.publicMatrix) where
  State := adv.State
  chooseMessages := fun pk => adv.chooseMessages ⟨pk.2, pk.1⟩
  distinguish := adv.distinguish

variable (adv : AsymmEncAlg.IND_CPA_OneTime_Adversary (concreteKPKE ring prims))

/-- The challenge phase shared by the three games, given the key generation noise `x = (ρ, s, e)`
and the encryption noise `y`. It draws the hidden bit, gives the adversary the public key, encrypts
the chosen message with `y`, and returns whether the adversary guessed the bit. -/
@[expose] def hybridChallenge (x : Seed32 × RqVec params.k × RqVec params.k)
    (y : RqVec params.k × RqVec params.k × Rq) : ProbComp Bool := do
  let keys := keygenCore ring encoding (prims.publicMatrix x.1) x.2.1 x.2.2
  let b ← $ᵗ Bool
  let z ← adv.chooseMessages ⟨keys.1, x.1⟩
  let b' ← adv.distinguish z.2.2
    (encryptCore ring encoding (prims.publicMatrix x.1) (encoding.byteDecode12Vec keys.1)
      y.1 y.2.1 y.2.2 (if b then z.1 else z.2.1))
  return (b == b')

/-- The game with key generation noise `kg` and encryption noise `en`. -/
@[expose] def hybridGame (kg : ProbComp (Seed32 × RqVec params.k × RqVec params.k))
    (en : ProbComp (RqVec params.k × RqVec params.k × Rq)) : ProbComp Bool :=
  kg >>= fun x => en >>= fun y => hybridChallenge ring prims adv x y

/-- **The distinguisher for the key generation expansion problem.** On a sample `x`, run the game
with the real encryption noise. -/
@[expose] def keygenExpansionReduction (x : Seed32 × RqVec params.k × RqVec params.k) :
    ProbComp Bool :=
  (encExpansion prims).real >>= fun y => hybridChallenge ring prims adv x y

/-- **The distinguisher for the encryption expansion problem.** On a sample `y`, run the game
with the ideal key generation noise. -/
@[expose] def encExpansionReduction (y : RqVec params.k × RqVec params.k × Rq) : ProbComp Bool :=
  (keygenExpansion prims).ideal >>= fun x => hybridChallenge ring prims adv x y

/-! ## The games -/

/-- The one-time IND-CPA game of the concrete K-PKE has the distribution of the game with the
real key generation noise and the real encryption noise. -/
theorem evalDist_IND_CPA_OneTime_Game_eq_hybridGame_real :
    𝒟[AsymmEncAlg.IND_CPA_OneTime_Game adv ProbCompRuntime.probComp] =
      𝒟[hybridGame ring prims adv (keygenExpansion prims).real (encExpansion prims).real] := by
  refine Eq.trans ?_ ((evalDist_coin_game_swap (keygenExpansion prims).real
    (encExpansion prims).real
    (fun x => adv.chooseMessages
      ⟨(keygenCore ring encoding (prims.publicMatrix x.1) x.2.1 x.2.2).1, x.1⟩)
    (fun x y b z => adv.distinguish z.2.2
      (encryptCore ring encoding (prims.publicMatrix x.1)
        (encoding.byteDecode12Vec (keygenCore ring encoding (prims.publicMatrix x.1) x.2.1
          x.2.2).1) y.1 y.2.1 y.2.2 (if b then z.1 else z.2.1)) >>= fun b' =>
        return (b == b'))).trans ?_)
  · congr 1
    simp only [AsymmEncAlg.IND_CPA_OneTime_Game, ProbCompRuntime.probComp_liftProbComp,
      concreteKPKE, AsymmEncAlg.ExplicitCoins.toAsymmEncAlg, asExplicitCoins, keygenFromSeed,
      keygenExpansion, encExpansion, encrypt, bind_assoc, pure_bind]
  · congr 1

/-- With the ideal key generation noise and the ideal encryption noise, the game has the
distribution of the one-time IND-CPA game of `sourcedKPKE` at the matrix source
`prims.publicMatrix`. The relabelled adversary plays that game. -/
theorem evalDist_hybridGame_ideal_eq_IND_CPA_OneTime_Game :
    𝒟[hybridGame ring prims adv (keygenExpansion prims).ideal (encExpansion prims).ideal] =
      𝒟[AsymmEncAlg.IND_CPA_OneTime_Game (relabelAdversary ring prims adv)
        ProbCompRuntime.probComp] := by
  refine Eq.trans ?_ ((evalDist_coin_game_swap (keygenExpansion prims).ideal
    (encExpansion prims).ideal
    (fun x => adv.chooseMessages
      ⟨(keygenCore ring encoding (prims.publicMatrix x.1) x.2.1 x.2.2).1, x.1⟩)
    (fun x y b z => adv.distinguish z.2.2
      (encryptCore ring encoding (prims.publicMatrix x.1)
        (encoding.byteDecode12Vec (keygenCore ring encoding (prims.publicMatrix x.1) x.2.1
          x.2.2).1) y.1 y.2.1 y.2.2 (if b then z.1 else z.2.1)) >>= fun b' =>
        return (b == b'))).symm.trans ?_)
  · congr 1
  · congr 1
    simp only [AsymmEncAlg.IND_CPA_OneTime_Game, ProbCompRuntime.probComp_liftProbComp,
      relabelAdversary, sourcedKPKE, keygenExpansion, encExpansion, bind_assoc, pure_bind]

/-- Replacing the key generation noise by its ideal counterpart changes the distribution of the
game by the advantage of `keygenExpansionReduction`. -/
theorem boolDist_hybridGame_keygen :
    (𝒟[hybridGame ring prims adv (keygenExpansion prims).real (encExpansion prims).real]).boolDist
        𝒟[hybridGame ring prims adv (keygenExpansion prims).ideal (encExpansion prims).real] =
      (keygenExpansion prims).advantage (keygenExpansionReduction ring prims adv) :=
  rfl

/-- Replacing the encryption noise by its ideal counterpart changes the distribution of the game
by the advantage of `encExpansionReduction`. -/
theorem boolDist_hybridGame_enc :
    (𝒟[hybridGame ring prims adv (keygenExpansion prims).ideal (encExpansion prims).real]).boolDist
        𝒟[hybridGame ring prims adv (keygenExpansion prims).ideal (encExpansion prims).ideal] =
      (encExpansion prims).advantage (encExpansionReduction ring prims adv) := by
  have hswap : ∀ en : ProbComp (RqVec params.k × RqVec params.k × Rq),
      𝒟[hybridGame ring prims adv (keygenExpansion prims).ideal en] =
        𝒟[en >>= encExpansionReduction ring prims adv] := fun en =>
    OracleComp.evalDist_bind_bind_swap _ _ _
  rw [hswap, hswap]
  rfl

/-! ## The bound -/

/-- **One-time IND-CPA security of the seed-expanded K-PKE.** For every parameter record, `ring`,
encoding and `prims`, the one-time IND-CPA advantage of every adversary against the concrete K-PKE
is at most twice the sum of four advantages. Two are the `mlkemMLWEKeysSeeded` and
`mlkemMLWEEncSeeded` advantages of the two reductions of `sourcedKPKE` applied to the relabelled
adversary. The other two are the advantages of `keygenExpansionReduction` and
`encExpansionReduction` against the two expansion problems. -/
theorem IND_CPA_OneTime_Advantage_le :
    AsymmEncAlg.IND_CPA_OneTime_Advantage (concreteKPKE ring prims) ProbCompRuntime.probComp adv ≤
      2 * LearningWithErrors.advantage (mlkemMLWEKeysSeeded ring prims)
          (sourcedKPKE.keysReduction params ring encoding (Pub := Seed32) prims.publicMatrix
            (relabelAdversary ring prims adv)) +
        2 * LearningWithErrors.advantage (mlkemMLWEEncSeeded ring prims)
          (sourcedKPKE.encReduction params ring encoding (Pub := Seed32) prims.publicMatrix
            (relabelAdversary ring prims adv)) +
        2 * (keygenExpansion prims).advantage (keygenExpansionReduction ring prims adv) +
        2 * (encExpansion prims).advantage (encExpansionReduction ring prims adv) := by
  have hsourced := sourcedKPKE.IND_CPA_OneTime_Advantage_le params ring encoding
    (Pub := Seed32) prims.publicMatrix (relabelAdversary ring prims adv)
  rw [AsymmEncAlg.IND_CPA_OneTime_Advantage, ProbCompRuntime.probComp_evalDist,
    evalDist_IND_CPA_OneTime_Game_eq_hybridGame_real]
  rw [AsymmEncAlg.IND_CPA_OneTime_Advantage, ProbCompRuntime.probComp_evalDist,
    ← evalDist_hybridGame_ideal_eq_IND_CPA_OneTime_Game] at hsourced
  change _ ≤ 2 * LearningWithErrors.advantage (mlkemMLWEKeysSeeded ring prims) _ +
    2 * LearningWithErrors.advantage (mlkemMLWEEncSeeded ring prims) _ at hsourced
  have h1 := MeasureTheory.Measure.boolBias_le_add_two_mul_boolDist
    𝒟[hybridGame ring prims adv (keygenExpansion prims).real (encExpansion prims).real]
    𝒟[hybridGame ring prims adv (keygenExpansion prims).ideal (encExpansion prims).real]
  have h2 := MeasureTheory.Measure.boolBias_le_add_two_mul_boolDist
    𝒟[hybridGame ring prims adv (keygenExpansion prims).ideal (encExpansion prims).real]
    𝒟[hybridGame ring prims adv (keygenExpansion prims).ideal (encExpansion prims).ideal]
  rw [boolDist_hybridGame_keygen] at h1
  rw [boolDist_hybridGame_enc] at h2
  calc _ ≤ _ := h1
    _ ≤ _ := add_le_add_left h2 _
    _ ≤ _ := add_le_add_left (add_le_add_left hsourced _) _
    _ = _ := by ring

end KPKE

end MLKEM

end
