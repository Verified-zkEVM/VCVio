/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module
public import LatticeCrypto.HardnessAssumptions.LearningWithErrors
public import LatticeCrypto.MLKEM.Concrete.CBD
public import LatticeCrypto.MLKEM.Primitives

/-!
# Module-LWE problems of ML-KEM

This file fixes the two decisional Module-LWE problems on which the IND-CPA security of K-PKE,
the public-key encryption component of ML-KEM, rests. Both are `NoisyLearning.Problem`
instances with secrets and errors from the centered binomial distribution CBD_η of FIPS 203
Algorithm 8. Both take the public matrix from a uniform public value `p` through a map
`matrix : Pub → TqMatrix`. With `matrix = id` the matrix is uniform, in place of the matrix that
FIPS 203 expands from the seed `ρ` with `SampleNTT`; with `Pub = Seed32` and
`matrix = Primitives.publicMatrix` it is that expanded matrix.

* The key problem `mlkemMLWEKeys` is the noisy linear system of K-PKE key generation
  (FIPS 203 Algorithm 13, line 18): `t̂ = Â ∘ NTT(s) + NTT(e)` with `s, e ← CBD_η₁^k`.
* The encryption problem `mlkemMLWEEnc` is the pair `(u, v)` of K-PKE encryption
  (FIPS 203 Algorithm 14, lines 19 and 21) before the message is added and before compression:
  `u = NTT⁻¹(Âᵀ ∘ NTT(y)) + e₁` and `v = NTT⁻¹(t̂ᵀ ∘ NTT(y)) + e₂` with `y ← CBD_η₁^k`,
  `e₁ ← CBD_η₂^k` and `e₂ ← CBD_η₂`. Its public challenge is the pair `(Â, t̂)`, that is the
  `(k + 1) × k` matrix with rows `Âᵀ` and `t̂ᵀ`.

The transform operations `ring` are a parameter, and no transform law is assumed. With the FIPS 203
NTT (`MLKEM.Concrete.concreteNTTRingOps`) and an approved parameter set they are the problems of the
ideal K-PKE, in which the matrix is uniform and the noise is sampled directly, where FIPS 203
derives both from seeds.

## Main definitions

* `MLKEM.cbdVec`: `k` independent polynomials from CBD_η.
* `MLKEM.mlkemMLWEKeysOf`, `MLKEM.mlkemMLWEEncOf`: the key generation and encryption problems
  for any matrix source.
* `MLKEM.mlkemMLWEKeys`, `MLKEM.mlkemMLWEEnc`: their uniform-matrix cases.
* `MLKEM.mlkemMLWEKeysSeeded`, `MLKEM.mlkemMLWEEncSeeded`: their cases with the matrix expanded
  from a seed.

## References

* NIST FIPS 203, *Module-Lattice-Based Key-Encapsulation Mechanism Standard* (2024),
  Algorithms 8, 13 and 14.
-/

public section

open OracleComp

namespace MLKEM

/-- Sample `k` polynomials independently from the centered binomial distribution CBD_η.
Each polynomial is drawn by `Concrete.cbdSample`, which applies SamplePolyCBD_η
(FIPS 203 Algorithm 8) to `64η` uniform bytes. -/
@[expose] def cbdVec (eta k : ℕ) : ProbComp (RqVec k) :=
  Vector.ofFn <$> ProbComp.sampleIID k (Concrete.cbdSample eta)

/-- The key generation Module-LWE problem over a public challenge of type `Pub`, drawn uniformly,
whose public matrix is `matrix p`. The secret `s` and the error `e` are drawn by
`cbdVec params.eta1`, and the decision target is `t̂ = Â ∘ NTT(s) + NTT(e)` with `Â = matrix p`,
versus a uniform vector over `T_q`. -/
@[expose] def mlkemMLWEKeysOf (params : Params) (ring : NTTRingOps) {Pub : Type}
    [SampleableType Pub] (matrix : Pub → TqMatrix params.k params.k) :
    LearningWithErrors.Problem Pub (RqVec params.k) (TqVec params.k) where
  sampleChallenge := $ᵗ Pub
  sampleSecret := cbdVec params.eta1 params.k
  sampleError := ring.nttVec <$> cbdVec params.eta1 params.k
  noiseless := fun s p => ring.matVecMul (matrix p) (ring.nttVec s)
  sampleUniform := $ᵗ (TqVec params.k)

/-- The encryption Module-LWE problem over a public challenge `p` of type `Pub`, drawn uniformly,
with `Â = matrix p`, together with a uniform vector `t̂` over `T_q`. The secret `y` is drawn by
`cbdVec params.eta1`, and the error `(e₁, e₂)` is drawn by `cbdVec params.eta2` and
`Concrete.cbdSample params.eta2`. The decision target is
`u = NTT⁻¹(Âᵀ ∘ NTT(y)) + e₁`, `v = NTT⁻¹(t̂ᵀ ∘ NTT(y)) + e₂` versus a uniform pair over
`R_q`. -/
@[expose] def mlkemMLWEEncOf (params : Params) (ring : NTTRingOps) {Pub : Type}
    [SampleableType Pub] (matrix : Pub → TqMatrix params.k params.k) :
    LearningWithErrors.Problem (Pub × TqVec params.k) (RqVec params.k)
      (RqVec params.k × Rq) where
  sampleChallenge := $ᵗ (Pub × TqVec params.k)
  sampleSecret := cbdVec params.eta1 params.k
  sampleError := do
    let e1 ← cbdVec params.eta2 params.k
    let e2 ← Concrete.cbdSample params.eta2
    return (e1, e2)
  noiseless := fun y challenge =>
    (ring.invNTTVec (ring.matTransposeVecMul (matrix challenge.1) (ring.nttVec y)),
      ring.invNTT (ring.dot challenge.2 (ring.nttVec y)))
  sampleUniform := $ᵗ (RqVec params.k × Rq)

/-- **The key generation Module-LWE problem of ML-KEM.** The public challenge is a uniform
matrix `Â` over `T_q`, the secret `s` and the error `e` are drawn by `cbdVec params.eta1`, and the
decision target is `t̂ = Â ∘ NTT(s) + NTT(e)` versus a uniform vector over `T_q`. This is the
noisy linear system of K-PKE key generation (FIPS 203 Algorithm 13, line 18) with the matrix
sampled uniformly instead of expanded from a seed. It is the hardness assumption for replacing
the public key vector `t̂` by a uniform vector. -/
@[expose] def mlkemMLWEKeys (params : Params) (ring : NTTRingOps) :
    LearningWithErrors.Problem (TqMatrix params.k params.k) (RqVec params.k) (TqVec params.k) :=
  mlkemMLWEKeysOf params ring (Pub := TqMatrix params.k params.k) id

/-- **The encryption Module-LWE problem of ML-KEM.** The public challenge is a uniform pair
`(Â, t̂)` of a matrix and a vector over `T_q`, the secret `y` is drawn by `cbdVec params.eta1`,
and the error `(e₁, e₂)` is drawn by `cbdVec params.eta2` and `Concrete.cbdSample params.eta2`.
The decision target is the pair `u = NTT⁻¹(Âᵀ ∘ NTT(y)) + e₁`, `v = NTT⁻¹(t̂ᵀ ∘ NTT(y)) + e₂`
versus a uniform pair over `R_q`. These are the ciphertext components of K-PKE encryption
(FIPS 203 Algorithm 14, lines 19 and 21) before the message is added and before compression.
It is the hardness assumption for replacing `(u, v)` by uniform values once `t̂` is uniform. -/
@[expose] def mlkemMLWEEnc (params : Params) (ring : NTTRingOps) :
    LearningWithErrors.Problem (TqMatrix params.k params.k × TqVec params.k) (RqVec params.k)
      (RqVec params.k × Rq) :=
  mlkemMLWEEncOf params ring (Pub := TqMatrix params.k params.k) id

/-- **The seeded key generation Module-LWE problem of ML-KEM.** As `mlkemMLWEKeys`, but the
public challenge is the seed `ρ`, drawn uniformly, and the matrix is `Â = prims.publicMatrix ρ`.
This is the matrix FIPS 203 Algorithm 13 uses, with entry `SampleNTT(ρ ‖ j ‖ i)` in row `i` and
column `j`. A distinguisher receives the seed and may recompute `Â` itself. No theorem relates it
to the uniform-matrix form `mlkemMLWEKeys`. Replacing the challenge matrix by one expanded from a
fresh seed preserves the uniform branch but not the real branch, which depends on the matrix the
secret was multiplied with. The same caveat holds for `mldsaMLWEShort`. -/
@[expose] def mlkemMLWEKeysSeeded {params : Params} {encoding : Encoding params}
    (ring : NTTRingOps) (prims : Primitives params encoding) :
    LearningWithErrors.Problem Seed32 (RqVec params.k) (TqVec params.k) :=
  mlkemMLWEKeysOf params ring (Pub := Seed32) prims.publicMatrix

/-- **The seeded encryption Module-LWE problem of ML-KEM.** As `mlkemMLWEEnc`, but the matrix is
`Â = prims.publicMatrix ρ` for a uniform public seed `ρ`; the public challenge is `(ρ, t̂)`. The
docstring of `mlkemMLWEKeysSeeded` states why no reduction to `mlkemMLWEEnc` is claimed. -/
@[expose] def mlkemMLWEEncSeeded {params : Params} {encoding : Encoding params}
    (ring : NTTRingOps) (prims : Primitives params encoding) :
    LearningWithErrors.Problem (Seed32 × TqVec params.k) (RqVec params.k)
      (RqVec params.k × Rq) :=
  mlkemMLWEEncOf params ring (Pub := Seed32) prims.publicMatrix

/-! ## Non-degeneracy

A problem whose real and reference samples have disjoint supports is solved with advantage one by
testing support membership. `NoisyLearning.support_distr_subset_support_uniformDistr` excludes this
for both problems, for every parameter record and every transform operations `ring`: their
reference samplers are uniform, so its hypothesis is `support_uniformSample`, and with
`OracleComp.support_nonempty` the inclusion rules out disjoint supports. This does not show that
either problem is hard: at `η = 0` the noise of `samplePolyCBD` is zero, and at `k = 0`
`mlkemMLWEEnc` has no secret, its target being the noise `e₂` alone. -/

end MLKEM
