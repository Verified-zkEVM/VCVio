/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module
public import LatticeCrypto.HardnessAssumptions.LearningWithErrors
public import LatticeCrypto.MLKEM.Concrete.CBD

/-!
# Module-LWE problems of ML-KEM

This file fixes the two decisional Module-LWE problems on which the IND-CPA security of K-PKE,
the public-key encryption component of ML-KEM, rests. Both are `NoisyLearning.Problem`
instances with secrets and errors from the centered binomial distribution CBD_η of FIPS 203
Algorithm 8, and both use a uniform public matrix in place of the matrix that FIPS 203 expands
from the seed `ρ` with `SampleNTT`.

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
* `MLKEM.mlkemMLWEKeys`: the key generation problem.
* `MLKEM.mlkemMLWEEnc`: the encryption problem.

## Main statements

* `MLKEM.support_distr_mlkemMLWEKeys_subset`, `MLKEM.support_distr_mlkemMLWEEnc_subset`: every
  real sample of each problem is a possible sample of its reference distribution.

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

/-- **The key generation Module-LWE problem of ML-KEM.** The public challenge is a uniform
matrix `Â` over `T_q`, the secret `s` and the error `e` are drawn by `cbdVec params.eta1`, and the
decision target is `t̂ = Â ∘ NTT(s) + NTT(e)` versus a uniform vector over `T_q`. This is the
noisy linear system of K-PKE key generation (FIPS 203 Algorithm 13, line 18) with the matrix
sampled uniformly instead of expanded from a seed. It is the hardness assumption for replacing
the public key vector `t̂` by a uniform vector. -/
@[expose] def mlkemMLWEKeys (params : Params) (ring : NTTRingOps) :
    LearningWithErrors.Problem (TqMatrix params.k params.k) (RqVec params.k) (TqVec params.k)
    where
  sampleChallenge := $ᵗ (TqMatrix params.k params.k)
  sampleSecret := cbdVec params.eta1 params.k
  sampleError := ring.nttVec <$> cbdVec params.eta1 params.k
  noiseless := fun s aHat => ring.matVecMul aHat (ring.nttVec s)
  sampleUniform := $ᵗ (TqVec params.k)

/-- **The encryption Module-LWE problem of ML-KEM.** The public challenge is a uniform pair
`(Â, t̂)` of a matrix and a vector over `T_q`, the secret `y` is drawn by `cbdVec params.eta1`,
and the error `(e₁, e₂)` is drawn by `cbdVec params.eta2` and `Concrete.cbdSample params.eta2`.
The decision target is the pair `u = NTT⁻¹(Âᵀ ∘ NTT(y)) + e₁`, `v = NTT⁻¹(t̂ᵀ ∘ NTT(y)) + e₂`
versus a uniform pair over `R_q`. These are the ciphertext components of K-PKE encryption
(FIPS 203 Algorithm 14, lines 19 and 21) before the message is added and before compression.
It is the hardness assumption for replacing `(u, v)` by uniform values once `t̂` is uniform. -/
@[expose] def mlkemMLWEEnc (params : Params) (ring : NTTRingOps) :
    LearningWithErrors.Problem (TqMatrix params.k params.k × TqVec params.k) (RqVec params.k)
      (RqVec params.k × Rq) where
  sampleChallenge := $ᵗ (TqMatrix params.k params.k × TqVec params.k)
  sampleSecret := cbdVec params.eta1 params.k
  sampleError := do
    let e1 ← cbdVec params.eta2 params.k
    let e2 ← Concrete.cbdSample params.eta2
    return (e1, e2)
  noiseless := fun y challenge =>
    (ring.invNTTVec (ring.matTransposeVecMul challenge.1 (ring.nttVec y)),
      ring.invNTT (ring.dot challenge.2 (ring.nttVec y)))
  sampleUniform := $ᵗ (RqVec params.k × Rq)

/-! ## Non-degeneracy

A problem whose real and reference samples have disjoint supports is solved with advantage one by
testing support membership. The two theorems below exclude this for both problems, for every
parameter record and every transform operations `ring`. They use only that the reference sampler
is uniform, and with `OracleComp.support_nonempty` the inclusion rules out disjoint supports. They
do not show that either problem is hard: at `η = 0` the noise of `samplePolyCBD` is zero, and at
`k = 0` `mlkemMLWEEnc` has no secret, its target being the noise `e₂` alone. -/

/-- Every real sample `(Â, Â ∘ NTT(s) + NTT(e))` of `mlkemMLWEKeys` is a possible sample of its
reference distribution. -/
theorem support_distr_mlkemMLWEKeys_subset (params : Params) (ring : NTTRingOps) :
    support (LearningWithErrors.distr (mlkemMLWEKeys params ring)) ⊆
      support (LearningWithErrors.uniformDistr (mlkemMLWEKeys params ring)) := by
  intro x hx
  simp only [NoisyLearning.distr, NoisyLearning.uniformDistr, mlkemMLWEKeys,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx ⊢
  obtain ⟨aHat, haHat, _, -, _, -, rfl⟩ := hx
  exact ⟨aHat, haHat, _, mem_support_uniformSample _, rfl⟩

/-- Every real sample `((Â, t̂), (u, v))` of `mlkemMLWEEnc` is a possible sample of its reference
distribution. -/
theorem support_distr_mlkemMLWEEnc_subset (params : Params) (ring : NTTRingOps) :
    support (LearningWithErrors.distr (mlkemMLWEEnc params ring)) ⊆
      support (LearningWithErrors.uniformDistr (mlkemMLWEEnc params ring)) := by
  intro x hx
  simp only [NoisyLearning.distr, NoisyLearning.uniformDistr, mlkemMLWEEnc,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx ⊢
  obtain ⟨challenge, hchallenge, _, -, _, -, rfl⟩ := hx
  exact ⟨challenge, hchallenge, _, mem_support_uniformSample _, rfl⟩

end MLKEM
