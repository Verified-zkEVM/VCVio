/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module
public import LatticeCrypto.MLKEM.SecurityMLWE
public import LatticeCrypto.MLKEM.Concrete.NTT

/-!
# Tests for the Module-LWE problems of ML-KEM

- At rank `k = 0` the key problem has a single possible target, so every adversary has advantage
  `0`, for every transform and every `η`.
- At ML-KEM-512, where `η₁ = 3` and `η₂ = 2` differ, each problem samples its secret and error
  with the noise widths of FIPS 203.
- At ML-KEM-768 with the FIPS 203 NTT, the support certificates apply through ordinary imports,
  with the problem types written at `k = 3`.
-/

public section

open OracleComp

namespace MLKEM.SecurityMLWETest

/-! ## Rank zero

The real target `Â ∘ NTT(s) + NTT(e)` and the reference target are both vectors of length `0`,
so the real and reference samples have the same distribution. This test fails if the key
problem's target type or its samplers change so that the rank-zero case is no longer trivial. -/

example (eta1 eta2 du dv : ℕ) (ring : NTTRingOps)
    (adv : LearningWithErrors.Adversary
      (mlkemMLWEKeys { k := 0, eta1 := eta1, eta2 := eta2, du := du, dv := dv } ring)) :
    LearningWithErrors.advantage
      (mlkemMLWEKeys { k := 0, eta1 := eta1, eta2 := eta2, du := du, dv := dv } ring) adv = 0 := by
  rw [NoisyLearning.advantage_eq_boolDist]
  have hv : ∀ v : TqVec 0, v = #v[] := fun v => Vector.ext fun i hi => absurd hi (Nat.not_lt_zero i)
  have hreal : 𝒟[NoisyLearning.realExperiment
      (mlkemMLWEKeys { k := 0, eta1 := eta1, eta2 := eta2, du := du, dv := dv } ring) adv] =
      𝒟[NoisyLearning.randomExperiment
      (mlkemMLWEKeys { k := 0, eta1 := eta1, eta2 := eta2, du := du, dv := dv } ring) adv] := by
    simp only [NoisyLearning.realExperiment, NoisyLearning.randomExperiment, NoisyLearning.distr,
      NoisyLearning.uniformDistr, mlkemMLWEKeys, bind_assoc, pure_bind]
    refine evalDist_bind_congr _ _ _ fun aHat => ?_
    have hl : ∀ s : RqVec 0, ∀ e : TqVec 0,
        adv (aHat, ring.matVecMul aHat (ring.nttVec s) + e) = adv (aHat, #v[]) :=
      fun s e => by rw [hv (ring.matVecMul aHat (ring.nttVec s) + e)]
    have hr : (fun u : TqVec 0 => adv (aHat, u)) = fun _ => adv (aHat, #v[]) :=
      funext fun u => by rw [hv u]
    simp only [hl]
    rw [hr]
    simp only [OracleComp.evalDist_bind_const]
  rw [hreal, MeasureTheory.Measure.boolDist_self]

/-! ## Noise widths at ML-KEM-512

The secret and error distributions of the two problems at ML-KEM-512, the approved parameter set
with `η₁ ≠ η₂` (`η₁ = η₂ = 2` at ML-KEM-768 and ML-KEM-1024). No theorem's statement depends on
them. These tests fail if a problem samples with the wrong one of `η₁` and `η₂`. -/

example : (mlkemMLWEKeys mlkem512 Concrete.concreteNTTRingOps).sampleSecret = cbdVec 3 2 := rfl

example : (mlkemMLWEKeys mlkem512 Concrete.concreteNTTRingOps).sampleError =
    Concrete.concreteNTTRingOps.nttVec <$> cbdVec 3 2 := rfl

example : (mlkemMLWEEnc mlkem512 Concrete.concreteNTTRingOps).sampleSecret = cbdVec 3 2 := rfl

example : (mlkemMLWEEnc mlkem512 Concrete.concreteNTTRingOps).sampleError =
    (do
      let e1 ← cbdVec 2 2
      let e2 ← Concrete.cbdSample 2
      return (e1, e2)) := rfl

/-! ## ML-KEM-768

The certificates at the approved parameter set ML-KEM-768 (`k = 3`) with the FIPS 203 NTT.
Writing the problem types at `k = 3` checks that downstream statements can name them through
ordinary imports. These tests fail if a certificate gains a hypothesis. -/

example :
    support (LearningWithErrors.distr
        (mlkemMLWEKeys mlkem768 Concrete.concreteNTTRingOps :
          LearningWithErrors.Problem (TqMatrix 3 3) (RqVec 3) (TqVec 3))) ⊆
      support (LearningWithErrors.uniformDistr
        (mlkemMLWEKeys mlkem768 Concrete.concreteNTTRingOps)) :=
  support_distr_mlkemMLWEKeys_subset mlkem768 Concrete.concreteNTTRingOps

example :
    support (LearningWithErrors.distr
        (mlkemMLWEEnc mlkem768 Concrete.concreteNTTRingOps :
          LearningWithErrors.Problem (TqMatrix 3 3 × TqVec 3) (RqVec 3) (RqVec 3 × Rq))) ⊆
      support (LearningWithErrors.uniformDistr
        (mlkemMLWEEnc mlkem768 Concrete.concreteNTTRingOps)) :=
  support_distr_mlkemMLWEEnc_subset mlkem768 Concrete.concreteNTTRingOps

end MLKEM.SecurityMLWETest
