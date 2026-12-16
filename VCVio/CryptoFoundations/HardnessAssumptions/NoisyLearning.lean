/-
Copyright (c) 2026 Quang Dao, Oleksandr Vovkotrub. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Oleksandr Vovkotrub
-/

module
public import VCVio.CryptoFoundations.SecExp.Measure
public import VCVio.OracleComp.QueryTracking.QueryBound
public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.OracleComp.Constructions.UniformFinMeasure
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Noisy learning problems

This file defines `NoisyLearning.Problem`, the common shape of the decision and search
assumptions in the noisy linear learning family. A problem fixes samplers for a public challenge
`A`, a secret `s`, an error `e` and a reference value `u`, and a noiseless map `f`. In the
decision problem the adversary must distinguish `(A, f(s, A) + e)` from `(A, u)`. In the search
problem it receives `(A, f(s, A) + e)` and must output `s`.

Choosing the samplers gives the standard assumptions:

- **LWE** over `ZMod q`: uniform matrix challenge, uniform secret, and error drawn coordinatewise
  from a supplied sampler, for example a discrete Gaussian or a bounded distribution
  (`NoisyLearning.zmodMatrixProblem`).
- **Module- and ring-LWE**: the same matrix shape over a polynomial-ring coefficient type
  (`NoisyLearning.moduleMatrixProblem`, `NoisyLearning.ringProblem`).
- **LPN**: coefficients in `ZMod 2` with Bernoulli error (`NoisyLearning.lpnProblem`).
- **Short-secret variants**, such as the MLWE assumption of ML-DSA: the secret and error samplers
  draw from an `η`-bounded box instead of the whole coefficient type. They are obtained by
  supplying those samplers; this file does not define them.

The experiments (`NoisyLearning.game`, `NoisyLearning.realExperiment`,
`NoisyLearning.randomExperiment`, `NoisyLearning.searchExperiment`) and the advantages
(`NoisyLearning.advantage`, `NoisyLearning.searchAdvantage`) are stated once for every problem.
The module `LatticeCrypto.HardnessAssumptions.LearningWithErrors` re-exports these definitions in
the namespace `LearningWithErrors`.

## Main definitions

* `NoisyLearning.Problem Sample Secret Output`: the samplers and the noiseless map of a problem.
* `NoisyLearning.game problem adv`: flip a uniform bit `b`, give the adversary a real sample
  `(A, f(s, A) + e)` if `b = true` and a reference sample `(A, u)` otherwise, and return whether
  its guess `b'` equals `b`.
* `NoisyLearning.advantage problem adv`: the Boolean bias of `game`,
  `|Pr[b' = b] - Pr[b' ≠ b]|`. This is twice the textbook `|Pr[b' = b] - 1/2|`.
* `NoisyLearning.realExperiment`, `NoisyLearning.randomExperiment`: the adversary's output on a
  real sample and on a reference sample.
* `NoisyLearning.searchExperiment problem adv`: give the adversary a real sample and return
  whether its output equals the secret `s`.
* `NoisyLearning.searchAdvantage problem adv`: `Pr[searchExperiment problem adv = true]`.
* `NoisyLearning.matrixProblem`, `NoisyLearning.ringProblem`, `NoisyLearning.lpnProblem`: the
  matrix, ring and LPN instances.

## Main statements

* `NoisyLearning.advantage_eq_boolDist`: the decision advantage equals
  `|Pr[realExperiment = true] - Pr[randomExperiment = true]|`.
* `NoisyLearning.support_distr_subset_support_uniformDistr`: if the reference sampler can output
  every value, every real sample is a possible reference sample.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal Matrix

namespace NoisyLearning

/-- A generic noisy-learning problem instance.

`Sample` is the public challenge data (e.g. a matrix), `Secret` is the hidden
secret, and `Output` is the noisy linear output given to the adversary. The
same shape covers LWE, module-LWE, and LPN once the carrier and the samplers
are chosen. -/
structure Problem (Sample Secret Output : Type) where
  /-- Sampler for the public challenge (e.g. the matrix `A`). -/
  sampleChallenge : ProbComp Sample
  /-- Sampler for the hidden secret. Short-secret variants restrict this
  distribution; nothing in the experiments requires it to be uniform. -/
  sampleSecret : ProbComp Secret
  /-- Sampler for the additive error term. -/
  sampleError : ProbComp Output
  /-- The noiseless map, e.g. `fun s A => vecMul s A`. -/
  noiseless : Secret → Sample → Output
  /-- The sampler for the reference value `u`, which stands in for `f(s, A) + e` in the random
  world of the decision game. It is uniform in the instances of this file, but nothing in the
  experiments requires it to be uniform. -/
  sampleUniform : ProbComp Output

section Generic

variable {Sample Secret Output : Type}

/-- The real noisy-learning distribution `(A, f(s, A) + e)`. -/
def distr [Add Output] (problem : Problem Sample Secret Output) :
    ProbComp (Sample × Output) := do
  let challenge ← problem.sampleChallenge
  let secret ← problem.sampleSecret
  let error ← problem.sampleError
  return (challenge, problem.noiseless secret challenge + error)

/-- The matching reference distribution `(A, u)`. -/
def uniformDistr (problem : Problem Sample Secret Output) :
    ProbComp (Sample × Output) := do
  let challenge ← problem.sampleChallenge
  let uniform ← problem.sampleUniform
  return (challenge, uniform)

/-- If the reference sampler can output every value, every real sample `(A, f(s, A) + e)` is a
possible reference sample, so the real and reference distributions do not have disjoint supports.
For a uniform reference sampler `$ᵗ Output` the hypothesis is `support_uniformSample Output`. -/
theorem support_distr_subset_support_uniformDistr [Add Output]
    (problem : Problem Sample Secret Output) (h : support problem.sampleUniform = Set.univ) :
    support (distr problem) ⊆ support (uniformDistr problem) := by
  intro x hx
  simp only [distr, uniformDistr, mem_support_bind_iff, support_pure, Set.mem_singleton_iff,
    h, Set.mem_univ, true_and] at hx ⊢
  obtain ⟨challenge, hchallenge, _, -, _, -, rfl⟩ := hx
  exact ⟨challenge, hchallenge, _, rfl⟩

/-- A decisional adversary for a noisy-learning problem. -/
abbrev Adversary (_problem : Problem Sample Secret Output) :=
  Sample × Output → ProbComp Bool

/-- The decision game: flip a uniform bit `b`, give the adversary a sample from `distr` if
`b = true` and from `uniformDistr` otherwise, and return whether its guess `b'` equals `b`. -/
def game [Add Output] (problem : Problem Sample Secret Output)
    (adv : Adversary problem) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let sample ← if b then distr problem else uniformDistr problem
  let b' ← adv sample
  return (b == b')

/-- Distinguishing advantage for the decision game: its Boolean bias
`|Pr[b' = b] - Pr[b' ≠ b]|`, which is twice the textbook `|Pr[b' = b] - 1/2|`. By
`advantage_eq_boolDist` it equals `|Pr[realExperiment = true] - Pr[randomExperiment = true]|`. -/
noncomputable def advantage [Add Output] (problem : Problem Sample Secret Output)
    (adv : Adversary problem) : ℝ≥0∞ :=
  𝒟[game problem adv].boolBias

/-- The real world: the adversary sees a sample from the real distribution. -/
def realExperiment [Add Output] (problem : Problem Sample Secret Output)
    (adv : Adversary problem) : ProbComp Bool := do
  adv (← distr problem)

/-- The random world: the adversary sees a sample from the matching reference
distribution. -/
def randomExperiment (problem : Problem Sample Secret Output)
    (adv : Adversary problem) : ProbComp Bool := do
  adv (← uniformDistr problem)

/-- The decision advantage is the Boolean distance between `realExperiment` and
`randomExperiment`: `|Pr[realExperiment = true] - Pr[randomExperiment = true]|`. -/
theorem advantage_eq_boolDist [Add Output] (problem : Problem Sample Secret Output)
    (adv : Adversary problem) :
    advantage problem adv =
      𝒟[realExperiment problem adv].boolDist 𝒟[randomExperiment problem adv] := by
  rw [advantage, ← evalDist_boolBias_bind_uniformBool]
  simp only [game, realExperiment, randomExperiment, bind_assoc]

/-- A search adversary for a noisy-learning problem. -/
abbrev SearchAdversary (_problem : Problem Sample Secret Output) :=
  Sample × Output → ProbComp Secret

/-- Sample a noisy challenge and retain both the secret and the adversary's guess. -/
def searchRun [Add Output] (problem : Problem Sample Secret Output)
    (adv : SearchAdversary problem) : ProbComp ((Sample × Secret) × Secret) := do
  let challenge ← problem.sampleChallenge
  let secret ← problem.sampleSecret
  let error ← problem.sampleError
  let secret' ← adv (challenge, problem.noiseless secret challenge + error)
  return ((challenge, secret), secret')

/-- The search experiment: sample `A`, `s` and `e`, give the adversary `(A, f(s, A) + e)`, and
return whether its output equals `s`. -/
def searchExperiment [Add Output] [DecidableEq Secret]
    (problem : Problem Sample Secret Output) (adv : SearchAdversary problem) :
    ProbComp Bool := do
  let ((_, secret), secret') ← searchRun problem adv
  return decide (secret' = secret)

open scoped Classical in
/-- Search advantage: the probability that `searchExperiment` returns `true`. The definition uses
classical equality on secrets; `searchAdvantage_eq_evalDist_searchExperiment` restates it with
any `DecidableEq Secret` instance. -/
noncomputable def searchAdvantage [Add Output]
    (problem : Problem Sample Secret Output) (adv : SearchAdversary problem) : ℝ≥0∞ :=
  𝒟[searchExperiment problem adv] {true}

/-- The search advantage is the success mass of the search experiment under any decidable
equality on secrets. -/
theorem searchAdvantage_eq_evalDist_searchExperiment [Add Output] [DecidableEq Secret]
    (problem : Problem Sample Secret Output) (adv : SearchAdversary problem) :
    searchAdvantage problem adv = 𝒟[searchExperiment problem adv] {true} := by
  unfold searchAdvantage
  congr

end Generic

section MatrixProblems

variable {α : Type}

/-- The standard matrix-based constructor. Choosing `α = ZMod q` recovers
ordinary LWE, while choosing a finite polynomial-ring carrier `α` gives the
corresponding module-LWE-style experiment. -/
def matrixProblem (n m : ℕ) [Semiring α] [SampleableType α]
    (errSamp : ProbComp α) :
    Problem (Matrix (Fin n) (Fin m) α) (Fin n → α) (Fin m → α) where
  sampleChallenge := $ᵗ Matrix (Fin n) (Fin m) α
  sampleSecret := $ᵗ (Fin n → α)
  sampleError := ProbComp.sampleIID m errSamp
  noiseless := fun secret challenge => vecMul secret challenge
  sampleUniform := $ᵗ (Fin m → α)

/-- Ordinary LWE over `ZMod q` as a special case of `matrixProblem`. -/
def zmodMatrixProblem (n m q : ℕ) [NeZero q]
    (errSamp : ProbComp (ZMod q)) :
    Problem (Matrix (Fin n) (Fin m) (ZMod q)) (Fin n → ZMod q) (Fin m → ZMod q) :=
  matrixProblem (α := ZMod q) n m errSamp

/-- Module-LWE-style problems use the same experiment shape as ordinary LWE;
only the coefficient ring changes. This alias makes the intended instantiation
explicit at call sites. -/
def moduleMatrixProblem (n m : ℕ) [Semiring α] [SampleableType α]
    (errSamp : ProbComp α) :
    Problem (Matrix (Fin n) (Fin m) α) (Fin n → α) (Fin m → α) :=
  matrixProblem (α := α) n m errSamp

/-- Ring-LWE-style problems are the rank-one module case: a single ring element
challenge per sample column. -/
def ringProblem (m : ℕ) [Semiring α] [SampleableType α]
    (errSamp : ProbComp α) :
    Problem (Matrix (Fin 1) (Fin m) α) (Fin 1 → α) (Fin m → α) :=
  moduleMatrixProblem 1 m errSamp

/-- The ring problem is definitionally the rank-one module problem, so the two
decision advantages agree for every adversary. -/
lemma ringProblem_advantage (m : ℕ) [Semiring α] [SampleableType α]
    (errSamp : ProbComp α)
    (adv : Adversary (moduleMatrixProblem 1 m errSamp)) :
    advantage (ringProblem m errSamp) adv = advantage (moduleMatrixProblem 1 m errSamp) adv :=
  rfl

end MatrixProblems

section LPN

/-- A Bernoulli bit with bias `k / d`: sample uniformly from `Fin d` and test
membership in the first `k` values. `bernoulliBit k d` is `1` with probability
`k / d` (for `k ≤ d`). -/
def bernoulliBit (k d : ℕ) [NeZero d] : ProbComp (ZMod 2) := do
  let x ← $ᵗ Fin d
  return if x.val < k then 1 else 0

/-- Learning parity with noise: the `ZMod 2` matrix problem with Bernoulli
error of bias `k / d` in each coordinate. -/
def lpnProblem (n m k d : ℕ) [NeZero d] :
    Problem (Matrix (Fin n) (Fin m) (ZMod 2)) (Fin n → ZMod 2) (Fin m → ZMod 2) :=
  zmodMatrixProblem n m 2 (bernoulliBit k d)

end LPN

end NoisyLearning
