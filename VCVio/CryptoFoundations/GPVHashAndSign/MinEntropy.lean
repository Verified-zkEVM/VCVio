/-
Copyright (c) 2026 Oleksandr Vovkotrub. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oleksandr Vovkotrub
-/

module

public import VCVio.CryptoFoundations.GPVHashAndSign.Basic

/-! # GPV Hash-and-Sign: Min-Entropy Bound for the Programmed-Preimage Experiment

In the exact-match experiment `GPVHashAndSign.programmedPreimageExperiment`, the challenger draws an
honest key pair, a uniform target `y`, and a hidden short preimage `x ← trapdoorSample pk sk y`;
the adversary sees only `(pk, y)` and wins by naming `x` exactly.  Since the hidden draw is
never observed, the best possible strategy is to guess the single most likely preimage, so the
advantage is bounded by the *guessing probability* of the trapdoor sampler — the largest
pointwise output mass it assigns at any honest key and target, i.e. `2^(-H∞)` for the sampler's
min-entropy `H∞`.

* `trapdoorGuessingProbability` — the guessing probability of `psf.trapdoorSample`: the
  supremum of pointwise output masses over honestly generated keys and all targets.
* `programmedPreimageAdvantage_le_trapdoorGuessingProbability` — the generic bound: every
  programmed-preimage adversary's advantage is at most that guessing probability.
* `programmedPreimageAdvantage_le_of_prEvent_trapdoorSample_le` — hypothesis form: a
  uniform pointwise bound `ε` on the sampler's masses at honest keys bounds the advantage
  by `ε`.

For an ideal discrete-Gaussian trapdoor sampler (as in GPV08), the guessing probability is
the maximal mass of the coset Gaussian, which is negligible once the width exceeds the
smoothing parameter of the lattice (GPV08 Lemma 2.10); instantiating `ε` with such a bound
turns the exact-match branch of `GPVHashAndSign.euf_cma_collision_bound` into a concrete
negligible term.
-/

public section

open OracleComp OracleSpec ENNReal

namespace GPVHashAndSign

variable {PK SK Domain Range : Type}
  {p : PK → SK → Bool}
  [SampleableType Range]
  (psf : PreimageSampleableFunction PK SK Domain Range)
  (hr : GenerableRelation PK SK p)

/-- The *guessing probability* of the trapdoor sampler: the supremum, over honestly generated
key pairs and all targets, of the largest pointwise output mass of `psf.trapdoorSample`.  This
is `2^(-H∞)` for the least min-entropy `H∞` the sampler attains at an honest key; it bounds
the chance of naming an unobserved sample exactly
(`programmedPreimageAdvantage_le_trapdoorGuessingProbability`). -/
noncomputable def trapdoorGuessingProbability : ℝ≥0∞ :=
  ⨆ pksk ∈ support hr.gen, ⨆ y : Range, ⨆ x : Domain,
    Pr{let z ← psf.trapdoorSample pksk.1 pksk.2 y}[z = x]

/-- **Guessing-probability bound for the programmed-preimage experiment.**  The hidden
preimage `x ← trapdoorSample pk sk y` is drawn after the adversary's view `(pk, y)` is fixed
and is never revealed, so it is independent of the adversary's answer. For each fixed answer `x'`
the experiment succeeds with probability `Pr[trap = x'] ≤ ⨆ₓ Pr[trap = x]`, and this bound survives
averaging over answers, honest keys and targets. -/
theorem programmedPreimageAdvantage_le_trapdoorGuessingProbability [DecidableEq Domain]
    (adversary : ProgrammedPreimageAdversary
      (PK := PK) (Domain := Domain) (Range := Range)) :
    programmedPreimageAdvantage (psf := psf) (hr := hr) adversary ≤
      trapdoorGuessingProbability psf hr := by
  rw [programmedPreimageAdvantage, programmedPreimageExperiment, ← prEvent_eq_evalDist_singleton]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun ⟨pk, sk⟩ hmem =>
    prEvent_bind_le_of_forall_le _ _ _ fun y => ?_
  -- The two draws are independent, so fix the adversary's answer `x'` first.
  rw [(EvalDistEq.bind_bind_swap _ _ _).prEvent_eq]
  refine prEvent_bind_le_of_forall_le _ _ _ fun x' => ?_
  simp only [prEvent_norm, decide_eq_true_eq, eq_comm (a := x')]
  exact le_iSup₂_of_le (pk, sk) hmem (le_iSup₂_of_le y x' le_rfl)

/-- Hypothesis form of the guessing-probability bound: a uniform pointwise bound `ε` on the
trapdoor sampler's output masses at honestly generated keys bounds every programmed-preimage
adversary's advantage by `ε`.  This is the shape consumed by the exact-match hypothesis
`hMinEntropy` of `euf_cma_collision_bound`. -/
theorem programmedPreimageAdvantage_le_of_prEvent_trapdoorSample_le [DecidableEq Domain]
    (adversary : ProgrammedPreimageAdversary
      (PK := PK) (Domain := Domain) (Range := Range))
    {ε : ℝ≥0∞}
    (h : ∀ pk sk, (pk, sk) ∈ support hr.gen → ∀ (y : Range) (x : Domain),
      Pr{let z ← psf.trapdoorSample pk sk y}[z = x] ≤ ε) :
    programmedPreimageAdvantage (psf := psf) (hr := hr) adversary ≤ ε :=
  (programmedPreimageAdvantage_le_trapdoorGuessingProbability psf hr adversary).trans <|
    iSup₂_le fun pksk hmem => iSup₂_le (h pksk.1 pksk.2 hmem)

end GPVHashAndSign
