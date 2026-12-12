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

/-- **Per-key guessing bound.** At a fixed key pair, if every output mass of the trapdoor sampler
is at most `δ`, then any function `A` of the target reproduces the hidden preimage
`x ← trapdoorSample pk sk y` of a uniform target `y` with probability at most `δ`:
`∑ₓ Pr[trap = x] · Pr[A y = x] ≤ δ · 1` for every `y`. -/
theorem prEvent_programmedPreimage_le_of_prEvent_trapdoorSample_le [DecidableEq Domain]
    {pk : PK} {sk : SK} {δ : ℝ≥0∞}
    (h : ∀ (y : Range) (x : Domain), Pr{let z ← psf.trapdoorSample pk sk y}[z = x] ≤ δ)
    (A : Range → ProbComp Domain) :
    Pr{let z ← (do
      let y ← ($ᵗ Range : ProbComp Range)
      let x ← psf.trapdoorSample pk sk y
      let x' ← A y
      pure (decide (x' = x)) : ProbComp Bool)}[z = true] ≤ δ := by
  refine prEvent_bind_le_of_forall_le _ _ _ fun y => ?_
  have hinner : ∀ x : Domain,
      Pr{let z ← A y >>= fun x' => pure (decide (x' = x))}[z = true] = Pr{let z ← A y}[z = x] := by
    intro x
    rw [OracleComp.prEvent_bind_eq_tsum]
    refine (tsum_eq_single x fun x' hx' => ?_).trans (by simp)
    simp [hx']
  calc Pr{let z ← (psf.trapdoorSample pk sk y >>= fun x =>
        A y >>= fun x' => pure (decide (x' = x)))}[z = true]
      = ∑' x : Domain, Pr{let z ← psf.trapdoorSample pk sk y}[z = x] * Pr{let z ← A y}[z = x] := by
        rw [OracleComp.prEvent_bind_eq_tsum]
        exact tsum_congr fun x => by rw [hinner]
    _ ≤ ∑' x : Domain, δ * Pr{let z ← A y}[z = x] :=
        tsum_le_tsum fun x => mul_le_mul' (h y x) le_rfl
    _ = δ * ∑' x : Domain, Pr{let z ← A y}[z = x] := ENNReal.tsum_mul_left
    _ ≤ δ * 1 := mul_le_mul' le_rfl (OracleComp.tsum_prEvent_le_one _)
    _ = δ := mul_one _

/-- **Guessing-probability bound for the programmed-preimage experiment.**  The hidden
preimage `x ← trapdoorSample pk sk y` is drawn after the adversary's view `(pk, y)` is fixed
and is never revealed, so any adversary's chance of reproducing it exactly is at most the
sampler's largest pointwise mass (`prEvent_programmedPreimage_le_of_prEvent_trapdoorSample_le`),
averaged over honest keys and targets. -/
theorem programmedPreimageAdvantage_le_trapdoorGuessingProbability [DecidableEq Domain]
    (adversary : ProgrammedPreimageAdversary
      (PK := PK) (Domain := Domain) (Range := Range)) :
    programmedPreimageAdvantage (psf := psf) (hr := hr) adversary ≤
      trapdoorGuessingProbability psf hr := by
  unfold programmedPreimageAdvantage programmedPreimageExperiment
  rw [← prEvent_eq_evalDist_singleton]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun pksk hmem => ?_
  obtain ⟨pk, sk⟩ := pksk
  exact prEvent_programmedPreimage_le_of_prEvent_trapdoorSample_le psf (fun y x =>
    le_iSup_of_le (pk, sk) (le_iSup_of_le hmem (le_iSup_of_le y
      (le_iSup (fun x => Pr{let z ← psf.trapdoorSample pk sk y}[z = x]) x)))) (adversary pk)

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
    programmedPreimageAdvantage (psf := psf) (hr := hr) adversary ≤ ε := by
  refine le_trans
    (programmedPreimageAdvantage_le_trapdoorGuessingProbability psf hr adversary) ?_
  refine iSup_le fun pksk => iSup_le fun hmem => iSup_le fun y => iSup_le fun x => ?_
  exact h pksk.1 pksk.2 hmem y x

end GPVHashAndSign
