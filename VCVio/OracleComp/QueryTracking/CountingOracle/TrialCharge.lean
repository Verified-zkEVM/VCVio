/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import VCVio.OracleComp.QueryTracking.CountingOracle.FirstMoment
public import VCVio.EvalDist.Kernel
public import PolyFun.PFunctor.Free.Measure.StatefulExpectedCharge

/-!
# Expected trial count as an expected charge

This file computes the expected number of trials of a handler `so` that satisfies
`OracleComp.BernoulliMoment.CountsTrials so n v p q` (defined in `AdaptiveMoment.lean`) as an
expected charge in the sense of PolyFun's `PFunctor.OpSpec.statefulExpectedCharge`. Each query `t`
in state `s` is charged the probability that it is a trial, that is, that it raises the trial
count `n` by one. `OracleComp.BernoulliMoment.trialCharge so n` is this charge, and the
weakest-precondition fold `PFunctor.FreeM.wpFold (trialCharge so n) body.toFreeM (fun _ _ => 0) s`
adds up the charges of the queries that `body` makes, in expectation over the answers and states
that `so` produces. The computation may decide adaptively when to stop.

## Main definitions

* `OracleComp.BernoulliMoment.trialCharge so n`: charge each query the probability that it raises
  the trial count `n`.

## Main statements

* `OracleComp.BernoulliMoment.CountsTrials.expected_trials_eq_charge`: the expected final trial
  count is the initial trial count plus the expected charge.
* `OracleComp.BernoulliMoment.CountsTrials.expected_successes_eq_charge`: from zero counts, the
  expected final success count is `p` times the expected charge.
-/

public section

namespace OracleComp.BernoulliMoment

open OracleSpec MeasureTheory PFunctor
open scoped ENNReal

variable {ι σ γ : Type} {spec : OracleSpec ι}

/-- `trialCharge so n` charges a query `t` in state `s` the probability
`Pr{let z ← (so t).run s}[n z.2 = n s + 1]` that it raises the trial count by one, and averages
the continuation over the joint distribution of the answer and the next state of `(so t).run s`.
It is `PFunctor.OpSpec.statefulExpectedCharge` with these charges. Its fold
`PFunctor.FreeM.wpFold (trialCharge so n) body.toFreeM (fun _ _ => 0) s` is the expected sum of
the charges over a run of `body`. -/
@[expose] noncomputable def trialCharge (so : QueryImpl spec (StateT σ ProbComp))
    (n : σ → ℕ) : OpSpec spec.toPFunctor (σ → ℝ≥0∞) :=
  letI : MeasurableSpace σ := ⊤
  letI : (t : ι) → MeasurableSpace (spec.Range t) := fun _ => ⊤
  OpSpec.statefulExpectedCharge
    (fun t => evalDistKernelOfDiscrete (so t).run)
    (fun t s => Pr{let z ← (so t).run s}[n z.2 = n s + 1])

private theorem trialCharge_step (so : QueryImpl spec (StateT σ ProbComp)) (n : σ → ℕ)
    (t : ι) (k : spec.Range t → σ → ℝ≥0∞) (s : σ) :
    trialCharge so n t k s = Pr{let z ← (so t).run s}[n z.2 = n s + 1] +
      ∑' z, Pr{let u ← (so t).run s}[u = z] * k z.1 z.2 := by
  let : MeasurableSpace σ := ⊤
  let : (t : ι) → MeasurableSpace (spec.Range t) := fun _ => ⊤
  -- The joint reply has finite support even when the answer and state types are uncountable.
  let m := (so t).run s
  have hs := support_finite m
  simp only [trialCharge, OpSpec.statefulExpectedCharge_apply, evalDistKernelOfDiscrete_apply]
  congr 1
  rw [lintegral_eq_tsum_mul_of_ae_mem_countable hs.countable
    (evalDist.ae_of_forall_mem_support m _ hs.measurableSet fun _ h => h)]
  apply tsum_congr
  intro z
  rw [← prEvent_eq_evalDist_singleton]

private theorem mean_next_trials {so : QueryImpl spec (StateT σ ProbComp)} {n v : σ → ℕ}
    {p : ℝ} {q : ℕ} (law : CountsTrials so n v p q) (t : ι) (s : σ) :
    (∑' z, Pr{let u ← (so t).run s}[u = z] * (n z.2 : ℝ≥0∞)) =
      n s + Pr{let z ← (so t).run s}[n z.2 = n s + 1] := by
  rcases law t s with idle | ⟨_, _, active⟩
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ (fun z hz => by rw [(idle z hz).1]; omega),
      add_zero]
    exact tsum_prEvent_mul_of_const_on_support _ fun z hz => by rw [(idle z hz).1]
  · rw [prEvent_eq_one_of_forall_mem_support _ _ (fun z hz => (active z hz).1)]
    exact tsum_prEvent_mul_of_const_on_support _ fun z hz => by simp [(active z hz).1]

/-- If `so` counts trials (`CountsTrials so n v p q`), the expected final trial count of
`(simulateQ so body).run s` is the initial count `n s` plus the expected charge of `body` under
`trialCharge so n`. -/
theorem CountsTrials.expected_trials_eq_charge {so : QueryImpl spec (StateT σ ProbComp)}
    {n v : σ → ℕ} {p : ℝ} {q : ℕ} (law : CountsTrials so n v p q)
    (body : OracleComp spec γ) (s : σ) :
    (∑' z, Pr{let u ← (simulateQ so body).run s}[u = z] * (n z.2 : ℝ≥0∞)) =
      n s + FreeM.wpFold (trialCharge so n) body.toFreeM (fun _ _ => 0) s := by
  induction body using OracleComp.inductionOn generalizing s with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, tsum_prEvent_pure_mul,
      OracleComp.toFreeM, FreeM.wpFold_pure, add_zero]
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, tsum_prEvent_bind_mul]
    change _ = n s + trialCharge so n t
      (fun y => FreeM.wpFold (trialCharge so n) (k y).toFreeM (fun _ _ => 0)) s
    simp_rw [ih, mul_add]
    rw [tsum_add, mean_next_trials law t s, trialCharge_step, add_assoc]

/-- If `so` counts trials with rate `p` (`CountsTrials so n v p q`) and the run starts from zero
trials and zero successes, the expected final success count of `(simulateQ so body).run s` is `p`
times the expected charge of `body` under `trialCharge so n`. -/
theorem CountsTrials.expected_successes_eq_charge {so : QueryImpl spec (StateT σ ProbComp)}
    {n v : σ → ℕ} {p : ℝ} {q : ℕ} (law : CountsTrials so n v p q)
    (body : OracleComp spec γ) (s : σ) (trials : n s = 0) (successes : v s = 0) :
    (∑' z, Pr{let u ← (simulateQ so body).run s}[u = z] * (v z.2 : ℝ≥0∞)) =
      ENNReal.ofReal p * FreeM.wpFold (trialCharge so n) body.toFreeM (fun _ _ => 0) s := by
  rw [expected_successes law body s trials successes, law.expected_trials_eq_charge, trials]
  simp

end OracleComp.BernoulliMoment
