/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.OracleComp.QueryTracking.CountingOracle.AdaptiveMoment
public import VCVio.OracleComp.SimSemantics.StateT.Compensated

/-!
# Wald identities for Bernoulli trials without a cap

A stateful handler `so : QueryImpl spec (StateT σ ProbComp)` counts trials and successes in its
state (`OracleComp.BernoulliMoment.CountsTrialsUncapped`). Each query either leaves both counts
unchanged on every path or counts as one trial. A trial raises the trial count by one. It raises
the success count by one with probability `ENNReal.ofReal p` and otherwise leaves it unchanged.
The law `OracleComp.BernoulliMoment.CountsTrials` also imposes a cap on the number of trials.

For every computation and initial state, the final counts satisfy both Wald identities.

* `E[v] + p * n₀ = v₀ + p * E[n]`. Here the coefficient is `ENNReal.ofReal p`.
* For `p > 0`,
  `E[(v / p - n) ^ 2] + ((1 - p) / p) * n₀ = (v₀ / p - n₀) ^ 2 + ((1 - p) / p) * E[n]`.

Here `n` counts trials and `v` counts successes in the final state. Their initial values are
`n₀` and `v₀`. Earlier answers may determine the next query and when to stop. Each step increases
both sides of each identity by the same expected amount. Applying `QueryImpl.run_compensated`
in both directions gives equality for the whole run.

## Main definitions

* `OracleComp.BernoulliMoment.CountsTrialsUncapped so trials successes p`: every query of `so`
  leaves the counts unchanged or is one trial with success probability `p`.

## Main statements

* `OracleComp.BernoulliMoment.CountsTrialsUncapped.mean_step`,
  `OracleComp.BernoulliMoment.CountsTrialsUncapped.mean_step_successes`: one query raises the
  expected value of a function of the counts as much as it raises the expected trial charge.
* `OracleComp.BernoulliMoment.CountsTrialsUncapped.run_successes_eq`: the first Wald identity.
* `OracleComp.BernoulliMoment.CountsTrialsUncapped.run_centered_sq_eq`: the second Wald
  identity.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace OracleComp.BernoulliMoment

variable {ι σ γ : Type} {spec : OracleSpec ι}

/-- `CountsTrialsUncapped so trials successes p` says that each query `t` of `so`, from each state
`s`, does one of two things. A nontrial leaves both counts unchanged on every supported
outcome. A trial increments `trials` by one and increments `successes` by either zero or one.
The probability of an increment in `successes` is `ENNReal.ofReal p`. -/
@[expose] def CountsTrialsUncapped (so : QueryImpl spec (StateT σ ProbComp))
    (trials successes : σ → ℕ) (p : ℝ) : Prop :=
  ∀ t s,
    (∀ z ∈ support ((so t).run s), trials z.2 = trials s ∧ successes z.2 = successes s) ∨
    (Pr{let z ← (so t).run s}[successes z.2 = successes s + 1] = ENNReal.ofReal p ∧
      ∀ z ∈ support ((so t).run s), trials z.2 = trials s + 1 ∧
        (successes z.2 = successes s + 1 ∨ successes z.2 = successes s))

/-- A trial counter with a cap counts trials without one. -/
theorem CountsTrials.uncapped {so : QueryImpl spec (StateT σ ProbComp)}
    {trials successes : σ → ℕ} {p : ℝ} {q : ℕ} (h : CountsTrials so trials successes p q) :
    CountsTrialsUncapped so trials successes p := fun t s =>
  (h t s).imp_right fun h => h.2

/-- **One step.** Let `value` be a function of the success and trial counts. Suppose one trial
raises its expected value by `cost`, from any counts, whenever `p` is a probability. Then one
query of `so` from `s` raises the expected `value` exactly as much as it raises the expected
`cost * trials`. -/
theorem CountsTrialsUncapped.mean_step {so : QueryImpl spec (StateT σ ProbComp)}
    {trials successes : σ → ℕ} {p : ℝ} (law : CountsTrialsUncapped so trials successes p)
    (value : ℕ → ℕ → ℝ≥0∞) (cost : ℝ≥0∞)
    (trial : ENNReal.ofReal p ≤ 1 → ∀ v n, ENNReal.ofReal p * value (v + 1) (n + 1) +
      (1 - ENNReal.ofReal p) * value v (n + 1) = value v n + cost)
    (t : spec.Domain) (s : σ) :
    let m := (so t).run s
    (∑' z, Pr{let u ← m}[u = z] * value (successes z.2) (trials z.2)) + cost * trials s =
      value (successes s) (trials s) + ∑' z, Pr{let u ← m}[u = z] * (cost * trials z.2) := by
  classical
  intro m
  rcases law t s with idle | ⟨rate, counts⟩
  · rw [tsum_prEvent_mul_of_const_on_support m fun z hz => by rw [(idle z hz).1, (idle z hz).2],
      tsum_prEvent_mul_of_const_on_support m fun z hz => by rw [(idle z hz).1]]
  let hit (z : spec.Range t × σ) := successes z.2 = successes s + 1
  have rate : Pr{let z ← m}[hit z] = ENNReal.ofReal p := rate
  rw [tsum_prEvent_mul_eq_of_ite m _ hit (value (successes s + 1) (trials s + 1))
      (value (successes s) (trials s + 1)) (fun z hz => by
        obtain ⟨n, cases⟩ := counts z hz
        by_cases h : hit z
        · rw [ite_eq_left h, n, show successes z.2 = successes s + 1 from h]
        · rw [ite_eq_right h, n, cases.resolve_left h]),
    tsum_prEvent_mul_of_const_on_support m fun z hz => by rw [(counts z hz).1],
    prEvent_not_eq_one_sub, rate, trial (by rw [← rate]; exact prEvent_le_one ..)]
  push_cast
  ring

/-- **One step of the first moment.** One query of `so` from `s` raises the expected success count
exactly as much as it raises `p` times the expected trial count. -/
theorem CountsTrialsUncapped.mean_step_successes {so : QueryImpl spec (StateT σ ProbComp)}
    {trials successes : σ → ℕ} {p : ℝ} (law : CountsTrialsUncapped so trials successes p)
    (t : spec.Domain) (s : σ) :
    let m := (so t).run s
    (∑' z, Pr{let u ← m}[u = z] * (successes z.2 : ℝ≥0∞)) + ENNReal.ofReal p * trials s =
      successes s + ∑' z, Pr{let u ← m}[u = z] * (ENNReal.ofReal p * trials z.2) := by
  refine law.mean_step (fun v _ => v) _ (fun le v _ => ?_) t s
  push_cast
  calc ENNReal.ofReal p * (v + 1) + (1 - ENNReal.ofReal p) * v
      = (ENNReal.ofReal p + (1 - ENNReal.ofReal p)) * v + ENNReal.ofReal p := by ring
    _ = v + ENNReal.ofReal p := by rw [add_tsub_cancel_of_le le, one_mul]

/-- If one trial raises the expected `value` by `cost`, whatever the counts so far, then a run
raises the expected `value` by `cost` times the expected number of trials it makes. -/
private theorem run_value_eq {so : QueryImpl spec (StateT σ ProbComp)}
    {trials successes : σ → ℕ} (value : ℕ → ℕ → ℝ≥0∞) {cost : ℝ≥0∞} (finite : cost ≠ ⊤)
    (finiteValue : ∀ v n, value v n ≠ ⊤)
    (step : ∀ t s,
      (∑' z, Pr{let u ← (so t).run s}[u = z] * value (successes z.2) (trials z.2)) +
        cost * trials s =
      value (successes s) (trials s) +
        ∑' z, Pr{let u ← (so t).run s}[u = z] * (cost * trials z.2))
    (oa : OracleComp spec γ) (s : σ) :
    let m := (simulateQ so oa).run s
    (∑' z, Pr{let u ← m}[u = z] * value (successes z.2) (trials z.2)) + cost * trials s =
      value (successes s) (trials s) + cost * ∑' z, Pr{let u ← m}[u = z] * (trials z.2 : ℝ≥0∞) := by
  intro m
  let payoff (b : σ) := value (successes b) (trials b)
  let charge (b : σ) := cost * trials b
  have inv : so.PreservesInv (fun _ => True) := fun _ _ _ _ _ => trivial
  have upper := QueryImpl.run_compensated so _ inv payoff charge
    (fun _ _ => ENNReal.mul_ne_top finite (ENNReal.natCast_ne_top _))
    (fun t b _ => (step t b).le) oa s trivial
  have lower := QueryImpl.run_compensated so _ inv charge payoff
    (fun _ _ => finiteValue _ _)
    (fun t b _ => by simpa only [add_comm] using (step t b).ge) oa s trivial
  have eq := le_antisymm upper (by simpa only [add_comm] using lower)
  convert eq using 2
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun z => mul_left_comm _ _ _

/-- **First Wald identity.** Let `so` count trials with success probability `p`
(`CountsTrialsUncapped so trials successes p`). For every computation `oa` and initial state `s`,
the expected final success count of `(simulateQ so oa).run s`, plus `p` times the initial trial
count, equals the initial success count plus `p` times the expected final trial count. -/
theorem CountsTrialsUncapped.run_successes_eq {so : QueryImpl spec (StateT σ ProbComp)}
    {trials successes : σ → ℕ} {p : ℝ} (law : CountsTrialsUncapped so trials successes p)
    (oa : OracleComp spec γ) (s : σ) :
    let m := (simulateQ so oa).run s
    (∑' z, Pr{let u ← m}[u = z] * (successes z.2 : ℝ≥0∞)) + ENNReal.ofReal p * trials s =
      successes s + ENNReal.ofReal p * ∑' z, Pr{let u ← m}[u = z] * (trials z.2 : ℝ≥0∞) :=
  run_value_eq (fun v _ => v) ENNReal.ofReal_ne_top
    (fun v _ => ENNReal.natCast_ne_top v) law.mean_step_successes oa s

/-- **Second Wald identity.** Let `so` count trials with success probability `p > 0`
(`CountsTrialsUncapped so trials successes p`). For every computation `oa` and initial state `s`,
consider the squared centered count `(v / p - n) ^ 2` of `(simulateQ so oa).run s`. Its expected
final value, plus `(1 - p) / p` times the initial trial count, equals its initial value plus
`(1 - p) / p` times the expected final trial count. -/
theorem CountsTrialsUncapped.run_centered_sq_eq {so : QueryImpl spec (StateT σ ProbComp)}
    {trials successes : σ → ℕ} {p : ℝ} (hp : 0 < p)
    (law : CountsTrialsUncapped so trials successes p) (oa : OracleComp spec γ) (s : σ) :
    let m := (simulateQ so oa).run s
    (∑' z, Pr{let u ← m}[u = z] *
        ENNReal.ofReal (((successes z.2 : ℝ) / p - trials z.2) ^ 2)) +
      ENNReal.ofReal ((1 - p) / p) * trials s =
      ENNReal.ofReal (((successes s : ℝ) / p - trials s) ^ 2) +
        ENNReal.ofReal ((1 - p) / p) * ∑' z, Pr{let u ← m}[u = z] * (trials z.2 : ℝ≥0∞) := by
  let value (v n : ℕ) := ENNReal.ofReal (((v : ℝ) / p - n) ^ 2)
  refine run_value_eq value ENNReal.ofReal_ne_top (fun _ _ => ENNReal.ofReal_ne_top)
    (law.mean_step value (ENNReal.ofReal ((1 - p) / p)) fun le v n => ?_) oa s
  have q := sub_nonneg.mpr (ENNReal.ofReal_le_one.mp le)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hp.le, ← ENNReal.ofReal_mul hp.le,
    ← ENNReal.ofReal_mul q, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (div_nonneg q hp.le)]
  congr 1
  push_cast
  field_simp
  ring

end OracleComp.BernoulliMoment
