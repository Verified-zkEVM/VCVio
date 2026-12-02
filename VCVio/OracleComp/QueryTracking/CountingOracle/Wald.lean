/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.OracleComp.QueryTracking.CountingOracle.AdaptiveMoment
public import VCVio.OracleComp.SimSemantics.StateT.Compensated
import all VCVio.OracleComp.QueryTracking.CountingOracle.AdaptiveMoment

/-!
# Wald identities for Bernoulli trials without a cap

A stateful handler `so : QueryImpl spec (StateT σ ProbComp)` counts trials and successes in its
state when every query either leaves both counts unchanged on every path, or is one trial: the
trial count rises by one, and the success count rises by one with probability `p` and otherwise
stays the same (`OracleComp.BernoulliMoment.CountsTrialsUncapped`). Unlike
`OracleComp.BernoulliMoment.CountsTrials`, there is no cap on the number of trials.

For every computation run with such a handler from any state, the two Wald identities hold as
inequalities, with expectations over the final state of the run:

* `E[v] + p * n₀ ≤ v₀ + p * E[n]`;
* `E[(v / p - n) ^ 2] + ((1 - p) / p) * n₀ ≤ (v₀ / p - n₀) ^ 2 + ((1 - p) / p) * E[n]`,

where `n` and `v` are the final trial and success counts and `n₀` and `v₀` the initial ones. The
computation may choose its queries and when to stop based on earlier answers. Both follow from
`QueryImpl.run_compensated`, since a trial raises the left side and the right side of each
identity by the same expected amount.

## Main definitions

* `OracleComp.BernoulliMoment.CountsTrialsUncapped so trials successes p`: every query of `so`
  leaves the counts unchanged or is one trial with success probability `p`.

## Main statements

* `OracleComp.BernoulliMoment.run_successes_le`: the first Wald identity.
* `OracleComp.BernoulliMoment.run_centered_sq_le`: the second Wald identity.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace OracleComp.BernoulliMoment

variable {ι σ γ : Type} {spec : OracleSpec ι}

/-- `CountsTrialsUncapped so trials successes p` says that each query `t` of `so`, from each state
`s`, does one of two things. Either every reachable result leaves `trials` and `successes`
unchanged, or the query is a trial: every reachable result has `trials` one higher and
`successes` one higher or unchanged, and `successes` rises with probability exactly `p`. -/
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

/-- If one trial raises the expected `value` by `cost`, whatever the counts so far, then every run
raises the expected `value` by at most `cost` times the expected number of trials. -/
private theorem run_value_le {so : QueryImpl spec (StateT σ ProbComp)}
    {trials successes : σ → ℕ} {p : ℝ} (hp : 0 ≤ p)
    (law : CountsTrialsUncapped so trials successes p) (value : ℕ → ℕ → ℝ≥0∞) {cost : ℝ≥0∞}
    (finite : cost ≠ ⊤)
    (trial : ∀ v n, ENNReal.ofReal p * value (v + 1) (n + 1) +
      ENNReal.ofReal (1 - p) * value v (n + 1) = value v n + cost)
    (oa : OracleComp spec γ) (s : σ) :
    let m := (simulateQ so oa).run s
    (∑' z, Pr{let u ← m}[u = z] * value (successes z.2) (trials z.2)) + cost * trials s ≤
      value (successes s) (trials s) + cost * ∑' z, Pr{let u ← m}[u = z] * (trials z.2 : ℝ≥0∞) := by
  classical
  intro m
  have inv : so.PreservesInv (fun _ => True) := fun _ _ _ _ _ => trivial
  have run := QueryImpl.run_compensated so _ inv (fun b => value (successes b) (trials b))
    (fun b => cost * trials b) (fun _ _ => ENNReal.mul_ne_top finite (ENNReal.natCast_ne_top _))
    (fun t b _ => ?_) oa s trivial
  · convert run using 2
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun z => mul_left_comm _ _ _
  let step := (so t).run b
  rcases law t b with idle | ⟨rate, counts⟩
  · rw [tsum_prEvent_mul_of_const_on_support step fun z hz => by rw [(idle z hz).1, (idle z hz).2],
      tsum_prEvent_mul_of_const_on_support step fun z hz => by rw [(idle z hz).1]]
  let hit (z : spec.Range t × σ) := successes z.2 = successes b + 1
  have miss : Pr{let z ← step}[¬hit z] = ENNReal.ofReal (1 - p) := by
    rw [prEvent_not_eq_one_sub, show Pr{let z ← step}[hit z] = _ from rate,
      ENNReal.ofReal_sub 1 hp, ENNReal.ofReal_one]
  rw [mean_two step _ hit (value (successes b + 1) (trials b + 1))
      (value (successes b) (trials b + 1)) (fun z hz => by
        obtain ⟨n, cases⟩ := counts z hz
        by_cases h : hit z
        · rw [ite_eq_left h, n, show successes z.2 = successes b + 1 from h]
        · rw [ite_eq_right h, n, cases.resolve_left h]),
    tsum_prEvent_mul_of_const_on_support step fun z hz => by rw [(counts z hz).1],
    show Pr{let z ← step}[hit z] = _ from rate, miss, trial]
  push_cast
  rw [mul_add, mul_one]
  exact le_of_eq (by ac_rfl)

/-- **First Wald identity.** Let `so` count trials with success probability `p ≤ 1`
(`CountsTrialsUncapped so trials successes p`). For every computation `oa` and initial state `s`,
the expected final success count of `(simulateQ so oa).run s` plus `p` times the initial trial
count is at most the initial success count plus `p` times the expected final trial count. -/
theorem run_successes_le {so : QueryImpl spec (StateT σ ProbComp)}
    {trials successes : σ → ℕ} {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (law : CountsTrialsUncapped so trials successes p) (oa : OracleComp spec γ) (s : σ) :
    let m := (simulateQ so oa).run s
    (∑' z, Pr{let u ← m}[u = z] * (successes z.2 : ℝ≥0∞)) + ENNReal.ofReal p * trials s ≤
      successes s + ENNReal.ofReal p * ∑' z, Pr{let u ← m}[u = z] * (trials z.2 : ℝ≥0∞) := by
  refine run_value_le hp law (fun v _ => v) ENNReal.ofReal_ne_top (fun v _ => ?_) oa s
  have total : ENNReal.ofReal p + ENNReal.ofReal (1 - p) = 1 := by
    rw [← ENNReal.ofReal_add hp (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]
  push_cast
  calc ENNReal.ofReal p * (v + 1) + ENNReal.ofReal (1 - p) * v
      = (ENNReal.ofReal p + ENNReal.ofReal (1 - p)) * v + ENNReal.ofReal p := by ring
    _ = v + ENNReal.ofReal p := by rw [total, one_mul]

/-- **Second Wald identity.** Let `so` count trials with success probability `0 < p ≤ 1`
(`CountsTrialsUncapped so trials successes p`). For every computation `oa` and initial state `s`,
the expected final squared centered count `(v / p - n) ^ 2` of `(simulateQ so oa).run s` plus
`(1 - p) / p` times the initial trial count is at most the initial squared centered count plus
`(1 - p) / p` times the expected final trial count. -/
theorem run_centered_sq_le {so : QueryImpl spec (StateT σ ProbComp)}
    {trials successes : σ → ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (law : CountsTrialsUncapped so trials successes p) (oa : OracleComp spec γ) (s : σ) :
    let m := (simulateQ so oa).run s
    (∑' z, Pr{let u ← m}[u = z] *
        ENNReal.ofReal (((successes z.2 : ℝ) / p - trials z.2) ^ 2)) +
      ENNReal.ofReal ((1 - p) / p) * trials s ≤
      ENNReal.ofReal (((successes s : ℝ) / p - trials s) ^ 2) +
        ENNReal.ofReal ((1 - p) / p) * ∑' z, Pr{let u ← m}[u = z] * (trials z.2 : ℝ≥0∞) := by
  refine run_value_le hp.le law (fun v n => ENNReal.ofReal (((v : ℝ) / p - n) ^ 2))
    ENNReal.ofReal_ne_top (fun v n => ?_) oa s
  have q := sub_nonneg.mpr hp1
  rw [← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_mul q,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (div_nonneg q hp.le)]
  congr 1
  push_cast
  field_simp
  ring

end OracleComp.BernoulliMoment
