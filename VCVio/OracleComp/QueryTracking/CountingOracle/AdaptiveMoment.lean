/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import VCVio.OracleComp.QueryTracking.CountingOracle.BernoulliMoment
public import VCVio.OracleComp.EvalDist.Sum
public import VCVio.OracleComp.SimSemantics.StateT.PreservesInv
import VCVio.EvalDist.ProbabilityBounds

/-!
# Second moment of an adaptively stopped Bernoulli trial count

This file bounds the second moment of the number of successes in Bernoulli trials made by a
computation that decides adaptively which queries to make and when to stop. The trials are
counted by a stateful handler `so : QueryImpl spec (StateT σ ProbComp)` whose state carries a
trial count `trials s` and a success count `successes s`. The predicate
`OracleComp.BernoulliMoment.CountsTrials so trials successes p q` says that every query either
leaves both counts unchanged on every path, or is a *trial*: the trial count is below the cap `q`
and rises by one, and the success count rises by one with probability exactly `p` and otherwise
stays the same. Probabilities are those of the `ProbComp` run `(simulateQ so oa).run s`, and an
expectation is the sum `∑' z, Pr{let u ← (simulateQ so oa).run s}[u = z] * f z`.

The main result, `OracleComp.BernoulliMoment.run_reserve`, starts from zero counts and says that
the expected final reserve `α * n + β * (v / p - n) ^ 2` (`OracleComp.BernoulliMoment.reserve`)
equals `α + β * ((1 - p) / p)` times the expected final trial count, where `n` and `v` are the
final trial and success counts. With `α = 0` and `β = 1` it says
`E[(v / p - n) ^ 2] = ((1 - p) / p) * E[n]`.

## Main definitions

* `OracleComp.BernoulliMoment.CountsTrials so trials successes p q`: every query of `so` leaves
  the counts unchanged or is one trial with success probability `p`, below the cap `q`.
* `OracleComp.BernoulliMoment.price p α β`: `α + β * ((1 - p) / p)`, the expected increase of the
  reserve on one trial.
* `OracleComp.BernoulliMoment.balance p α β q v n`: the reserve plus `price p α β` times the
  number `q - n` of trials left.

## Main statements

* `OracleComp.BernoulliMoment.CountsTrials.trials_le`: a run whose trial count starts at most at
  the cap never ends above it.
* `OracleComp.BernoulliMoment.run_balance`: the expected final balance equals the initial
  balance.
* `OracleComp.BernoulliMoment.run_reserve`: from zero counts, the expected final reserve equals
  `price p α β` times the expected final trial count.
* `OracleComp.BernoulliMoment.tsum_prEvent_mul_eq_of_ite`: the expectation of a function with one
  value on an event and another off it.

## Implementation notes

The balance adds to the reserve a credit of `price p α β` for each trial left before the cap. A
trial raises the expected reserve by the price and uses one credit, which leaves the expected
balance unchanged (`OracleComp.BernoulliMoment.step_balance`), and a query that is not a trial
changes neither. The expected balance is therefore constant however the computation chooses its
queries and when it stops: the balance is a martingale and `run_balance` is optional stopping for
it.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace OracleComp.BernoulliMoment

/-- The price `α + β * ((1 - p) / p)`: the expected increase of the reserve
`OracleComp.BernoulliMoment.reserve p α β` on one trial (`OracleComp.BernoulliMoment.step`). -/
@[expose] noncomputable def price (p α β : ℝ) : ℝ := α + β * ((1 - p) / p)

/-- The balance `reserve p α β v n + price p α β * (q - n)` after `n` trials with `v` successes,
with a cap of `q` trials: the reserve plus a credit of `price p α β` for each trial left (`q - n`
is subtraction in `ℕ`). Its expected value stays constant during a run
(`OracleComp.BernoulliMoment.run_balance`). -/
@[expose] noncomputable def balance (p α β : ℝ) (q v n : ℕ) : ℝ :=
  reserve p α β v n + price p α β * (q - n : ℕ)

private theorem price_nonneg {p α β : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (ha : 0 ≤ α) (hb : 0 ≤ β) : 0 ≤ price p α β :=
  add_nonneg ha (mul_nonneg hb (div_nonneg (sub_nonneg.mpr hp1) hp.le))

private theorem balance_nonneg {p α β : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (q v n : ℕ) : 0 ≤ balance p α β q v n :=
  add_nonneg (nonneg ha hb n.cast_nonneg) (mul_nonneg (price_nonneg hp hp1 ha hb) (by positivity))

/-- For `0 < p ≤ 1`, `0 ≤ α`, `0 ≤ β` and `n < q`, one trial leaves the expected balance unchanged:
`p` times the balance after a success plus `1 - p` times the balance after a failure is the
balance before the trial. This holds for the last trial before the cap too. -/
theorem step_balance {p α β : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (ha : 0 ≤ α) (hb : 0 ≤ β)
    {q n : ℕ} (room : n < q) (v : ℕ) :
    ENNReal.ofReal p * ENNReal.ofReal (balance p α β q (v + 1) (n + 1)) +
      ENNReal.ofReal (1 - p) * ENNReal.ofReal (balance p α β q v (n + 1)) =
      ENNReal.ofReal (balance p α β q v n) := by
  rw [← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_mul (sub_nonneg.mpr hp1),
    ← ENNReal.ofReal_add (mul_nonneg hp.le (balance_nonneg hp hp1 ha hb _ _ _))
      (mul_nonneg (sub_nonneg.mpr hp1) (balance_nonneg hp hp1 ha hb _ _ _))]
  congr 1
  have left : ((q - n : ℕ) : ℝ) = ((q - (n + 1) : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show q - n = q - (n + 1) + 1 by omega)
  simp only [balance, price, Nat.cast_add, Nat.cast_one, left]
  linear_combination step hp.ne' α β v n

/-- If `f` equals `yes` on the outcomes of `m` that satisfy `hit` and `no` on its other outcomes,
then its expectation under `m` is `Pr[hit] * yes + Pr[¬ hit] * no`. -/
theorem tsum_prEvent_mul_eq_of_ite {γ : Type} (m : ProbComp γ) (f : γ → ℝ≥0∞) (hit : γ → Prop)
    [DecidablePred hit] (yes no : ℝ≥0∞)
    (two : ∀ z ∈ support m, f z = if hit z then yes else no) :
    (∑' z, Pr{let u ← m}[u = z] * f z) =
      Pr{let u ← m}[hit u] * yes + Pr{let u ← m}[¬hit u] * no := by
  rw [prEvent_eq_tsum_ite m hit, prEvent_eq_tsum_ite m (fun u => ¬hit u),
    ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right, ← tsum_add]
  refine tsum_congr fun z => ?_
  by_cases ok : z ∈ support m
  · rw [two z ok]
    by_cases h : hit z <;> simp [h]
  · rw [prEvent_eq_zero_of_not_mem_support m ok]
    simp

variable {ι σ γ : Type} {spec : OracleSpec ι}

/-- `CountsTrials so trials successes p q` says that each query `t` of `so`, from each state `s`,
does one of two things. Either every reachable result leaves `trials` and `successes` unchanged,
or the query is a trial: `trials s < q`, every reachable result has `trials` one higher and
`successes` one higher or unchanged, and `successes` rises with probability exactly `p`. -/
@[expose] def CountsTrials (so : QueryImpl spec (StateT σ ProbComp)) (trials successes : σ → ℕ)
    (p : ℝ) (q : ℕ) : Prop :=
  ∀ t s,
    (∀ z ∈ support ((so t).run s), trials z.2 = trials s ∧ successes z.2 = successes s) ∨
    (trials s < q ∧
      Pr{let z ← (so t).run s}[successes z.2 = successes s + 1] = ENNReal.ofReal p ∧
      ∀ z ∈ support ((so t).run s), trials z.2 = trials s + 1 ∧
        (successes z.2 = successes s + 1 ∨ successes z.2 = successes s))

/-- If the trial count starts at most at the cap `q`, every reachable final state of
`(simulateQ so oa).run s` has a trial count at most `q`, for every computation `oa`. -/
theorem CountsTrials.trials_le {so : QueryImpl spec (StateT σ ProbComp)} {trials successes : σ → ℕ}
    {p : ℝ} {q : ℕ} (h : CountsTrials so trials successes p q) (oa : OracleComp spec γ)
    (s : σ) (start : trials s ≤ q) :
    ∀ z ∈ support ((simulateQ so oa).run s), trials z.2 ≤ q := by
  apply simulateQ_run_preservesInv so (fun st => trials st ≤ q) _ oa s start
  intro t st le z hz
  rcases h t st with idle | ⟨room, _, active⟩
  · simpa only [(idle z hz).1] using le
  · rw [(active z hz).1]
    exact Nat.succ_le_of_lt room

/-- Let `so` count trials (`CountsTrials so trials successes p q`) with `0 < p ≤ 1`, `0 ≤ α` and
`0 ≤ β`. For every computation `oa` and initial state `s`, the expected balance at the end of
`(simulateQ so oa).run s` equals the balance at `s`. The computation may choose its queries and
when to stop based on earlier answers. -/
theorem run_balance (so : QueryImpl spec (StateT σ ProbComp)) (trials successes : σ → ℕ)
    (p α β : ℝ) (q : ℕ) (hp : 0 < p) (hp1 : p ≤ 1) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (localLaw : CountsTrials so trials successes p q)
    (oa : OracleComp spec γ) (s : σ) :
    (∑' z, Pr{let u ← (simulateQ so oa).run s}[u = z] *
      ENNReal.ofReal (balance p α β q (successes z.2) (trials z.2))) =
      ENNReal.ofReal (balance p α β q (successes s) (trials s)) := by
  classical
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, tsum_prEvent_bind_mul]
    simp_rw [ih]
    rcases localLaw t s with idle | ⟨room, rate, counts⟩
    · let b := ENNReal.ofReal (balance p α β q (successes s) (trials s))
      have h := tsum_prEvent_mul_eq_of_ite ((so t).run s)
          (fun z => ENNReal.ofReal (balance p α β q (successes z.2) (trials z.2)))
          (fun _ => True) b b (fun z hz => by
        simp only [ite_self, b, (idle z hz).1, (idle z hz).2])
      simpa using h
    · let hit (z : spec.Range t × σ) := successes z.2 = successes s + 1
      have miss : Pr{let z ← (so t).run s}[¬hit z] = ENNReal.ofReal (1 - p) := by
        rw [prEvent_not_eq_one_sub, show Pr{let z ← (so t).run s}[hit z] = _ from rate,
          ENNReal.ofReal_sub _ hp.le]
        simp
      rw [tsum_prEvent_mul_eq_of_ite ((so t).run s) _ hit
        (ENNReal.ofReal (balance p α β q (successes s + 1) (trials s + 1)))
        (ENNReal.ofReal (balance p α β q (successes s) (trials s + 1))) (fun z hz => by
        obtain ⟨n, cases⟩ := counts z hz
        by_cases h : hit z
        · simpa only [h, ite_true, n] using congrArg
            (fun v => ENNReal.ofReal (balance p α β q v (trials s + 1))) h
        · simp only [h, ite_false, n, cases.resolve_left h]),
        show Pr{let z ← (so t).run s}[hit z] = _ from rate, miss]
      exact step_balance hp hp1 ha hb room (successes s)

/-- **Second-moment identity.** Let `so` count trials (`CountsTrials so trials successes p q`) with
`0 < p ≤ 1`, `0 ≤ α` and `0 ≤ β`, and start from a state `s` with zero trials and zero successes.
For every computation `oa`, the expected final reserve `α * n + β * (v / p - n) ^ 2` of
`(simulateQ so oa).run s` equals `price p α β = α + β * ((1 - p) / p)` times the expected final
trial count `n`. The right side uses the expected number of trials actually made, not the cap
`q`. -/
theorem run_reserve (so : QueryImpl spec (StateT σ ProbComp)) (trials successes : σ → ℕ)
    (p α β : ℝ) (q : ℕ) (hp : 0 < p) (hp1 : p ≤ 1) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (localLaw : CountsTrials so trials successes p q) (oa : OracleComp spec γ) (s : σ)
    (hn : trials s = 0) (hv : successes s = 0) :
    (∑' z, Pr{let u ← (simulateQ so oa).run s}[u = z] *
      ENNReal.ofReal (reserve p α β (successes z.2) (trials z.2))) =
      ENNReal.ofReal (price p α β) * ∑' z, Pr{let u ← (simulateQ so oa).run s}[u = z] *
        (trials z.2 : ℝ≥0∞) := by
  let m := (simulateQ so oa).run s
  let k := ENNReal.ofReal (price p α β)
  have cap := localLaw.trials_le oa s (by simp [hn])
  have bank := run_balance so trials successes p α β q hp hp1 ha hb localLaw oa s
  change (∑' z, Pr{let u ← m}[u = z] * _) = _ at bank
  rw [hv, hn] at bank
  have start : ENNReal.ofReal (balance p α β q 0 0) = k * q := by
    simp [balance, k, ENNReal.ofReal_mul (price_nonneg hp hp1 ha hb)]
  rw [start] at bank
  have row (z : γ × σ) (hz : z ∈ support m) :
      ENNReal.ofReal (reserve p α β (successes z.2) (trials z.2)) + k * q =
        ENNReal.ofReal (balance p α β q (successes z.2) (trials z.2)) + k * trials z.2 := by
    rw [balance, ENNReal.ofReal_add (nonneg ha hb (trials z.2).cast_nonneg)
      (mul_nonneg (price_nonneg hp hp1 ha hb) (by positivity)),
      ENNReal.ofReal_mul (price_nonneg hp hp1 ha hb), ENNReal.ofReal_natCast]
    rw [add_assoc, ← mul_add, ← Nat.cast_add, Nat.sub_add_cancel (cap z hz)]
  have eqrow (z : γ × σ) :
      Pr{let u ← m}[u = z] * (ENNReal.ofReal (reserve p α β (successes z.2) (trials z.2)) + k * q) =
      Pr{let u ← m}[u = z] * (ENNReal.ofReal (balance p α β q (successes z.2) (trials z.2)) +
        k * trials z.2) := by
    by_cases hz : z ∈ support m
    · rw [row z hz]
    · rw [prEvent_eq_zero_of_not_mem_support m hz, zero_mul, zero_mul]
  have sum := tsum_congr (L := SummationFilter.unconditional _) eqrow
  simp_rw [mul_add] at sum
  rw [tsum_add, tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul] at sum
  change (∑' z, Pr{let u ← m}[u = z] * ENNReal.ofReal (balance p α β q _ _)) = k * q at bank
  rw [bank, add_comm (k * q)] at sum
  apply (ENNReal.add_left_inj (a := k * q) (by finiteness)).1
  convert sum using 2
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro z
  ring

end OracleComp.BernoulliMoment
