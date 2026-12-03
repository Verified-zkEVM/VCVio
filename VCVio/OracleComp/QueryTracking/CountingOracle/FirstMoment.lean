/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import VCVio.OracleComp.QueryTracking.CountingOracle.Wald

/-!
# First moment of an adaptively stopped Bernoulli trial count

This file proves that the expected number of successes is `p` times the expected number of
trials, for trials counted by a handler `so` that satisfies
`OracleComp.BernoulliMoment.CountsTrials so n v p q` (defined in `AdaptiveMoment.lean`): every
query either leaves the trial count `n` and the success count `v` unchanged, or is one trial that
succeeds with probability `p` given the current state. The computation run with `so` may choose
its queries and decide when to stop based on earlier answers.

## Main statements

* `OracleComp.BernoulliMoment.expected_successes`: from zero counts, the expected final success
  count is `p` times the expected final trial count.
-/

public section

open OracleSpec OracleComp
open scoped ENNReal

namespace OracleComp.BernoulliMoment

variable {ι σ γ : Type} {spec : OracleSpec ι}

private noncomputable abbrev avg {α : Type} (m : ProbComp α) (f : α → ℝ≥0∞) :=
  ∑' z, Pr{let u ← m}[u = z] * f z

private theorem avg_scale {α : Type} (m : ProbComp α) (p : ℝ≥0∞) (f : α → ℝ≥0∞) :
    avg m (fun z => p * f z) = p * avg m f := by
  simp only [avg, ← ENNReal.tsum_mul_left, mul_left_comm]

/-- **First-moment identity.** Let `so` count trials with rate `p` (`CountsTrials so n v p q`),
and start from a state `s` with zero trials and zero successes. For every computation `body`,
the expected final success count of `(simulateQ so body).run s` is `p` times its expected final
trial count. The computation may make queries that are not trials and may decide adaptively when
to stop. -/
theorem expected_successes {so : QueryImpl spec (StateT σ ProbComp)} {n v : σ → Nat}
    {p : ℝ} {q : Nat} (law : CountsTrials so n v p q) (body : OracleComp spec γ)
    (s : σ) (trials : n s = 0) (successes : v s = 0) :
    let m := (simulateQ so body).run s
    (∑' z, Pr{let u ← m}[u = z] * (v z.2 : ℝ≥0∞)) =
      ENNReal.ofReal p * ∑' z, Pr{let u ← m}[u = z] * (n z.2 : ℝ≥0∞) := by
  intro m
  let weight := fun b : σ => ENNReal.ofReal p * n b
  let value := fun b : σ => (v b : ℝ≥0∞)
  have inv : so.PreservesInv (fun _ => True) := fun _ _ _ _ _ => trivial
  have upper := QueryImpl.run_compensated so _ inv value weight
    (fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _))
    (fun t b _ => (law.uncapped.mean_step_successes t b).le) body s trivial
  have lower := QueryImpl.run_compensated so _ inv weight value
    (fun _ _ => ENNReal.natCast_ne_top _)
    (fun t b _ => by simpa only [add_comm] using (law.uncapped.mean_step_successes t b).ge)
    body s trivial
  have eq : avg m (fun z => (v z.2 : ℝ≥0∞)) = avg m (fun z => ENNReal.ofReal p * n z.2) := by
    apply le_antisymm
    · simpa only [value, weight, trials, successes, Nat.cast_zero, mul_zero, add_zero, zero_add]
        using upper
    · simpa only [value, weight, trials, successes, Nat.cast_zero, mul_zero, add_zero, zero_add]
        using lower
  exact eq.trans (avg_scale m _ _)

end OracleComp.BernoulliMoment
