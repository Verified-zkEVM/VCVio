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
  simpa only [trials, successes, Nat.cast_zero, mul_zero, add_zero, zero_add] using
    law.uncapped.run_successes_eq body s

end OracleComp.BernoulliMoment
