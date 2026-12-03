/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A quadratic reserve for Bernoulli trials

This file proves the real-number identities behind a second-moment bound for Bernoulli trials. A
*trial* succeeds with probability `p`. Write `n` for the number of trials so far and `v` for the
number of successes among them. The *centered count* `v / p - n` changes on each trial by
`(1 - p) / p` on a success and by `-1` on a failure: an increment with mean `0` and variance
`(1 - p) / p`.

The *reserve* `α * n + β * (v / p - n) ^ 2` combines a linear term in the trial count with a
quadratic term in the centered count. One more trial raises its expected value by exactly
`α + β * ((1 - p) / p)`, whatever the counts so far (`OracleComp.BernoulliMoment.step`). The file
has no probability theory: the expectation over the outcome of one trial is written out as
`p * (value on success) + (1 - p) * (value on failure)`. `AdaptiveMoment.lean` turns the identity
into a statement about the expected reserve of a computation that counts trials and stops
adaptively (`OracleComp.BernoulliMoment.run_reserve`).

## Main definitions

* `OracleComp.BernoulliMoment.reserve p α β v n`: the reserve `α * n + β * (v / p - n) ^ 2`.

## Main statements

* `OracleComp.BernoulliMoment.step`: one more trial raises the expected reserve by
  `α + β * ((1 - p) / p)`.
* `OracleComp.BernoulliMoment.covers`: for suitable coefficients that depend on a cap `q ≥ n`,
  the reserve is at least `(v / p) * c + (1 - p) * (v / p) ^ 2` for every `c ≤ n`.
-/

public section

namespace OracleComp.BernoulliMoment

/-- The reserve `α * n + β * (v / p - n) ^ 2` after `n` trials with `v` successes and success
probability `p`: a linear term in the trial count plus a quadratic term in the centered count
`v / p - n`. -/
noncomputable def reserve (p α β v n : ℝ) : ℝ := α * n + β * (v / p - n) ^ 2

/-- For `p ≠ 0`, one more trial raises the expected reserve by `α + β * ((1 - p) / p)`, whatever
the counts so far. With probability `p` the trial succeeds and the counts become
`(v + 1, n + 1)`; with probability `1 - p` they become `(v, n + 1)`. -/
theorem step {p : ℝ} (hp : p ≠ 0) (α β v n : ℝ) :
    p * reserve p α β (v + 1) (n + 1) + (1 - p) * reserve p α β v (n + 1) =
      reserve p α β v n + (α + β * ((1 - p) / p)) := by
  unfold reserve
  field_simp
  ring

/-- The reserve is `0` at zero successes and zero trials. -/
@[simp] theorem initial (p α β : ℝ) : reserve p α β 0 0 = 0 := by
  simp [reserve]

/-- With `0 ≤ α`, `0 ≤ β` and `0 ≤ n`, the reserve is nonnegative. -/
theorem nonneg {p α β v n : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (hn : 0 ≤ n) :
    0 ≤ reserve p α β v n :=
  add_nonneg (mul_nonneg ha hn) (mul_nonneg hb (sq_nonneg _))

/-- Let `0 < p ≤ 1`, `0 ≤ v`, and `c ≤ n ≤ q` with `0 ≤ n`. Then the reserve with linear
coefficient `(2 - p + 3 * invScale / 2) * q` and quadratic coefficient `1 - p + 3 * scale / 2` is at
least `(v / p) * c + (1 - p) * (v / p) ^ 2`, where `v / p` is the success count divided by the
success probability. The nonnegative numbers `scale` and `invScale` are reciprocals; a larger
`scale` moves weight from the linear term to the quadratic term. -/
theorem covers {p v c n q scale invScale : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hv : 0 ≤ v) (hn : 0 ≤ n) (hc : c ≤ n) (hq : n ≤ q)
    (hs : 0 ≤ scale) (hi : 0 ≤ invScale) (recip : invScale * scale = 1) :
    (v / p) * c + (1 - p) * (v / p) ^ 2 ≤
      reserve p ((2 - p + 3 * invScale / 2) * q) (1 - p + 3 * scale / 2) v n := by
  let x := v / p
  let d := x - n
  have hx : 0 ≤ x := div_nonneg hv hp.le
  have d_id : x = n + d := by dsimp [d]; ring
  have young : 2 * n * d ≤ invScale * n ^ 2 + scale * d ^ 2 := by
    have pos := mul_nonneg hi (sq_nonneg (n - scale * d))
    nlinarith [show invScale * (n - scale * d) ^ 2 =
        invScale * n ^ 2 - 2 * n * d + scale * d ^ 2 by
      linear_combination (-2 * n * d + scale * d ^ 2) * recip]
  have cross : (3 - 2 * p) * (n * d) ≤ 3 / 2 * (invScale * n ^ 2 + scale * d ^ 2) := by
    rcases le_total 0 (n * d) with pos | neg
    · nlinarith [mul_nonneg hp.le pos]
    · have left := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 3 - 2 * p) neg
      have right := add_nonneg (mul_nonneg hi (sq_nonneg n)) (mul_nonneg hs (sq_nonneg d))
      linarith
  have coeff : 0 ≤ 2 - p + 3 * invScale / 2 := by linarith
  have budget := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq hn) coeff
  change x * c + (1 - p) * x ^ 2 ≤
    ((2 - p + 3 * invScale / 2) * q) * n + (1 - p + 3 * scale / 2) * d ^ 2
  calc
    _ ≤ x * n + (1 - p) * x ^ 2 := by gcongr
    _ = (2 - p) * n ^ 2 + (3 - 2 * p) * (n * d) + (1 - p) * d ^ 2 := by rw [d_id]; ring
    _ ≤ _ := by linarith

end OracleComp.BernoulliMoment
