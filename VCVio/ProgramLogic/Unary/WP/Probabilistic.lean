/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Control.Monad.Algebra.WP
public import PolyFun.Control.Monad.Algebra.Restrict
public import VCVio.ProgramLogic.Unary.HoareTriple
public import VCVio.ProgramLogic.Prob
public import VCVio.ProgramLogic.Unary.WP.Probabilistic.Measure

/-!
# Probability-bounded weakest preconditions for oracle computations

This file defines the probability-bounded reading of `OracleComp spec`. A postcondition takes
values in `Prob`, the interval `[0, 1]` of `ℝ≥0∞` (Mathlib's `Set.Iic (1 : ℝ≥0∞)`), and
`wp oa post` is the expected value of `post` over the outputs of `oa`, with each query answered
according to its answer measure. The expected value of a postcondition with values in `[0, 1]` is
again in `[0, 1]`: a weakest precondition in this reading is a probability. Enable the reading
with `open scoped OracleComp.Probabilistic`.

The reading restricts to `Prob` the expectation algebra on which the lower reading
`OracleComp.Lower.instWP` is built (`ExpectationWP.Probabilistic.algebra`). Its values in `ℝ≥0∞`
are the expectations of the lower reading (`OracleComp.Probabilistic.wp_val_eq_wp`).

## Main definitions

* `OracleComp.Probabilistic.instMAlgOrdered`: the expectation algebra restricted to `Prob`, as a
  scoped instance.
* `OracleComp.Probabilistic.instWP_prob`: the probability-bounded reading, as a scoped
  `Std.WP.WPMonad` instance.

## Main statements

* `OracleComp.Probabilistic.wp_val_eq_wp`: the value in `ℝ≥0∞` of `wp oa post` is the expectation
  `OracleComp.ProgramLogic.wp oa (fun a => (post a).val)`.
-/

@[expose] public section

universe u

open ENNReal Std.WP

/-! ## Restricted expectation algebra -/

namespace OracleComp.Probabilistic

variable {ι : Type u} {spec : OracleSpec ι} {α : Type}
  [OracleSpec.AnswerMeasure spec]

/-- Oracle expectation preserves the probability bound. -/
theorem wp_one_le (oa : OracleComp spec α) :
    MAlgOrdered.μ (oa >>= fun _ => pure (1 : ℝ≥0∞)) ≤ 1 :=
  ExpectationWP.Probabilistic.μ_one_le (OracleComp spec) oa

/-- The expectation algebra restricted to probability-valued assertions. -/
noncomputable scoped instance instMAlgOrdered : MAlgOrdered (OracleComp spec) Prob :=
  ExpectationWP.Probabilistic.algebra (OracleComp spec)

/-- The probability-bounded reading of `OracleComp spec`: `wp oa post` is the expected value of
`post : α → Prob` over the outputs of `oa`, a value in `[0, 1]`. There is no exception
postcondition (`EStack⟨⟩`). -/
noncomputable scoped instance (priority := 1100) instWP_prob :
    Std.WP.WPMonad (OracleComp spec) Prob EStack⟨⟩ :=
  MAlgOrdered.toWPMonad

/-- The value in `ℝ≥0∞` of the probability-bounded weakest precondition is the expectation of the
values of `post` in the lower reading. -/
theorem wp_val_eq_wp (oa : OracleComp spec α) (post : α → Prob) (epost : EStack⟨⟩) :
    (Std.WP.wp oa post epost).val =
      (OracleComp.ProgramLogic.wp (oa)) (fun a => (post a).val) :=
  (ExpectationWP.Probabilistic.wp_val oa post epost).trans
    (MAlgOrdered.toWPMonad_wp oa _ _).symm

end OracleComp.Probabilistic
