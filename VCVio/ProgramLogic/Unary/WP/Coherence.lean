/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.ProgramLogic.Unary.WP.Probabilistic
public import VCVio.ProgramLogic.Unary.WP.Necessary

/-!
# Coherence of the unary weakest-precondition readings

This file relates the `Prop`-valued necessary reading of `OracleComp spec`, in which `wp oa post`
says that `post` holds at every possible output of `oa`, to the expectation reading
`OracleComp.ProgramLogic.wp`. Under `[OracleSpec.UniformAnswerMeasure spec]`, `post` holds at
every possible output exactly when the expectation of its `0`/`1` indicator is `1`, that is, when
`post` holds with probability one. The equivalence uses the uniformity assumption: under other
answer measures an output can be possible and still have probability zero.

The statements name each reading explicitly: the necessary one as
`MonadAttach.toWPMonadDemonic` and the expectation as `OracleComp.ProgramLogic.wp`. They need no
reading scopes open at the same time. The values of a probability-bounded weakest precondition
are the expectations of the values of the postcondition (`OracleComp.Probabilistic.wp_val_eq_wp`).
`MAlgOrdered.wp_restrictIic_val` states this for any algebra restricted to an interval.

## Main statements

* `OracleComp.WP.Coherence.wp_qual_iff_wp_prob_indicator_eq_one`: under uniform answer measures,
  `post` holds at every possible output exactly when the expectation of its indicator is `1`.
* `OracleComp.WP.Coherence.wp_qual_iff_wp_prob_indicator_val_eq_one`: the same, with the
  indicator written as `Prob.indicator`.
-/

@[expose] public section

universe u

open ENNReal OracleComp.ProgramLogic OracleComp.ProgramLogic.PropLogic

namespace OracleComp.WP.Coherence

variable {ι : Type u} {spec : OracleSpec ι}
variable [OracleSpec.UniformAnswerMeasure spec]
variable {α : Type}

/-! ## Probability-bounded and expectation readings

On underlying values, the probability-bounded `Std.WP.wp` agrees with the expectation `wp`:
this is `OracleComp.Probabilistic.wp_val_eq_wp` in `VCVio.ProgramLogic.Unary.WP.Probabilistic`.
It is not restated here. Stating it needs `open OracleComp.Probabilistic` to bring
`OracleComp.Probabilistic.instWP_prob` into scope, and that would hide the `Prop`-valued reading
used below. -/

/-! ## Necessary and expectation readings

For an `OracleComp` with uniform answer measures, the `Prop`-valued `wp` given by the possible
outputs holds exactly when the expectation `wp` of the indicator postcondition equals `1`. -/

/-- Under uniform answer measures, `post` holds at every possible output of `oa` (the necessary
reading) exactly when the expectation of its indicator `fun a => if post a then 1 else 0` is `1`,
that is, when `post` holds with probability one.

The indicator needs `[DecidablePred post]`. For a predicate without a decidability instance,
supply `Classical.decPred post` at the call site, or use
`OracleComp.ProgramLogic.prEvent_eq_wp_indicator` directly. -/
theorem wp_qual_iff_wp_prob_indicator_eq_one
    (oa : OracleComp spec α) (post : α → Prop) [DecidablePred post] :
    (letI := MonadAttach.toWPMonadDemonic (m := OracleComp spec);
      Std.WP.wp oa post estack⟨⟩) ↔
      wp oa (fun a => if post a then 1 else 0) = 1 := by
  rw [wp_iff_forall_support, ← prEvent_eq_wp_indicator, OracleComp.prEvent_eq_one_iff]

/-- `OracleComp.WP.Coherence.wp_qual_iff_wp_prob_indicator_eq_one` with the indicator written
as the values of `Prob.indicator`, for a postcondition already turned into one with values in
`Prob`. -/
theorem wp_qual_iff_wp_prob_indicator_val_eq_one
    (oa : OracleComp spec α) (post : α → Prop) [DecidablePred post] :
    (letI := MonadAttach.toWPMonadDemonic (m := OracleComp spec);
      Std.WP.wp oa post estack⟨⟩) ↔
      wp oa (fun a => (Prob.indicator (post a)).val) = 1 :=
  wp_qual_iff_wp_prob_indicator_eq_one oa post

end OracleComp.WP.Coherence
