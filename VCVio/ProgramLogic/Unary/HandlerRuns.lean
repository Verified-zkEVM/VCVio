/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Unary.HoareTriple
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.RandomOracle.EagerTable

/-!
# Expectations of whole handler runs

A paper states some facts about a stateful oracle for every program at once: logging the queries
leaves the output unchanged, and a lazily sampled random oracle gives the output the distribution
it has under a table sampled up front. The library states them as equations between programs or
output distributions (`loggingOracle.fst_map_run_simulateQ`,
`OracleComp.evalDist_simulateQ_randomOracle_run'_eq_tableExtending`). This file restates them as
equations between expectations, for every postcondition and every exception postcondition, so
that `pvcgen` evaluates a run of either handler by rewriting it into the program it runs.

## Main statements

* `OracleComp.ProgramLogic.wp_run_simulateQ_loggingOracle`: an expectation of the output of a
  logged run is the expectation of the output of the program.
* `OracleComp.ProgramLogic.wp_simulateQ_randomOracle_run'_eq_tableExtending`: an expectation of
  the output of a lazy random-oracle run from the cache `c` is the average, over a uniform table
  `g`, of the expectation of the program answered by `c` where `c` has an answer and by `g`
  elsewhere.
-/

public section

open ENNReal OracleSpec OracleComp Std.WP
open scoped OracleComp.Lower

namespace OracleComp.ProgramLogic

/-- Logging the queries leaves every expectation of the output unchanged: the output part of a run
under `loggingOracle` is the program itself (`loggingOracle.fst_map_run_simulateQ`). -/
theorem wp_run_simulateQ_loggingOracle {ι : Type} {spec : OracleSpec ι} [spec.AnswerMeasure]
    {α : Type} (oa : OracleComp spec α) (post : α → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (simulateQ spec.loggingOracle oa).run (fun z => post z.1) epost =
      Std.WP.wp oa post epost := by
  cases epost
  have h := ExactWPMonad.wp_map Prod.fst (simulateQ spec.loggingOracle oa).run post
    (Lean.Order.bot : EStack⟨⟩)
  rw [loggingOracle.fst_map_run_simulateQ] at h
  exact h.symm

/-- A lazily sampled random oracle has the expectations of a table sampled up front: running `oa`
under `randomOracle` from the cache `c` and discarding the final cache gives every postcondition
the average, over a uniform table `g : D → R`, of its value on `oa` answered by
`tableExtending c g`. This is `evalDist_simulateQ_randomOracle_run'_eq_tableExtending` for
expectations. -/
theorem wp_simulateQ_randomOracle_run'_eq_tableExtending {D R : Type} [DecidableEq D] [Finite D]
    [SampleableType R] [SampleableType (D → R)] {α : Type} (oa : OracleComp (D →ₒ R) α)
    (c : (D →ₒ R).QueryCache) (post : α → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp ((simulateQ (D →ₒ R).randomOracle oa).run' c) post epost =
      Std.WP.wp ($ᵗ (D → R))
        (fun g => post (evalWithAnswerFn (QueryImpl.ofFn (tableExtending c g)) oa)) epost := by
  cases epost
  let _ : MeasurableSpace α := ⊤
  have h := evalDistEq_iff_forall_wp_eq.mp
    (EvalDistEq.of_evalDist_eq (evalDist_simulateQ_randomOracle_run'_eq_tableExtending oa c)) post
  simpa only [wp_bind, wp_pure] using h

end OracleComp.ProgramLogic
