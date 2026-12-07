/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.ProgramLogic.Unary.HoareTriple
public import VCVio.OracleComp.SimSemantics.SimulateQ
public import VCVio.OracleComp.SimSemantics.StateT.Basic
public import VCVio.OracleComp.Coercions.SubSpec.Measure
public import ToMathlib.MeasureTheory.Measure.UniformTable

/-!
# Expectations under oracle simulation and lifting

This file proves that the expectation `OracleComp.ProgramLogic.wp` of a postcondition does not
change when a computation is run through a handler with `simulateQ`, or lifted to a larger oracle
specification with `liftComp`, provided that each query keeps its answer distribution. A proof
uses these rules to replace a simulated or lifted computation by the original one inside `wp`.

## Main statements

* `OracleComp.ProgramLogic.wp_simulateQ_eq`: if the handler `impl` answers each query `t` with
  the distribution of `query t`, then `wp (simulateQ impl oa) post = wp oa post`.
* `OracleComp.ProgramLogic.wp_simulateQ_run'_eq`: the same for a handler with state, from any
  initial state, after the final state is discarded.
* `OracleComp.ProgramLogic.wp_liftComp_of_evalDistEq`: lifting from `spec` to `superSpec` keeps
  `wp` when each lifted query has, in `superSpec`, the answer distribution it has in `spec`.
* `OracleComp.ProgramLogic.wp_liftComp`: lifting along a lawful inclusion `spec ˡ⊂ₒ superSpec`
  keeps `wp` when both specifications have uniform answer measures
  (`OracleSpec.UniformAnswerMeasure`).
-/

@[expose] public section

open ENNReal OracleSpec OracleComp MeasureTheory
open scoped OracleComp.Lower

open scoped OracleSpec.PrimitiveQuery

namespace OracleComp.ProgramLogic

variable {ι : Type*} {spec : OracleSpec ι}
variable {α : Type}

section answerMeasure

variable [OracleSpec.AnswerMeasure spec]

/-- If every oracle query in `impl` has the same evaluation distribution as the original query,
then `wp` of the simulated computation equals `wp` of the original. -/
@[game_rule] theorem wp_simulateQ_eq
    (impl : QueryImpl spec (OracleComp spec))
    (hImpl : ∀ (t : spec.Domain),
      impl t =ᵈ (liftM (OracleSpec.query t) : OracleComp spec (spec.Range t)))
    (oa : OracleComp spec α) (post : α → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (simulateQ impl oa) post epost = Std.WP.wp oa post epost := by
  cases epost
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t oa ih =>
    let : MeasurableSpace (spec.Range t) := ⊤
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, id_map,
      OracleQuery.input_query]
    rw [wp_bind, wp_bind]
    simp_rw [ih]
    exact wp_congr_evalDist (hImpl t).evalDist_eq _ Measurable.of_discrete

/-- Lifting a computation from `spec` to `superSpec` keeps `wp` when each lifted query has, in
`superSpec`, the answer distribution it has in `spec`. -/
theorem wp_liftComp_of_evalDistEq {ι' : Type*} {superSpec : OracleSpec ι'}
    [OracleSpec.AnswerMeasure superSpec]
    [h : spec ⊂ₒ superSpec]
    (hMeasure : ∀ t, (liftM (spec.query t) : OracleComp superSpec (spec.Range t)) =ᵈ
      (liftM (spec.query t) : OracleComp spec (spec.Range t)))
    (mx : OracleComp spec α) (post : α → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (liftComp mx superSpec) post epost = Std.WP.wp mx post epost := by
  cases epost
  induction mx using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t k ih =>
    let : MeasurableSpace (spec.Range t) := ⊤
    simp only [liftComp_bind, liftComp_query, OracleQuery.cont_query, id_map,
      OracleQuery.input_query, wp_bind]
    simp_rw [ih]
    rw [wp_eq_lintegral _ _ Measurable.of_discrete, (hMeasure t).evalDist_eq,
      ← wp_eq_lintegral _ _ Measurable.of_discrete]

end answerMeasure

/-- Lifting along a lawful inclusion `spec ˡ⊂ₒ superSpec` keeps `wp` when both specifications
have uniform answer measures. A lawful inclusion translates the answers of each query by a
bijection, which keeps the uniform distribution. -/
@[game_rule] theorem wp_liftComp [OracleSpec.UniformAnswerMeasure spec]
    {ι' : Type*} {superSpec : OracleSpec ι'}
    [OracleSpec.UniformAnswerMeasure superSpec] [spec ⊂ₒ superSpec] [spec ˡ⊂ₒ superSpec]
    (mx : OracleComp spec α) (post : α → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp (liftComp mx superSpec) post epost = Std.WP.wp mx post epost :=
  wp_liftComp_of_evalDistEq (fun t ↦ evalDistEq_liftM_query_uniform t) mx post epost

section answerMeasure

variable [OracleSpec.AnswerMeasure spec]

/-- If a handler with state `σ` answers each query, from every state, with the distribution of
the query itself, then running `oa` through it from the state `s` and discarding the final state
keeps `wp`. The state type needs no measurable-space instance. -/
@[game_rule] theorem wp_simulateQ_run'_eq {σ : Type}
    (impl : QueryImpl spec (StateT σ (OracleComp spec)))
    (hImpl : ∀ (t : spec.Domain) (s : σ),
      (impl t).run' s =ᵈ (liftM (OracleSpec.query t) : OracleComp spec (spec.Range t)))
    (oa : OracleComp spec α) (s : σ) (post : α → ℝ≥0∞) (epost : EStack⟨⟩) :
    Std.WP.wp ((simulateQ impl oa).run' s) post epost = Std.WP.wp oa post epost := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t k ih =>
    let : MeasurableSpace (spec.Range t) := ⊤
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, id_map,
      OracleQuery.input_query, StateT.run'_bind', wp_bind]
    simp_rw [ih]
    calc
      _ = Std.WP.wp ((impl t).run' s) (fun u ↦ Std.WP.wp (k u) post epost) epost := by
        simpa only [StateT.run'_eq, Function.comp_def] using
          (wp_map Prod.fst ((impl t).run s) (fun u ↦ Std.WP.wp (k u) post epost) epost).symm
      _ = _ := by
        rw [wp_eq_lintegral _ _ Measurable.of_discrete, (hImpl t s).evalDist_eq,
          ← wp_eq_lintegral _ _ Measurable.of_discrete]


end answerMeasure

end OracleComp.ProgramLogic
