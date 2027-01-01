/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Unary.SimulateQ

/-!
# Quantitative oracle semantics

A deliberately nonuniform oracle checks that quantitative WP uses the configured measure.
Its real-valued observations use the usual real measurable space, and a stateful interpreter
preserves expectations without assigning a measurable space to its hidden function state.
-/

public section

open MeasureTheory OracleComp OracleSpec
open OracleComp.ProgramLogic
open scoped ENNReal OracleComp.Lower

run_cmd do
  let env ← Lean.getEnv
  if env.contains `PMF then
    throwError "oracle WP unexpectedly imports PMF"

namespace VCVioTest.OracleWP

/-- An oracle whose answer is always true. -/
abbrev fixedSpec : OracleSpec Unit := fun _ ↦ Bool

noncomputable instance : OracleSpec.AnswerMeasure fixedSpec where
  toMeasure _ := Measure.dirac true
  isProbabilityMeasure _ := inferInstance

@[simp]
theorem fixed_toMeasure (t : Unit) : OracleSpec.AnswerMeasure.toMeasure (spec := fixedSpec) t =
    Measure.dirac true := rfl

example (post : Bool → ENNReal) :
    wp (fixedSpec.query () : OracleComp fixedSpec Bool) post = post true := by
  simp only [wp_query]
  simp

example (post : ℝ → ENNReal) :
    wp ((fun b ↦ if b then (-3 : ℝ) else 1) <$>
      (fixedSpec.query () : OracleComp fixedSpec Bool)) post =
      post (-3) := by
  simp only [wp_map, wp_query]
  simp

example (mx : OracleComp fixedSpec ℝ) (post : ℝ → ENNReal) (hpost : Measurable post) :
    wp mx post = ∫⁻ x, post x ∂𝒟[mx] := wp_eq_lintegral mx post hpost _

/-- Finite answer partitions leave arbitrary hidden output types unmeasured. -/
example (mx : OracleComp fixedSpec (ℕ → ℕ)) (post : (ℕ → ℕ) → ENNReal) :
    wp mx post = ∑' x, Pr{let y ← mx}[y = x] * post x :=
  wp_eq_tsum mx post _

/-- A handler that increments an unobserved function state at each query. -/
@[expose]
def countingImpl : QueryImpl fixedSpec (StateT (ℕ → ℕ) (OracleComp fixedSpec)) where
  toFun t := do
    modify (fun counts n ↦ counts n + 1)
    query t

/-- The payoff sees the incremented state even when the answer is ignored. -/
example (counts : ℕ → ℕ) (i : ℕ) (epost : EStack⟨⟩) :
    Std.WP.wp ((simulateQ countingImpl (fixedSpec.query () : OracleComp fixedSpec Bool)).run counts)
      (fun z ↦ z.2 i) epost = ↑(counts i + 1) := by
  simp only [wp_simulateQ_run]
  change Std.WP.wp ((countingImpl ()).run counts) (fun z ↦ z.2 i) epost = _
  simp only [countingImpl, StateT.run_bind, StateT.run_modify, pure_bind,
    HasQuery.instOfMonadLift_query, StateT.run_monadLift, wp_bind, wp_pure, wp_const]

example {α : Type} (mx : OracleComp fixedSpec α) (counts : ℕ → ℕ) (post : α → ENNReal) :
    wp ((simulateQ countingImpl mx).run' counts) post = wp mx post := by
  apply wp_simulateQ_run'_eq
  intro t s
  simp only [countingImpl, StateT.run'_eq, StateT.run_bind, StateT.run_modify,
    HasQuery.instOfMonadLift_query, StateT.run_monadLift, bind_pure_comp, pure_bind,
    Functor.map_map, id_map']
  exact .rfl

end VCVioTest.OracleWP
