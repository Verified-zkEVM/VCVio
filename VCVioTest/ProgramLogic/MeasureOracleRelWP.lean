/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Relational.FromUnary
public import VCVio.ProgramLogic.Relational.Quantitative
public import VCVio.ProgramLogic.Relational.WP.Qualitative
public import VCVio.OracleComp.ProbComp.Basic

/-!
# Relational oracle algebra canaries

The qualitative measure coupling algebra supports the generic relational interface, including
uncountable output types and weighted zero-mass branches.
-/

public section

open OracleSpec OracleComp
open OracleComp.ProgramLogic.Relational

run_cmd do
  let env ← Lean.getEnv
  if env.contains `PMF then
    throwError "relational oracle algebra unexpectedly imports PMF"

namespace VCVioTest.ProgramLogic.MeasureOracleRelWP

example (a b : ℝ) (R : ℝ → ℝ → Prop) :
    MAlgRelOrdered.RelWP (pure a : ProbComp ℝ) (pure b : ProbComp ℝ) R ↔ R a b := by
  simp

example (mx : ProbComp ℝ) : MAlgRelOrdered.RelWP mx mx (· = ·) := by simp

/-- Sequential coupling works for countable answer spaces and arbitrary real-valued outputs. -/
example {ι : Type} {spec : OracleSpec ι} [AnswerMeasure spec] [∀ t, Countable (spec.Range t)]
    (mx my : OracleComp spec ℝ) (f g : ℝ → OracleComp spec ℝ) (R : ℝ → ℝ → Prop)
    (h : CouplingPost mx my fun a b ↦ CouplingPost (f a) (g b) R) :
    CouplingPost (mx >>= f) (my >>= g) R :=
  h.bind

/-- Pure real-valued computations have their post-expectation as coupled expectation. -/
example (a b : ℝ) (g : ℝ → ℝ → ENNReal) :
    eRelWP (pure a : ProbComp ℝ) (pure b : ProbComp ℝ) g = g a b :=
  eRelWP_pure a b g

/-- Total variation between real-valued output measures is the complement of the best coupled
probability of equal outputs. -/
example (mx my : ProbComp ℝ) :
    (letI : MeasurableSpace ℝ := ⊤; 𝒟[mx].statEDist 𝒟[my]) =
      1 - eRelWP mx my (RelPost.indicator (EqRel ℝ)) :=
  statEDist_eq_one_sub_eRelWP_eqRel mx my

/-- A finite oracle whose true branch is operationally possible but has zero mass. -/
abbrev weightedSpec : OracleSpec (Fin 1) := Fin 1 →ₒ Bool

noncomputable local instance : AnswerMeasure weightedSpec where
  toMeasure _ := MeasureTheory.Measure.dirac false
  isProbabilityMeasure _ := inferInstance

/-- The zero-mass reachable answer `true` does not obstruct the coupling, so the anchoring rules
relating couplings to possible outputs need uniform response measures. -/
example : RelTriple (pure false : OracleComp weightedSpec Bool)
      (weightedSpec.query 0 : OracleComp weightedSpec Bool) (· = ·) ∧
    true ∈ support (weightedSpec.query 0 : OracleComp weightedSpec Bool) := by
  refine ⟨fun _ ↦ ?_, by simp⟩
  have h : MAlgRelOrdered.RelWP (weightedSpec.query 0 : OracleComp weightedSpec Bool)
      (pure false : OracleComp weightedSpec Bool) (· = ·) := by
    simp only [relWP_iff_couplingPost, CouplingPost, ExpectationWP.RelWP,
      OracleComp.evalDist_liftM_query, MeasureTheory.trim_eq_self, evalDist_pure,
      AnswerMeasure.toMeasure, PFunctor.AnswerMeasure.toMeasure]
    exact ExpectationWP.couplingPost_refl (MeasureTheory.Measure.dirac false)
  exact relTriple_iff_relWP.1 (relTriple_post_mono (relTriple_symm (relTriple_iff_relWP.2 h))
    fun _ _ h ↦ h.symm)

example (a b : ℝ) (R : ℝ → ℝ → Prop) :
    MAlgRelOrdered.RelWP (pure a : OracleComp weightedSpec ℝ)
      (pure b : OracleComp weightedSpec ℝ) R ↔ R a b := by
  simp

end VCVioTest.ProgramLogic.MeasureOracleRelWP
