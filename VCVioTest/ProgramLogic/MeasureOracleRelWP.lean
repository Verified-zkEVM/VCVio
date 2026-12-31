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

-- This fails if a module this file imports starts importing Mathlib's `PMF`. The `usesPMF` linter
-- sees uses of `PMF`, not imports (gotcha 10).
run_cmd do
  let env ← Lean.getEnv
  if env.contains `PMF then
    throwError "relational oracle algebra unexpectedly imports PMF"

namespace VCVioTest.ProgramLogic.MeasureOracleRelWP

-- On real-valued `ProbComp` outputs, `simp` decides the relational WP of two pures and closes the
-- diagonal coupling. This fails if `MAlgRelOrdered.relWP_pure`, `relWP_iff_couplingPost` or
-- `couplingPost_refl` loses `@[simp]`, or if the relational instance comes to need countable
-- outputs.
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

-- The only checks of the two bridges from the qualitative layer to the generic interface: the
-- qualitative client at countable oracle answers, and the real-valued equality coupling that
-- identifies every event probability.
open scoped OracleComp.Necessary OracleComp.Rel.Qualitative in
/-- Two unary support guarantees give a qualitative triple over countable oracle answers. -/
example {ι₁ ι₂ α β : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    [AnswerMeasure spec₁] [AnswerMeasure spec₂]
    [∀ t, Countable (spec₁.Range t)] [∀ t, Countable (spec₂.Range t)]
    (mx : OracleComp spec₁ α) (my : OracleComp spec₂ β) (P : α → Prop) (Q : β → Prop)
    (hx : Std.WP.wp mx P Lean.Order.bot) (hy : Std.WP.wp my Q Lean.Order.bot) :
    VCVio.ProgramLogic.RelTriple True mx my (fun a b ↦ P a ∧ Q b) Lean.Order.bot Lean.Order.bot :=
  (OracleComp.Rel.Qualitative.relTriple_iff_relTriple_basic mx my _).2 (relTriple_prod_of_wp hx hy)

/-- Equality couplings of real-valued computations identify every event probability. -/
example (mx my : ProbComp ℝ) (h : RelTriple mx my (EqRel ℝ)) (p : ℝ → Prop) :
    Pr{let x ← mx}[p x] = Pr{let y ← my}[p y] :=
  prEvent_eq_of_relTriple_eqRel h p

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

-- A weighted oracle whose reachable answer `true` has mass zero. Couplings ignore that answer,
-- pure-side anchoring gives it no weight, and the relational instance and its `simp` rules need no
-- uniform answers. This fails if a rule here reads supports instead of measures or comes to need
-- `UniformAnswerMeasure`.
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

/-- A pure side anchors the coupled expectation to the unary expectation and gives the reachable
answer `true`, which has mass zero, no weight: against `pure false` the coupled expectation is
`post false false`. This fails if anchoring reads the support or ignores the chosen
`AnswerMeasure`. -/
example (post : Bool → Bool → ENNReal) :
    eRelWP (pure false : OracleComp weightedSpec Bool)
        (weightedSpec.query 0 : OracleComp weightedSpec Bool) post = post false false := by
  simp only [eRelWP_pure_left, OracleComp.ProgramLogic.wp_liftM_query]
  simp [AnswerMeasure.toMeasure, PFunctor.AnswerMeasure.toMeasure]

example (a b : ℝ) (R : ℝ → ℝ → Prop) :
    MAlgRelOrdered.RelWP (pure a : OracleComp weightedSpec ℝ)
      (pure b : OracleComp weightedSpec ℝ) R ↔ R a b := by
  simp

end VCVioTest.ProgramLogic.MeasureOracleRelWP
