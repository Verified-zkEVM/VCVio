/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.Interaction.UC.ComputationalIndist
public import VCVio.Interaction.UC.ProportionalScheduler

/-!
# Computational emulation as graded indistinguishability

The first two checks use the proportional scheduler modulo sampler equivalence, a concrete
open theory with plug factorization. PolyFun's generic `Indist.wire_compose` and
`Indist.par_compose` compose two emulation steps there through the closure instances of
`ObservedCompEmulates.indist`. They fail if an instance stops being found from plug factorization
alone. The third check uses `ProbComp`. A semantics that ignores the closed system relates any
two systems at grade `0`, through the eRHL triple of a program with itself. It fails if
`ObservedCompEmulates.ofOracleComp_iff_approxRelTriple` stops applying to the uniform-selection
oracle. The final check uses an environment that separates two deterministic Boolean
observations. Their least possible grade is one.
-/

public section

namespace VCVioTest.Interaction.UC.ComputationalIndist

open _root_.Interaction _root_.Interaction.Open _root_.Interaction.UC
open OracleComp.ProgramLogic.Relational
open scoped ENNReal

variable {Party : Type} (sem : Semantics (ProportionalScheduler.quotientTheory Party))

/-- Two emulation steps across a wiring add their grades. -/
example {Δ₁ Γ Δ₂ : PortBoundary} {ε₁ ε₂ : ℝ≥0∞}
    {W₁ W₁' : (ProportionalScheduler.quotientTheory Party).Obj (PortBoundary.tensor Δ₁ Γ)}
    {W₂ W₂' : (ProportionalScheduler.quotientTheory Party).Obj
      (PortBoundary.tensor (PortBoundary.swap Γ) Δ₂)}
    (h₁ : ObservedCompEmulates sem ε₁ W₁ W₁') (h₂ : ObservedCompEmulates sem ε₂ W₂ W₂') :
    ObservedCompEmulates sem (ε₁ + ε₂) ((ProportionalScheduler.quotientTheory Party).wire W₁ W₂)
      ((ProportionalScheduler.quotientTheory Party).wire W₁' W₂') :=
  (ObservedCompEmulates.indist_rel sem).1 <| Indist.wire_compose
    ((ObservedCompEmulates.indist_rel sem).2 h₁) ((ObservedCompEmulates.indist_rel sem).2 h₂)

/-- Two emulation steps side by side add their grades, and emulation is symmetric. -/
example {Δ₁ Δ₂ : PortBoundary} {ε₁ ε₂ : ℝ≥0∞}
    {W₁ W₁' : (ProportionalScheduler.quotientTheory Party).Obj Δ₁}
    {W₂ W₂' : (ProportionalScheduler.quotientTheory Party).Obj Δ₂}
    (h₁ : ObservedCompEmulates sem ε₁ W₁' W₁) (h₂ : ObservedCompEmulates sem ε₂ W₂ W₂') :
    ObservedCompEmulates sem (ε₁ + ε₂) ((ProportionalScheduler.quotientTheory Party).par W₁ W₂)
      ((ProportionalScheduler.quotientTheory Party).par W₁' W₂') :=
  (ObservedCompEmulates.indist_rel sem).1 <| Indist.par_compose
    ((ObservedCompEmulates.indist sem).symm ((ObservedCompEmulates.indist_rel sem).2 h₁))
    ((ObservedCompEmulates.indist_rel sem).2 h₂)

/-- A semantics that runs the same computation for every closed system relates any two systems at
grade `0`. -/
example {T : OpenTheory.{0}} {Δ : PortBoundary} (real ideal : T.Obj Δ) (oa : ProbComp Bool) :
    ObservedCompEmulates (Semantics.ofOracleComp (T := T) fun _ => oa) 0 real ideal :=
  (ObservedCompEmulates.ofOracleComp_iff_approxRelTriple _).2 fun _ =>
    approxRelTriple_eqRel_iff_statEDist_le.2 (MeasureTheory.Measure.statEDist_self _).le

/-- A single environment that produces different deterministic bits forces grade one. -/
example {T : OpenTheory.{0}} {Δ : PortBoundary} (real ideal : T.Obj Δ)
    (observe : T.Closed → Bool) (K : T.Plug Δ)
    (h : observe (T.close real K) ≠ observe (T.close ideal K)) (ε : ℝ≥0∞) :
    ObservedCompEmulates (Semantics.ofOracleComp (T := T)
      fun c => (pure (observe c) : ProbComp Bool)) ε real ideal ↔ 1 ≤ ε := by
  constructor
  · intro hem
    have hK := (ObservedCompEmulates.ofOracleComp_iff_approxRelTriple _).1 hem K
    simpa [ApproxRelTriple, eRelWP_pure, RelPost.indicator, EqRel, h, tsub_eq_zero_iff_le] using hK
  · exact fun hε _ => (Semantics.distAdvantage_le_one _ _ _).trans hε

end VCVioTest.Interaction.UC.ComputationalIndist
