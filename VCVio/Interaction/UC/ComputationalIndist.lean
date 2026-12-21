/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Interaction.Open.Indist
public import VCVio.Interaction.UC.Computational
public import VCVio.ProgramLogic.Relational.Quantitative

/-!
# Computational emulation as graded indistinguishability

`ObservedCompEmulates sem ε real ideal` bounds the distinguishing advantage of every environment
by `ε`. At a fixed `ε` this relation is not transitive, but its bounds add along chains
(`ObservedCompEmulates.triangle`). PolyFun's `Interaction.Open.Indist` is a family of relations
indexed by such a grade, with grades adding along chains. `ObservedCompEmulates.indist sem` is
computational emulation as an `Indist` graded by `ℝ≥0∞`.

Its closure classes come from the composition lemmas of `ObservedCompEmulates`: boundary adaptation
under `OpenTheory.IsLawfulPlug`, and parallel composition and wiring under
`OpenTheory.HasPlugFactorization`. The generic theorems over an `Indist` with these classes then
apply, for example `Indist.par_compose`, `Indist.wire_compose` and PolyFun's converter emulation
over a graded indistinguishability. Some converter theorems also need `OpenTheory.IsTraced`.

`Semantics.ofOracleComp run` observes each closed system through an oracle computation `run`,
with the discrete measurable structure on results. For finite answer types, emulation under it
holds exactly when every environment gives an approximate relational triple for equality
(`ObservedCompEmulates.ofOracleComp_iff_approxRelTriple`). So per-environment eRHL bounds, which
compose through `bind` with their errors added (`approxRelTriple_bind`), become steps of graded
indistinguishability.
-/

public section

universe u

open ENNReal OracleSpec OracleComp OracleComp.ProgramLogic.Relational

namespace Interaction
namespace UC

open Interaction.Open

variable {T : OpenTheory.{u}}

namespace ObservedCompEmulates

/-- Computational emulation under `sem`, graded by its advantage bound. -/
noncomputable def indist (sem : Semantics T) : Indist T ℝ≥0∞ where
  Rel ε real ideal := ObservedCompEmulates sem ε real ideal
  refl W := refl sem W
  symm h K := (sem.distAdvantage_comm _ _).trans_le (h K)
  trans h₁ h₂ := triangle h₁ h₂
  mono hε h := mono hε h

@[simp]
theorem indist_rel (sem : Semantics T) {ε : ℝ≥0∞} {Δ : PortBoundary} {real ideal : T.Obj Δ} :
    (indist sem).Rel ε real ideal ↔ ObservedCompEmulates sem ε real ideal :=
  Iff.rfl

/-- Boundary adaptation keeps the advantage bound. -/
instance instIsMapClosedIndist [OpenTheory.IsLawfulPlug T] (sem : Semantics T) :
    (indist sem).IsMapClosed where
  map f _ _ _ h := map_invariance f h

/-- Replacing one component of a parallel composition keeps the advantage bound. -/
instance instIsParClosedIndist [OpenTheory.HasPlugFactorization T] (sem : Semantics T) :
    (indist sem).IsParClosed where
  par_left h W₂ := par_left h W₂
  par_right W₁ _ _ _ h := par_right W₁ h

/-- Replacing one factor of a wiring keeps the advantage bound. -/
instance instIsWireClosedIndist [OpenTheory.HasPlugFactorization T] (sem : Semantics T) :
    (indist sem).IsWireClosed where
  wire_left h W₂ := wire_left h W₂
  wire_right W₁ _ _ _ h := wire_right W₁ h

end ObservedCompEmulates

/-! ## Observation through oracle computations -/

/-- Observe each closed system through the oracle computation `run`, with the discrete
measurable structure on results and the measure semantics of `OracleComp spec`. -/
@[expose]
noncomputable def Semantics.ofOracleComp {ι : Type} {spec : OracleSpec.{0, 0} ι}
    [AnswerMeasure spec] {Result : Type} (run : T.Closed → OracleComp spec Result) :
    Semantics T where
  Result := Result
  instMeasurableSpace := ⊤
  m := OracleComp spec
  instMonad := inferInstance
  sem := SemanticsVia.ofEvalDistSemantics (OracleComp spec)
  run := run

/-- **Emulation from eRHL.** With finite answer types, `real` emulates `ideal` up to `ε` under
`Semantics.ofOracleComp run` exactly when, for every environment, the two closed runs satisfy the
approximate relational triple for equality with error `ε`. -/
theorem ObservedCompEmulates.ofOracleComp_iff_approxRelTriple {ι : Type}
    {spec : OracleSpec.{0, 0} ι} [AnswerMeasure spec] [∀ t, Finite (spec.Range t)]
    {Result : Type} (run : T.Closed → OracleComp spec Result) {ε : ℝ≥0∞} {Δ : PortBoundary}
    {real ideal : T.Obj Δ} :
    ObservedCompEmulates (Semantics.ofOracleComp run) ε real ideal ↔
      ∀ K : T.Plug Δ,
        ApproxRelTriple ε (run (T.close real K)) (run (T.close ideal K)) (EqRel Result) := by
  refine forall_congr' fun K => ?_
  rw [approxRelTriple_eqRel_iff_statEDist_le]
  exact Iff.rfl

end UC
end Interaction
