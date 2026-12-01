/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.Quantum.Comp.ContinuationBudget

/-!
# Continuation budgets in an adaptive program

A measured coin controls whether the rest of the program returns immediately or makes
both a free and a charged call. The bound uses an arbitrary input substate's actual trace.
-/

public section

namespace Quantum.ContinuationBudget.Tests

open scoped ENNReal
open MeasureTheory

private abbrev spec : QuantumOracleSpec where
  Port := Bool
  In _ := QReg.of Unit
  Out _ := QReg.of Unit
  Result _ := Unit

private noncomputable abbrev runtime : QuantumRuntime spec where
  D := QReg.of Unit
  init := SubState.basis ()
  step _ := SubInstrument.pure ()

private abbrev Outcome (_ : QReg) := Bool

/-- A local measurement chooses between stopping and making one free call and one charged call.
The input substate is arbitrary, including substates with trace below one. -/
private noncomputable def program :
    QuantumComp LocalSig.instruments spec Outcome (QReg.of Bool) :=
  .primBind ⟨Bool, fun _ => QReg.of Bool,
    DSubInstrument.classical (B := fun _ => Bool) id id⟩ fun b =>
    if b then
      .queryBind false (QReg.of Bool) (Equiv.punitProd Bool).symm fun _ =>
        .queryBind true (QReg.of Bool) (Equiv.refl _) fun _ => .pure true
    else .pure false

private noncomputable def test (p : Σ A, Outcome A) :
    SubInstrument (p.1 × runtime.D) (QReg.of Unit) Bool :=
  DSubInstrument.classical (B := fun _ => Unit) (fun _ => p.2) (fun _ => ())

private noncomputable def traceBudget {A : Type} [Fintype A]
    (ρ : SubState A) : ContinuationBudget :=
  ⟨ENNReal.ofReal ρ.matrix.trace.re, 0⟩

private theorem traceBudget_step {A β : Type} [Fintype A] {B : β → Type}
    [∀ b, Fintype (B b)] (K : DSubInstrument A β B) (ρ : SubState A)
    (rate : ℝ≥0∞) (spent : ℕ) :
    (traceBudget ρ).Step (fun b => traceBudget (K.post ρ b)) rate spent := by
  refine ⟨by simp [traceBudget], ?_⟩
  have h := ENNReal.rpow_le_rpow (K.isCPTNIFamily.tsum_ofReal_trace_re_le ρ.posSemidef)
    (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  simpa only [traceBudget, DSubInstrument.matrix_post, ENNReal.zero_rpow_of_pos (by norm_num :
    (0 : ℝ) < 2⁻¹), mul_zero, add_zero] using h

local instance : MeasurableSpace Bool := ⊤

example (ρ : SubState (QReg.of Bool × runtime.D)) :
    (runtime.terminalMeasure .instruments program test ρ {true}) ^ (2⁻¹ : ℝ) ≤
      (ENNReal.ofReal ρ.matrix.trace.re) ^ (2⁻¹ : ℝ) := by
  have hterminal {A : QReg} (a : Outcome A) (σ : SubState (A × runtime.D)) :
      ((test ⟨A, a⟩).outcomeMeasure σ {true}) ^ (2⁻¹ : ℝ) ≤
        (traceBudget σ).bound 1 0 := by
    suffices (test ⟨A, a⟩).outcomeMeasure σ {true} ≤ ENNReal.ofReal σ.matrix.trace.re by
      simpa only [traceBudget, bound, ENNReal.zero_rpow_of_pos (by norm_num :
        (0 : ℝ) < 2⁻¹), mul_zero, add_zero] using ENNReal.rpow_le_rpow this (by norm_num)
    refine (measure_mono (Set.subset_univ _)).trans ?_
    rw [DSubInstrument.outcomeMeasure_apply _ _ MeasurableSet.univ]
    simpa only [Set.indicator_univ, Pi.one_apply, mul_one] using
      (test ⟨A, a⟩).isCPTNIFamily.tsum_ofReal_trace_re_le σ.posSemidef
  have h := runtime.rpow_terminalMeasure_le_of_continuationBudget .instruments program test
    (MeasurableSet.of_discrete (s := {true})) (fun b => if b then 1 else 0) 1
    (fun _ (_ : Unit) _ σ => traceBudget σ)
    (fun _ _ {_} _ _ => True) (fun _ _ _ => ()) (fun _ _ _ => ())
    (fun o _ _ _ σ _ => ⟨fun _ => trivial,
      traceBudget_step ((LocalSig.Interp.instruments o).frame _) σ 1 0⟩)
    (fun i E ℓ _ _ _ σ _ _ => ⟨fun _ => trivial,
      traceBudget_step (runtime.queryStep i E ℓ) σ 1 _⟩)
    (fun a _ _ σ _ => hterminal a σ) 1 () ρ trivial
    (by
      rw [program, QuantumComp.isQueryChargeBound_primBind_iff]
      intro b
      cases b <;> simp [QuantumComp.isQueryChargeBound_queryBind_iff])
  simpa only [traceBudget, bound, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
    mul_zero, add_zero] using h

end Quantum.ContinuationBudget.Tests
