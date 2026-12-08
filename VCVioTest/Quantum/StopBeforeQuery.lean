/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.Quantum.Comp.StopBeforeQuery

/-!
# Stopping retains mass before a trace-losing continuation
-/

public section

open Quantum Matrix
open scoped ComplexOrder

namespace Quantum.StopBeforeQuery.Tests

local notation "W" => QReg.of (Unit × Unit)
private abbrev D : QReg := QReg.of Unit

/-- A unit query port for the stopping regression. -/
abbrev spec : QuantumOracleSpec where
  Port := Unit
  In _ := QReg.of Unit
  Out _ := QReg.of Unit
  Result _ := Unit

private noncomputable def cont :
    QuantumComp LocalSig.instruments.{0} spec (fun _ => Unit) W :=
  .primBind ⟨Unit, fun _ => W, DSubInstrument.fail⟩ fun _ => .pure ()

private noncomputable def program :
    QuantumComp LocalSig.instruments.{0} spec (fun _ => Unit) W :=
  .queryBind () (QReg.of Unit) (Equiv.refl _) fun _ => cont

private noncomputable def localStep {A : QReg} (o : (LocalSig.instruments.{0}).Op A)
    (_ : Unit) :
    DSubInstrument (A × D) (LocalSig.instruments.Outcome o)
      (fun b => LocalSig.instruments.next o b × D) :=
  (LocalSig.Interp.instruments o).frame D

private noncomputable def queryStep {A : QReg} (i : spec.Port) (E : QReg)
    (e : A ≃ spec.In i × E) (_ : Unit) :
    SubInstrument (A × D) ((spec.Out i × E) × D) Unit :=
  SubInstrument.relabel (e.prodCongr (Equiv.refl Unit))

/-- The stopped leaf is exactly the incoming state, although the original run has no
terminal branch with positive trace. This holds for any incoming matrix.

The example fails if `stopBeforeQuery` runs the triggering query and its continuation before
returning the stop leaf, since the continuation loses all trace and the stopped branch is then
zero. -/
example (ρ : Matrix (W × D) (W × D) ℂ) :
    let original := QuantumComp.runWithHistory D (fun _ _ _ => ()) (fun _ _ _ => ())
      localStep queryStep program ()
    let stopped := (QuantumComp.stopBeforeQuery (fun _ _ _ => ()) (fun _ _ _ => ())
      (fun _ _ => true) program ()).runWithHistory D (fun _ _ _ => ()) (fun _ _ _ => ())
        localStep queryStep ()
    original = DSubInstrument.fail ∧
      stopped.branch ((), ⟨W, Sum.inr ()⟩) ρ = ρ := by
  dsimp only
  unfold program
  constructor
  · rw [QuantumComp.runWithHistory_queryBind]
    simp only [cont, QuantumComp.runWithHistory_primBind, localStep,
      LocalSig.Interp.instruments_apply, DSubInstrument.frame_fail, DSubInstrument.fail_bind,
      DSubInstrument.bind_fail]
  · rw [QuantumComp.runWithHistory_stopBeforeQuery_queryBind]
    rw [ite_eq_left rfl, DSubInstrument.branch_ret_self, LinearMap.id_apply]

end Quantum.StopBeforeQuery.Tests
