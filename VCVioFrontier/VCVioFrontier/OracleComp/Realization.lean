/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.Probabilistic.Sampling

public import PolyFunFrontier.PFunctor.Free.Realization
public import PolyFunFrontier.Realizability.Adequacy.Derivation
public import VCVioFrontier.OracleComp.Measure

/-!
# Uniform machines for handled oracle programs

`PFunctor.FreeM.MachineRealization`, defined in PolyFunFrontier's `PFunctor/Free/Realization.lean`,
implements one family of source programs closed by a probabilistic handler: one machine and
polynomial clock give the encoded output law on each input and bound the halting time on every
input word. `MachineRealization.output_measure` gives that law in VCVio's measure semantics.

A derivation of a polynomial run for a program over an oracle specification concludes that the
program, simulated by an implementation whose handler has the certificate, is strict PPT
(`IsPolyRealizableWithSilentOn.isPPTOn_simulateQ`).
-/

public section

namespace PFunctor.FreeM.MachineRealization

open MeasureTheory VCVioFrontier

variable {P : PFunctor} {α β : Type} {H : Handler _root_.ProbComp P}
  {input : α ↪ List Bool} {encoding : β ↪ List Bool} {program : α → P.FreeM β}

/-- The measured output agrees with VCVio's evaluation of the encoded, handled source.
The word space can carry any measurable structure. -/
theorem output_measure (M : MachineRealization H input encoding program) (a : α)
    (words : MeasurableSpace (List Bool)) :
    let _ := words
    (M.output a).toMeasure = 𝒟[encoding <$> (program a).liftM H] := by
  let _ := words
  dsimp only
  rw [output, M.encoded_law, evalDist_eq_toMeasure, Cslib.ProbComp.eval_map]

end PFunctor.FreeM.MachineRealization

/-! ## Derivations against an oracle implementation -/

namespace PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilentOn

open Cslib.Probability Turing.MultiTapeTM

/-- Let a program over an oracle specification have a polynomial run with silent calls on every
input, over the answers an implementation can give. Simulated by that implementation, it is strict
PPT once the implementation's handler (`QueryImpl.toHandler`) has the certificate at the boundary's
encodings. The certificate and the answers are stated at the handler, as the realizability rules
give them. -/
theorem isPPTOn_simulateQ {ι : Type} [DecidableEq ι] {spec : _root_.OracleSpec.{0, 0} ι}
    {α β : Type} {bd : Boundary StepClass.multiTapePolyTime spec.toPFunctor α β}
    (impl : QueryImpl spec _root_.ProbComp)
    (hhandler : IsPPTOn bd.pos bd.idx fun position =>
      (fun answer => (⟨position, answer⟩ : spec.toPFunctor.Idx)) <$> impl.toHandler position)
    {program : α → OracleComp spec β}
    (h : IsPolyRealizableWithSilentOn StepClass.multiTapePolyTime bd.withSilent
      (fun position answer => answer ∈ (Cslib.ProbComp.eval (impl.toHandler position)).support)
      Set.univ program) :
    IsPPTOn bd.input bd.out fun input => simulateQ impl (program input) := by
  refine (h.isPPTOn impl.toHandler hhandler).congr fun input => ?_
  rw [← simulateQ_ofHandler, QueryImpl.ofHandler_toHandler]

end PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilentOn
