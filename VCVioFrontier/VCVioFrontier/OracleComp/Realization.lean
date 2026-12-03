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

A machine realization implements one family of source programs closed by a probabilistic
handler. The same machine and polynomial clock give the encoded output law on each input and
bound the halting time on every input word. The law also holds in VCVio's measure semantics.

A derivation of a polynomial run for a program over an oracle specification concludes that the
program, simulated by an implementation with the handler certificate, is strict PPT
(`IsPolyRealizableWithSilent.isPPTOn_simulateQ`). An implementation in `Id` answers in any monad
through `QueryImpl.pureHandler`, and simulating with it returns the deterministic run
(`simulateQ_pureHandler`).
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

namespace QueryImpl

universe u v w

variable {ι : Type w} {spec : OracleSpec.{w, u} ι}

-- Generic: belongs in VCVio's `OracleComp/SimSemantics/QueryImpl/Basic.lean`, beside
-- `QueryImpl.ofFn`, with `simulateQ_pureHandler` beside `simulateQ_pure_eq_evalWithAnswerFn`.
/-- The implementation in a monad `m` that answers each query with `pure` of the answer of an
implementation in `Id`. -/
@[expose] def pureHandler {m : Type u → Type v} [Pure m] (impl : QueryImpl spec Id) :
    QueryImpl spec m :=
  ⟨fun t => pure (impl t)⟩

/-- Simulating with the pure answers of an implementation in `Id` returns the run with those
answers. -/
theorem simulateQ_pureHandler {m : Type u → Type v} [Monad m] [LawfulMonad m]
    (impl : QueryImpl spec Id) {α : Type u} (mx : OracleComp spec α) :
    simulateQ (impl.pureHandler (m := m)) mx = pure (evalWithAnswerFn impl mx) :=
  simulateQ_pure_eq_evalWithAnswerFn impl mx

end QueryImpl

namespace PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilent

open Cslib.Probability Turing.MultiTapeTM

/-- Let a program over an oracle specification have a polynomial run with silent calls, over the
answers an implementation can give. Simulated by that implementation, it is strict PPT once the
implementation has the handler certificate at the boundary's encodings. -/
theorem isPPTOn_simulateQ {ι : Type} [DecidableEq ι] {spec : _root_.OracleSpec.{0, 0} ι}
    {α β : Type} {bd : Boundary StepClass.multiTapePolyTime spec.toPFunctor α β}
    (impl : QueryImpl spec _root_.ProbComp)
    (hhandler : IsPPTOn bd.pos bd.idx fun position =>
      (fun answer => (⟨position, answer⟩ : spec.toPFunctor.Idx)) <$> impl position)
    {program : α → OracleComp spec β}
    (h : IsPolyRealizableWithSilent StepClass.multiTapePolyTime bd.withSilent
      (fun position answer => answer ∈ (Cslib.ProbComp.eval (impl position)).support) program) :
    IsPPTOn bd.input bd.out fun input => simulateQ impl (program input) :=
  h.isPPTOn impl.toHandler hhandler

end PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilent
