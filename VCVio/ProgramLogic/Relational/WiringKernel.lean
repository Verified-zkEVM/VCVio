/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import PolyFun.PFunctor.Wiring.Measure
public import VCVio.ProgramLogic.Relational.KernelHandler

/-!
# Coupling contracts through a wiring

A `PFunctor.Wiring` builds a handler from boxes: each box implements its interface by a program
over the interfaces of its ports, and the ports are wired to other boxes or to external
interfaces. The external interfaces are answered by one kernel handler on states `S`, the
external services. This file runs the same wiring with two kernel handlers `left` and `right` for
the external services and shows that a coupling contract for the services gives a coupling
contract for the whole wired handler. The wired handlers then have coupled runs from any coupled
starting laws. The services keep one state, shared by every port that reaches them, across the
whole evaluation.

## Main definitions

* `PFunctor.Wiring.couplingContract`: the coupling contract for the wired handlers, built from a
  contract for the external services.

## Main statements

* `PFunctor.Wiring.bind_state_laws`: if the starting laws `μ` and `ν` are coupled on `R`, one
  call of the wired handler from `μ` and from `ν` gives runs coupled on every measurable
  postcondition that holds for equal results and `R`-related final states.
-/

public section

open MeasureTheory ProbabilityTheory

universe uB uS uT

namespace PFunctor.Wiring

variable {Boxes Inputs : Type} {Arity : Boxes → Type}
  {Dom : (b : Boxes) → Arity b → PFunctor.{uB, uB}}
  {Cod : Boxes → PFunctor.{uB, uB}} {inputInterface : Inputs → PFunctor.{uB, uB}}
  {S : Type uS} {T : Type uT} [MeasurableSpace S] [MeasurableSpace T]
  [∀ a, MeasurableSpace ((PFunctor.sigma inputInterface).B a)]
  [∀ a, Countable ((PFunctor.sigma inputInterface).B a)]
  [∀ a, MeasurableSingletonClass ((PFunctor.sigma inputInterface).B a)]
  {left : KernelHandler (PFunctor.sigma inputInterface) S}
  {right : KernelHandler (PFunctor.sigma inputInterface) T} {R : S → T → Prop}

/-- A coupling contract for the external services `left` and `right` gives a coupling contract
for the wired handlers that run `wiring` against `left` and against `right`. It is
`PFunctor.KernelHandler.CouplingContract.freeHandler` applied to `PFunctor.Wiring.eval`. -/
noncomputable def couplingContract
    (implementation : (b : Boxes) → PFunctor.Handler (FreeM (PFunctor.sigma (Dom b))) (Cod b))
    (contract : KernelHandler.CouplingContract left right R)
    {output : PFunctor.{uB, uB}} [∀ a, MeasurableSpace (output.B a)]
    (wiring : Wiring Boxes Arity Dom Cod Inputs inputInterface output) :
    KernelHandler.CouplingContract (fun a => runKernel implementation left wiring a)
      (fun a => runKernel implementation right wiring a) R := by
  simpa only [runKernel_eq] using contract.freeHandler (eval implementation wiring)

/-- One call `a` of the wired handler, from service states drawn from laws `μ` and `ν` that are
coupled on `R`, gives runs under `left` and `right` coupled on every measurable postcondition that
holds for equal results and `R`-related final states. Only a contract for the services is
needed. -/
theorem bind_state_laws
    (implementation : (b : Boxes) → PFunctor.Handler (FreeM (PFunctor.sigma (Dom b))) (Cod b))
    (contract : KernelHandler.CouplingContract left right R)
    {output : PFunctor.{uB, uB}}
    (wiring : Wiring Boxes Arity Dom Cod Inputs inputInterface output)
    (a : output.A) [MeasurableSpace (output.B a)]
    {μ : Measure S} {ν : Measure T} (hinit : ExpectationWP.CouplingPost μ ν R)
    {post : (output.B a × S) → (output.B a × T) → Prop}
    (hpost : MeasurableSet {out : (output.B a × S) × (output.B a × T) | post out.1 out.2})
    (hresult : ∀ x s t, R s t → post (x, s) (x, t)) :
    ExpectationWP.CouplingPost (μ.bind (runKernel implementation left wiring a))
      (ν.bind (runKernel implementation right wiring a)) post := by
  simpa only [runKernel_eq] using
    contract.bind_state_laws hinit (eval implementation wiring a) hpost hresult

end PFunctor.Wiring
