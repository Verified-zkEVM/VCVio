/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import PolyFun.PFunctor.Wiring
public import VCVio.OracleComp.SimSemantics.SimulateQ

/-!
# Recursive wirings as oracle computations

PolyFun's `PFunctor.Wiring` describes a system built from boxes: each box answers the queries of
its output interface by making queries to the interfaces of its ports, and each port is wired
either to another box or to an external input. This file takes wirings with a single external
input, the oracles of `spec`, and turns them into oracle computations.
`PFunctor.Wiring.oracleProgram implementation wiring a` is the `OracleComp spec` computation that
answers the query `a` to the output interface: each box runs its implementation, and every
external wire becomes a query to `spec`. All external wires query the same oracles. When the
computation is run with one handler through `simulateQ`, that handler answers them all and they
share its state.

## Main definitions

* `PFunctor.Wiring.oracleProgram`: the oracle computation that answers a query to the output
  interface of a wiring.

## Main statements

* `PFunctor.Wiring.oracleProgram_input`: an external wire makes one query to `spec`.
* `PFunctor.Wiring.oracleProgram_box`: a box runs its implementation, with the queries to each
  port answered by the computation of the child wiring on that port.
-/

public section

open OracleComp

universe uB

namespace PFunctor.Wiring

attribute [local implicit_reducible] PFunctor.sigma

variable {ι Boxes : Type} {spec : OracleSpec.{0, uB} ι} {Arity : Boxes → Type}
  {Dom : (b : Boxes) → Arity b → PFunctor.{0, uB}} {Cod : Boxes → PFunctor.{0, uB}}

/-- The `OracleComp spec` computation that answers the query `a` to the output interface of
`wiring`. It evaluates the wiring with `PFunctor.Wiring.eval`, using `implementation b` for each
box `b`, and turns each query to the external input into the same query to `spec`. -/
@[expose] def oracleProgram
    (implementation : (b : Boxes) → Handler (FreeM (PFunctor.sigma (Dom b))) (Cod b))
    {output : PFunctor.{0, uB}}
    (wiring : Wiring Boxes Arity Dom Cod Unit (fun _ => spec.toPFunctor) output)
    (a : output.A) : OracleComp spec (output.B a) :=
  (wiring.eval implementation a).liftM
    fun q : (PFunctor.sigma fun _ : Unit => spec.toPFunctor).A =>
      FreeM.lift (P := spec.toPFunctor) q.2

/-- A wiring that is only the external input answers `a` with one query to `spec`. -/
@[simp]
theorem oracleProgram_input
    (implementation : (b : Boxes) → Handler (FreeM (PFunctor.sigma (Dom b))) (Cod b)) (a : ι) :
    oracleProgram (spec := spec) implementation (.input ()) a =
      FreeM.lift (P := spec.toPFunctor) a := by
  simp only [oracleProgram, eval_input]
  exact FreeM.liftM_lift
    (fun q : (PFunctor.sigma fun _ : Unit => spec.toPFunctor).A =>
      FreeM.lift (P := spec.toPFunctor) q.2) ⟨(), a⟩

/-- The computation of a box answers `a` by running `implementation b a`, with each query to a
port answered by the computation of the child wiring on that port. -/
theorem oracleProgram_box
    (implementation : (b : Boxes) → Handler (FreeM (PFunctor.sigma (Dom b))) (Cod b)) (b : Boxes)
    (children : (port : Arity b) →
      Wiring Boxes Arity Dom Cod Unit (fun _ => spec.toPFunctor) (Dom b port))
    (a : (Cod b).A) :
    oracleProgram implementation (.box b children) a =
      (implementation b a).liftM (fun q : (PFunctor.sigma (Dom b)).A =>
        oracleProgram implementation (children q.1) q.2) := by
  simp only [oracleProgram, eval_box, FreeM.liftM_comp]
  rfl

end PFunctor.Wiring
