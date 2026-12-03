/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import PolyFun.PFunctor.Free.Measure.Kernel.Transport
public import PolyFun.Control.Monad.Measure.Relational.Bind
public import VCVio.EvalDist.Defs.Measure.Core
public import ToMathlib.MeasureTheory.Measure.GiryMonad
public import ToMathlib.MeasureTheory.Measure.Monotone

/-!
# Coupling contracts for kernel handlers

A kernel handler `PFunctor.KernelHandler P S` answers each operation `a` of the interface `P`
from a state of type `S`: it is a kernel that samples the answer and the new state jointly. The
state may be continuous. `PFunctor.FreeM.runKernel` runs a whole program `FreeM P α` with such a
handler, as a kernel from the starting state to the result and the final state.

This file proves that two kernel handlers `left` (on states `S`) and `right` (on states `T`) give
runs of every program that can be coupled with equal results and related final states, once a
single operation can be coupled in this way. The data for one operation is a
`PFunctor.KernelHandler.CouplingContract left right R`: a joint handler on `S × T` that gives
both handlers the same answer, has `left` and `right` as its two projections on `R`-related
states, and keeps the states `R`-related almost surely. The coupling of whole runs holds for
every program, including programs that choose later operations based on earlier answers, and
for random starting states drawn from any two laws that are coupled on `R`. Each handler keeps
its single state across all operations of the program.

## Main definitions

* `PFunctor.KernelHandler.CouplingContract left right R`: a coupling of one operation of `left`
  and `right` from `R`-related states, with equal answers and `R`-related new states.
* `PFunctor.KernelHandler.CouplingContract.runJoint`: the joint kernel that runs a program with
  the joint handler and returns the result with each final state.
* `PFunctor.KernelHandler.CouplingContract.freeHandler`: the contract for the handlers that
  answer each operation of another interface `Q` by running a program over `P`.

## Main statements

* `PFunctor.KernelHandler.CouplingContract.runJoint_isCoupling`: from `R`-related states,
  `runJoint` is a coupling of the runs of the program under `left` and under `right`.
* `PFunctor.KernelHandler.CouplingContract.runJoint_ae`: from `R`-related states, `runJoint`
  satisfies almost surely every measurable postcondition that holds for equal results and
  `R`-related final states.
* `PFunctor.KernelHandler.CouplingContract.bind_state_laws`: if the starting laws `μ` and `ν` are
  coupled on `R`, then the runs of any program from `μ` and from `ν` are coupled on every
  measurable postcondition that holds for equal results and `R`-related states.
-/

public section

open MeasureTheory ProbabilityTheory

universe uA uB uS uT uR

namespace PFunctor

variable {P : PFunctor.{uA, uB}} {S : Type uS} {T : Type uT}
  [∀ a, MeasurableSpace (P.B a)] [MeasurableSpace S] [MeasurableSpace T]

/-- A coupling of one operation of the kernel handlers `left` (on states `S`) and `right` (on
states `T`) from `R`-related states. It is a joint handler on `S × T` that gives both sides the
same answer, whose projections on `R`-related states are `left` and `right`, and which keeps the
states `R`-related almost surely. `CouplingContract.bind_state_laws` extends it to whole runs of
any program. -/
structure KernelHandler.CouplingContract (left : KernelHandler P S)
    (right : KernelHandler P T) (R : S → T → Prop) where
  /-- Joint operation kernels, retaining both private states. -/
  joint : KernelHandler P (S × T)
  /-- The related-state region is measurable. -/
  measurable_relation : MeasurableSet {state : S × T | R state.1 state.2}
  /-- Projecting the first private state gives the left operation. -/
  map_left : ∀ a state, R state.1 state.2 →
    (joint a state).map (fun out => (out.1, out.2.1)) = left a state.1
  /-- Projecting the second private state gives the right operation. -/
  map_right : ∀ a state, R state.1 state.2 →
    (joint a state).map (fun out => (out.1, out.2.2)) = right a state.2
  /-- A local operation preserves the state relation almost everywhere. -/
  invariant : ∀ a state, R state.1 state.2 → ∀ᵐ out ∂joint a state, R out.2.1 out.2.2

namespace KernelHandler.CouplingContract

variable [∀ a, Countable (P.B a)] [∀ a, MeasurableSingletonClass (P.B a)]
  {left : KernelHandler P S} {right : KernelHandler P T} {R : S → T → Prop}
  (contract : CouplingContract left right R)
  {α : Type uR} [MeasurableSpace α]

/-- Run `program` with the joint handler of the contract and return the result paired with
each final state: a kernel from `S × T` to `(α × S) × (α × T)`. -/
noncomputable def runJoint (program : FreeM P α) : Kernel (S × T) ((α × S) × (α × T)) :=
  (FreeM.runKernel contract.joint program).map fun out =>
    ((out.1, out.2.1), (out.1, out.2.2))

private theorem measurable_split :
    Measurable (fun out : α × (S × T) => ((out.1, out.2.1), (out.1, out.2.2))) :=
  (measurable_fst.prodMk measurable_snd.fst).prodMk
    (measurable_fst.prodMk measurable_snd.snd)

/-- From `R`-related states, `runJoint` is a coupling of the run of `program` under `left` and
the run under `right`. -/
theorem runJoint_isCoupling (program : FreeM P α) {state : S × T}
    (hstate : R state.1 state.2) :
    Measure.IsCoupling (contract.runJoint program state)
      (FreeM.runKernel left program state.1) (FreeM.runKernel right program state.2) := by
  rw [runJoint, Kernel.map_apply _ measurable_split]
  constructor
  · rw [Measure.fst, Measure.map_map measurable_fst measurable_split]
    exact FreeM.map_runKernel_state contract.joint left Prod.fst measurable_fst
      contract.map_left contract.invariant program hstate
  · rw [Measure.snd, Measure.map_map measurable_snd measurable_split]
    exact FreeM.map_runKernel_state contract.joint right Prod.snd measurable_snd
      contract.map_right contract.invariant program hstate

/-- From `R`-related states, `runJoint` satisfies almost surely every measurable postcondition
`post` that holds for equal results and `R`-related final states. -/
theorem runJoint_ae (program : FreeM P α) {state : S × T} (hstate : R state.1 state.2)
    {post : (α × S) → (α × T) → Prop}
    (hpost : MeasurableSet {out : (α × S) × (α × T) | post out.1 out.2})
    (hresult : ∀ x s t, R s t → post (x, s) (x, t)) :
    ∀ᵐ out ∂contract.runJoint program state, post out.1 out.2 := by
  rw [runJoint, Kernel.map_apply _ measurable_split]
  apply (ae_map_iff measurable_split.aemeasurable hpost).2
  exact (FreeM.runKernel_ae_invariant contract.joint contract.measurable_relation
    contract.invariant program hstate).mono fun out hout => hresult out.1 out.2.1 out.2.2 hout

include contract in
/-- If the starting laws `μ` on `S` and `ν` on `T` are coupled on `R`, then the runs of any
program under `left` from `μ` and under `right` from `ν` are coupled on every measurable
postcondition that holds for equal results and `R`-related final states. -/
theorem bind_state_laws {μ : Measure S} {ν : Measure T}
    (hinit : ExpectationWP.CouplingPost μ ν R) (program : FreeM P α)
    {post : (α × S) → (α × T) → Prop}
    (hpost : MeasurableSet {out : (α × S) × (α × T) | post out.1 out.2})
    (hresult : ∀ x s t, R s t → post (x, s) (x, t)) :
    ExpectationWP.CouplingPost (μ.bind (FreeM.runKernel left program))
      (ν.bind (FreeM.runKernel right program)) post := by
  exact hinit.bind (FreeM.runKernel left program).measurable
    (FreeM.runKernel right program).measurable (contract.runJoint program).measurable hpost
      fun state hstate => ⟨contract.runJoint_isCoupling program hstate,
        contract.runJoint_ae program hstate hpost hresult⟩

end KernelHandler.CouplingContract

namespace KernelHandler.CouplingContract

variable [∀ a, Countable (P.B a)] [∀ a, MeasurableSingletonClass (P.B a)]
  {left : KernelHandler P S} {right : KernelHandler P T} {R : S → T → Prop}
  (contract : CouplingContract left right R)
  {Q : PFunctor.{uA, uB}} [∀ a, MeasurableSpace (Q.B a)]

/-- A contract for `left` and `right` gives a contract for the handlers of another interface
`Q` that answer each operation `a` by running the program `implementation a` over `P` under
`left` or `right`. The new contract can be used again one layer up, as in
`PFunctor.Wiring.couplingContract`. -/
noncomputable def freeHandler (implementation : (a : Q.A) → FreeM P (Q.B a)) :
    CouplingContract (fun a => FreeM.runKernel left (implementation a))
      (fun a => FreeM.runKernel right (implementation a)) R where
  joint a := FreeM.runKernel contract.joint (implementation a)
  measurable_relation := contract.measurable_relation
  map_left a _ hstate := FreeM.map_runKernel_state contract.joint left Prod.fst measurable_fst
    contract.map_left contract.invariant (implementation a) hstate
  map_right a _ hstate := FreeM.map_runKernel_state contract.joint right Prod.snd measurable_snd
    contract.map_right contract.invariant (implementation a) hstate
  invariant a _ hstate := FreeM.runKernel_ae_invariant contract.joint
    contract.measurable_relation contract.invariant (implementation a) hstate

end KernelHandler.CouplingContract
end PFunctor
