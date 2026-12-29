/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.OracleComp.Coinductive.DynSystem
public import PolyFun.PFunctor.Dynamical.DynComputation.Bounded
public import PolyFun.PFunctor.Dynamical.Simulation

/-!
# Oracle machines

An oracle machine `M : OracleComp.OracleMachine spec α β` is a program with oracles `spec`,
written as a state machine. It has a state type `M.State` and an initial state `M.init x` for
each input `x : α`. At each state `s` the machine takes one step (`M.view s`): it either returns
a result `b : β`, or asks a query `t` together with the state `next u` to move to on each
answer `u`. A machine need not halt. Its behavior, the possibly infinite tree of queries and
results it produces, forgets the state.

A run is bounded by fuel. The run `M.runWith handler k s` from state `s` with fuel `k` answers
at most `k` queries with the handler. It returns `some b` if the machine returns `b` within
those queries, and `none` if the machine asks one more query after the `k` answers.

A machine implements a program `program : α → OracleComp spec β` (`M.Implements program`) when,
at each input `x`, its behavior is the query tree of `program x`. `M.ImplementsWithin program k`
says that the run with fuel `k` returns `some <$> program x`: the machine implements the program,
and the program makes at most `k` queries on every path. Through any handler, the fuelled run of
such a machine computes what `simulateQ` computes for the program, and a statement about the
program's distribution carries over to the machine.

`OracleComp.OracleMachine spec α β` is PolyFun's `PFunctor.DynSystem.DynComputation` at the
interface `spec.toPFunctor`. Its general theory applies by dot notation: `Implements`,
`ImplementsWithin`, `runWith` and `runWithInput`, `PFunctor.DynSystem.IsSimulation` with
`implementsWithin_of_isSimulation` (the practical way to prove `ImplementsWithin`),
`ImplementsWithin.seqComp` for sequential composition, and `DynComputation.wrap` for moving a
machine to another interface along a lens. This file adds the `OracleComp` reading of that
theory.

## Main definitions

* `OracleComp.OracleMachine spec α β`: machines with oracles `spec`, inputs `α` and results `β`.
* `OracleComp.toMachine program`: the machine whose state is the rest of the program. Each step
  asks the first query of the rest and moves to its continuation.

## Main statements

* `OracleComp.OracleMachine.implements_iff_behavior_eq`: `M.Implements program` holds exactly
  when the behavior of `M` at each input is the query tree of the program.
* `OracleComp.toMachine_implements`: `toMachine program` implements `program`.
* `OracleComp.OracleMachine.runWith_eq_simulateQ`: the fuelled run through a handler `impl` is,
  by definition, `simulateQ impl` of the unrolled machine `M.unroll k s`.
* `PFunctor.DynSystem.DynComputation.ImplementsWithin.simulateQ_run_eq`: a machine that
  implements `program` within fuel `k` returns `some <$> simulateQ impl (program x)` through any
  handler `impl` into a lawful monad.
* `PFunctor.DynSystem.DynComputation.ImplementsWithin.prEvent_none_runWithInput`: run against a
  `ProbHandler`, such a machine runs out of fuel with probability zero.
-/

@[expose] public section

universe u v w

open OracleSpec PFunctor PFunctor.DynSystem

namespace OracleComp

variable {ι : Type u} {spec : OracleSpec.{u, u} ι}

/-- An oracle machine with oracles `spec`, inputs `α` and results `β`: a state type, an initial
state for each input, and a step that at each state either returns a `β` or asks a `spec` query
and picks the next state from the answer. It is PolyFun's `DynComputation` at the polynomial
`spec.toPFunctor`. The generic notions (`Implements`, `ImplementsWithin`, `runWith`,
`seqComp`, `wrap`, simulations) apply directly. -/
abbrev OracleMachine (spec : OracleSpec.{u, u} ι) (α : Type u) (β : Type u) : Type _ :=
  DynComputation spec.toPFunctor α β

namespace OracleMachine

variable {α β : Type u} {m : Type u → Type v} [Monad m]

/-- Running a machine with fuel `k` through a `QueryImpl` is, by definition, `simulateQ` of the
unrolled machine `M.unroll k s`, the computation that runs `M` from `s` for at most `k`
queries. -/
theorem runWith_eq_simulateQ (M : OracleMachine spec α β) (impl : QueryImpl spec m)
    (k : ℕ) (s : M.State) :
    M.runWith impl.toHandler k s = simulateQ impl (ofFreeM (M.unroll k s)) := rfl

/-- Input form of `runWith_eq_simulateQ`. -/
theorem runWithInput_eq_simulateQ (M : OracleMachine spec α β) (impl : QueryImpl spec m)
    (k : ℕ) (x : α) :
    M.runWithInput impl.toHandler k x = simulateQ impl (ofFreeM (M.unroll k (M.init x))) := rfl

/-- `M.Implements program` holds exactly when, at each input, the behavior of `M` equals the
query tree of the program. The behavior is the possibly infinite tree of queries and results
in `Resumption`, which forgets the machine state. Implementation is therefore a statement about
behaviors only. -/
theorem implements_iff_behavior_eq (M : OracleMachine spec α β)
    (program : α → OracleComp spec β) :
    M.Implements program ↔
      ∀ x, M.toDynSystem.behavior (M.init x) = FreeM.toResumption (program x) :=
  Iff.rfl

end OracleMachine

/-- The machine that runs a program family directly: the state is the rest of the program, the
initial state at `x` is `program x`, and each step asks the first query of the rest and moves to
its continuation on the answer. It is PolyFun's `DynComputation.ofFreeM` at `OracleComp`. -/
abbrev toMachine {α β : Type u} (program : α → OracleComp spec β) :
    OracleMachine spec α β :=
  DynComputation.ofFreeM program

/-- Every program family is implemented by the machine `toMachine program`. -/
theorem toMachine_implements {α β : Type u} (program : α → OracleComp spec β) :
    (toMachine program).Implements program :=
  DynComputation.implements_ofFreeM program

end OracleComp

namespace PFunctor.DynSystem.DynComputation.ImplementsWithin

/- The `simulateQ` readings of `ImplementsWithin` live in PolyFun's namespace so that dot
notation on `h : M.ImplementsWithin program k` finds them. -/

open OracleComp OracleSpec

variable {ι : Type u} {spec : OracleSpec.{u, u} ι} {α β : Type u}
  {m : Type u → Type v} [Monad m]

/-- A machine that implements `program` within fuel `k` computes the program through every
handler `impl` into a lawful monad: its fuelled run is `some <$> simulateQ impl (program x)`.
This is `DynComputation.ImplementsWithin.runWithInput_eq` for `QueryImpl`. -/
theorem simulateQ_run_eq [LawfulMonad m] {M : OracleMachine spec α β}
    {program : α → OracleComp spec β} {k : ℕ}
    (h : M.ImplementsWithin program k) (impl : QueryImpl spec m) (x : α) :
    M.runWithInput impl.toHandler k x = some <$> simulateQ impl (program x) :=
  h.runWithInput_eq impl.toHandler x

/-- Through a deterministic handler `QueryImpl.ofFn hf`, a machine that implements `program`
within fuel `k` returns `some` of the value that the handler computes for the program. -/
theorem runWithInput_ofFn_eq {M : OracleMachine spec α β}
    {program : α → OracleComp spec β} {k : ℕ}
    (h : M.ImplementsWithin program k) (hf : OracleHandler spec) (x : α) :
    M.runWithInput (QueryImpl.ofFn hf).toHandler k x =
      some (evalWithAnswerFn (QueryImpl.ofFn hf) (program x)) :=
  h.runWithInput_eq (QueryImpl.ofFn hf).toHandler x

/-- Run against a `ProbHandler`, a machine that implements `program` within fuel `k` runs out of
fuel with probability zero: the event `y = none` has probability `0`. -/
theorem prEvent_none_runWithInput {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {M : OracleMachine spec α β} {program : α → OracleComp spec β} {k : ℕ}
    (h : M.ImplementsWithin program k) (impl : ProbHandler spec) (x : α) :
    Pr{let y ← M.runWithInput impl.toHandler k x}[y = none] = 0 := by
  rw [h.simulateQ_run_eq impl x]
  simp [prEvent_norm]

end PFunctor.DynSystem.DynComputation.ImplementsWithin
