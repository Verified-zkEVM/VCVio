/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.OracleComp.SimSemantics.SimulateQ

/-!
# Running Probabilistic Computations in `IO`

This file defines `OracleComp.runIO`, which runs a `ProbComp` in the `IO` monad and answers each
uniform query with Lean's pseudorandom number generator `IO.rand`. The file registers it as a
`MonadLift ProbComp IO` instance, which lets `#eval` run a `ProbComp`. The definitions
`OracleComp.test1` to `OracleComp.test4` are small examples to run.

## Main definitions

* `OracleComp.runIO`: run a `ProbComp` in `IO`.
-/

@[expose] public section

open OracleSpec

namespace OracleComp

/-- Run a `ProbComp` in `IO`. Each query `n` to `unifSpec` is answered by `IO.rand 0 n`, a
pseudorandom number from `0` to `n`, as an element of `Fin (n + 1)`. -/
protected def runIO {α : Type} (oa : ProbComp α) : IO α :=
  simulateQ (spec := unifSpec) ⟨fun n => Fin.ofNat (n + 1) <$> (IO.rand 0 n).toIO⟩ oa

/-- Automatic lifting of probabilistic computations into `IO`. -/
instance : MonadLift ProbComp IO where monadLift := OracleComp.runIO

/-- An executable sample computation: draw `x` uniformly from `{0, …, 1618}` and `y` uniformly
from `{0, …, 3141}`, and return `(x, y, x + y)`. -/
def test1 : ProbComp (ℕ × ℕ × ℕ) := do
  let x ← $[0..1618]
  let y ← $[0..3141]
  return (x, y, x + y)

/-- A list of `n` independent uniform draws from `{0, …, 100}`, built by recursion on `n`. -/
def test2 (n : ℕ) : ProbComp (List ℕ) := do
  match n with
  | 0 => return []
  | n + 1 => return (← $[0..100]) :: (← test2 n)

/-- A list of `n` independent uniform draws from `{0, …, 100}`, accumulated by a `for` loop
over a mutable variable. -/
def test3 (n : ℕ) : ProbComp (List ℕ) := do
  let mut xs := []
  for _ in List.range n do
    xs := (← $[0..100]) :: xs
  return xs

/-- A list of `n` independent uniform draws from `{0, …, 100}`, built with `List.mapM`. -/
def test4 (n : ℕ) : ProbComp (List ℕ) := do
  (List.replicate n ()).mapM (fun () => Fin.val <$> ($[0..100]))

end OracleComp
