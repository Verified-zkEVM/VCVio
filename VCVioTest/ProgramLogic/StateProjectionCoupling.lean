/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import VCVio.ProgramLogic.Tactics.Relational
public import VCVio.ProgramLogic.Relational.SimulateQ.Coupling
public import VCVio.OracleComp.ProbComp.Basic

/-!
# Coupling a run with its run through a state projection

`countFlag k` answers each coin query with a fair coin, adds `k` to a counter and records the
coin. `count k` keeps only the counter, so it is `countFlag k` read through `Prod.fst`. The
examples apply `relTriple_simulateQ_run'_of_query_map_eq` to the two runs of any computation in
the two ways its docstring names, and close the one side goal each leaves, `hproj`, by `simp`.
The first example fails if `rvcstep with` stops finding the projection by unification, the second
if the rule leaves the `@[vcspec]` registry that `rvcfinish` searches.
-/

public section

open OracleSpec OracleComp OracleComp.ProgramLogic.Relational

namespace VCVioTest.ProgramLogic.StateProjectionCoupling

/-- An oracle for `coinSpec`: one query draws a fair coin, returns it, adds `k` to the counter
and records the coin as the state's second component. -/
@[expose] def countFlag (k : ℕ) : QueryImpl coinSpec (StateT (ℕ × Bool) ProbComp) where
  toFun _ := StateT.mk fun s => do
    let b ← $ᵗ Bool
    pure (b, (s.1 + k, b))

/-- An oracle for `coinSpec`: one query draws a fair coin, returns it and adds `k` to the counter,
its state. -/
@[expose] def count (k : ℕ) : QueryImpl coinSpec (StateT ℕ ProbComp) where
  toFun _ := StateT.mk fun n => do
    let b ← $ᵗ Bool
    pure (b, n + k)

example (k : ℕ) {α : Type} (oa : OracleComp coinSpec α) (s : ℕ × Bool) :
    RelTriple ((simulateQ (countFlag k) oa).run' s) ((simulateQ (count k) oa).run' s.1)
      (EqRel α) := by
  rvcstep with relTriple_simulateQ_run'_of_query_map_eq
  intro t s
  simp [countFlag, count]

example (k : ℕ) {α : Type} (oa : OracleComp coinSpec α) (s : ℕ × Bool) :
    RelTriple ((simulateQ (countFlag k) oa).run' s) ((simulateQ (count k) oa).run' s.1)
      (EqRel α) := by
  rvcfinish
  intro t s
  simp [countFlag, count]

end VCVioTest.ProgramLogic.StateProjectionCoupling
