/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVioTest.ProgramLogic.NorthStar.Structure
public import VCVioTest.ProgramLogic.NorthStar.OneSample
public import VCVioTest.ProgramLogic.NorthStar.Expectation
public import VCVioTest.ProgramLogic.NorthStar.Calculation
public import VCVioTest.ProgramLogic.NorthStar.StatefulOracle
public import VCVioTest.ProgramLogic.NorthStar.GameHop

/-!
# What `pvcgen` should make trivial

Each tier collects steps that a paper treats as obvious and checks whether `pvcgen` proves them.
A step falls into one of three kinds.

* **`pvcgen` alone.** The proof is `pvcgen`.
* **With a hint.** The proof is `pvcgen` followed by the one fact a reader would need named, such
  as `simp_all` to use a hypothesis the verification condition keeps.
* **Gap.** `pvcgen` does not close the step. The example states it, proves it by hand without
  `sorry`, and carries a comment `gap(pvcgen, <date>)` naming what is missing: a spec, a library
  lemma used as a rule, a lattice operation, or a core feature. Its first line
  `fail_if_success (pvcgen; done)` fails once `pvcgen` closes the step, so the test then asks for
  the example to move to the first kind. Where `pvcgen` throws instead of leaving a goal, the
  check is `fail_if_success pvcgen`. The convention follows the dated `fail_if_success` guards of
  `VCVioTest/ProbabilityTactics.lean`.

| | `pvcgen` alone | with a hint | gap |
|---|---|---|---|
| Structure (`NorthStar/Structure.lean`) | 8 | 1 | 6 |
| One sample (`NorthStar/OneSample.lean`) | 2 | 0 | 9 |
| Expectation (`NorthStar/Expectation.lean`) | 3 | 0 | 8 |
| Calculation (`NorthStar/Calculation.lean`) | 0 | 0 | 5 |
| Stateful oracle (`NorthStar/StatefulOracle.lean`) | 2 | 0 | 5 |
| Game hop (`NorthStar/GameHop.lean`) | 0 | 0 | 4 |
| Total | 15 | 1 | 37 |

The gaps come from a few causes, each described in the tier where it first appears. Each cause
is a checklist item in Phase A of #1155, except the event algebra of the third, which is generic
and tracked in Verified-zkEVM/PolyFun#619.

* An event over `x.run s` for a `StateT`, `ReaderT` or `WriterT` program, including the run of a
  stateful handler, lowers to `wp` of an `OracleComp` program applied to a state, and no rule
  turns it back into a transformer triple (`Structure`, `StatefulOracle`).
* An equality or upper bound on the event of a uniform draw lowers to an unevaluated integral
  `∫⁻ y, y ∂𝒟[…]`; only lower bounds reach the averaged form `(∑' x, …) / Nat.card α`
  (`OneSample`, `Calculation`).
* An event over a sequence of draws, `Pr{let x ← oa; let y ← ob}[r x y]`, is matched by neither the
  swap planner nor the laws of the event algebra, and a comparison of two events lowers each side
  separately (`Expectation`, `GameHop`).
* The finish does not use hypotheses, does not unfold recursive definitions, and applies no library
  `Pr` bound (`Structure`, `Calculation`, `StatefulOracle`).
* `pvcgen` throws `unknown free variable` on an equality of two events that differ by a
  re-randomized draw (`GameHop`).
-/
