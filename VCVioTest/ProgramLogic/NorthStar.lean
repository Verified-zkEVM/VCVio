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
public import VCVioTest.ProgramLogic.NorthStar.Protocol
public import VCVioTest.ProgramLogic.NorthStar.Independence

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
  the example to move to the first kind. The convention follows the dated `fail_if_success`
  guards of `VCVioTest/ProbabilityTactics.lean`.

| | `pvcgen` alone | with a hint | gap |
|---|---|---|---|
| Structure (`NorthStar/Structure.lean`) | 13 | 2 | 0 |
| One sample (`NorthStar/OneSample.lean`) | 12 | 0 | 0 |
| Expectation (`NorthStar/Expectation.lean`) | 11 | 0 | 0 |
| Calculation (`NorthStar/Calculation.lean`) | 1 | 0 | 4 |
| Stateful oracle (`NorthStar/StatefulOracle.lean`) | 6 | 0 | 1 |
| Game hop (`NorthStar/GameHop.lean`) | 4 | 0 | 0 |
| Interactive protocols (`NorthStar/Protocol.lean`) | 2 | 0 | 12 |
| Independence and conditioning (`NorthStar/Independence.lean`) | 2 | 0 | 11 |
| Total | 51 | 2 | 28 |

The two hints are the parity facts in the step conditions of two loops, whose invariants are
given in core's form. The gaps come from a few causes, each described in the tier where it
appears. Those of the first seven tiers are checklist items in Phase A of #1155.

* A bound over an opaque prefix by a bound on every continuation, a library `Pr` bound whose
  hypotheses are in context, and recursions that a reader proves by induction (`Calculation`).
* Query bounds through a handler, which are not a goal form of `pvcgen` (`StatefulOracle`).
* Events of an `OptionT` run that its support decides, the support of an `OptionT` bind, runs of
  lifted programs under a sum of handlers, and a bound after a uniform draw (`Protocol`).
* Splitting a uniform draw on a product, taking a constant out of an expectation, reindexing by a
  bijection that preserves the uniform law, counting solutions, closing arithmetic in `ℝ≥0∞`, and
  the freshness of a random-oracle query on the support of an earlier run (`Independence`).
-/
