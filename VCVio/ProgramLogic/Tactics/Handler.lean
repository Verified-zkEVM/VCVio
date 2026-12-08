/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public meta import Lean.Elab.Tactic.Basic
public import VCVio.OracleComp.QueryTracking.HandlerSimp

/-!
# Handler Normalization Tactic

This file defines `handler_step`, which rewrites the goal with one
`simp only [handler_nf, handler_simp]` call. That call rewrites with the union of PolyFun's
generic `handler_nf` simp set and VCVio's `handler_simp` set, which holds the equations for
`simulateQ` and for VCVio's query handlers, such as the caching, logging, counting and seeded
handlers. Use it when a proof is stuck behind handler combinators: it exposes the handler body
or the shape of the run, and the proof continues with `pvcgen`, `vcstep`, `rvcstep` or direct
proof steps.

## Tactics

* `handler_step`: rewrites the goal with `handler_nf` and `handler_simp` until no rule applies.
  It fails when no rule applies to the goal.
-/

public meta section

open Lean Elab Tactic

namespace OracleComp.ProgramLogic

/-- `handler_step` rewrites the goal with `simp only [handler_nf, handler_simp]`, the union of the
`handler_nf` and `handler_simp` simp sets. It fails when no rule applies. -/
syntax (name := handlerStep) "handler_step" : tactic

elab_rules : tactic
  | `(tactic| handler_step) => do
      evalTactic (← `(tactic| simp only [handler_nf, handler_simp]))

end OracleComp.ProgramLogic
