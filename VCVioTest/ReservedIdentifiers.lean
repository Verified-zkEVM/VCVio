/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio

/-!
# Identifier-shaped parser tokens

A string atom that looks like an identifier, such as `"as"` in `syntax "vcstep" "as" …`, enters
the token table unless it leads a tactic or is written `&"as"`. Every file that imports the
declaring module then reads the word as a keyword, so a binder `as`, an alternative
`| left i =>` or an argument named `result` stops parsing (`docs/agents/gotchas.md`, gotcha 32).

This file pins that no module of `VCVio` or `ToMathlib` adds such a token beyond those that core
Lean and the dependencies already declare. Scoped notation, which takes effect only under
`open scoped`, is not checked. The binders below use the words that the program-logic tactics and
the query-cost notation spell with identifier atoms.
-/

public section

namespace VCVioTest.ReservedIdentifiers

/-- info: [] -/
#guard_msgs in
open Lean Parser in
run_cmd do
  let env ← getEnv
  let builtin ← builtinTokenTable.get
  let own (m : Name) : Bool := m.getRoot == `VCVio || m.getRoot == `ToMathlib
  let isIdentLike (s : String) : Bool := !s.isEmpty && isIdFirst s.front && s.all isIdRest
  let mut known : Std.HashSet String := {}
  let mut declared : Array (String × Name) := #[]
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    for e in parserExtension.ext.getModuleEntries env i do
      if let .global (.token tk) := e then
        if own m then declared := declared.push (tk, m) else known := known.insert tk
  let added := declared.filter fun (tk, _) =>
    isIdentLike tk && !known.contains tk && (builtin.find? tk).isNone
  logInfo m!"{added.toList.eraseDups}"

/-- The words of the `vcstep`, `rvcstep` and `ExpectedQueryCost` syntax stay identifiers. -/
def words (as left right sym upto trans under via : Nat) : Nat :=
  as + left + right + sym + upto + trans + under + via

example (i : Fin (2 + 3)) : True := by
  induction i using Fin.addCases with
  | left i => trivial
  | right i => trivial

end VCVioTest.ReservedIdentifiers
