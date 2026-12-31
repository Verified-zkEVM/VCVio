/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public meta import VCVio.ProgramLogic.Tactics.Common.Core

/-! # VC Spec Intermediate Representation

Tactic-level intermediate representation used to classify program-logic
specification rules for diagnostic messages, registry bookkeeping, and
structural candidate filtering. The discrimination-tree indexing itself lives
in `Registry.lean` and operates on `Lean.Meta.Sym.Pattern`; the IR defined
here is a light-weight summary attached to each `@[vcspec]` entry.
-/

public meta section

open Lean Elab Meta

namespace OracleComp.ProgramLogic

/-- Broad category of a `@[vcspec]` rule, derived from the head of the
theorem's statement (`RelTriple`, `RelWP`). -/
inductive VCSpecKind where
  | relTriple
  | relWP
  deriving Inhabited, BEq, Repr

/-- Coarse syntactic shape of a single oracle computation slot of a
`@[vcspec]` rule, computed by `classifyVCSpecCompForm`. The first four forms describe the
head of the term; `replicate`, `listMapM`, `listFoldlM`, `simulateQ` and `query` record an
occurrence anywhere inside it. Used for coarse secondary filtering when the
discrimination tree returns multiple candidates. -/
inductive VCSpecCompForm where
  | bind
  | pure
  | ite
  | map
  | replicate
  | listMapM
  | listFoldlM
  | query
  | simulateQ
  | other
  deriving Inhabited, BEq, Repr

/-- Combined comp-form of a rule's two computation slots. -/
inductive VCSpecCompPattern where
  | relational (leftForm rightForm : VCSpecCompForm)
  deriving Inhabited, BEq, Repr

/-- Normalized summary of a `@[vcspec]` rule attached to every registered
entry. The discrimination tree is the primary index; this summary powers
kind-filtered iteration helpers and structural-compatibility scoring in
the planner. -/
structure NormalizedVCSpec where
  /-- The category of the rule, read off the head of its statement. -/
  kind : VCSpecKind
  /-- The coarse syntactic shape (`VCSpecCompForm`) of the rule's computation slots. -/
  compPattern : VCSpecCompPattern
  deriving Inhabited, BEq, Repr

/-- Rough structural summary of a computation slot. The tests run in order: `bind`
(including `StateT.bind`), `pure`, `ite` / `dite` and `map` are tested at the head of
the term; `OracleComp.replicate`, `List.mapM`, `List.foldlM`, `simulateQ` and `query`
are found anywhere inside it. A term matching none of them is `.other`. -/
def classifyVCSpecCompForm (comp : Expr) : VCSpecCompForm :=
  let comp := comp.consumeMData
  if isBindExpr comp then
    .bind
  else if isPureExpr comp then
    .pure
  else if isIfExpr comp then
    .ite
  else if isMapExpr comp then
    .map
  else if isReplicateExpr comp then
    .replicate
  else if isListMapMExpr comp then
    .listMapM
  else if isListFoldlMExpr comp then
    .listFoldlM
  else if isSimulateQAction comp then
    .simulateQ
  else if (findAppWithHead? ``query comp).isSome then
    .query
  else
    .other

/-- Pair the `classifyVCSpecCompForm` summaries of the two computation slots
`oa`/`ob` into a `.relational` `VCSpecCompPattern`, the comp-pattern shape used
by relational `@[vcspec]` rules. -/
def classifyRelationalCompPattern (oa ob : Expr) : VCSpecCompPattern :=
  .relational (classifyVCSpecCompForm oa) (classifyVCSpecCompForm ob)

end OracleComp.ProgramLogic
