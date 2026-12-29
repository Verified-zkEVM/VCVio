/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public meta import Lean.Meta.Sym.Pattern
public meta import Lean.Meta.Sym.Simp.DiscrTree
public meta import Lean.Elab.Tactic.Do.Attr
public import ToMathlib.Control.Monad.RelWP
public meta import VCVio.ProgramLogic.Tactics.Common.SpecIR

/-!
# VCSpec Registry

Discrimination-tree backed registry for the `@[vcspec]` lemmas of the relational
program-logic tactics `rvcstep` and `rvcgen`. Unary specifications are core's `@[spec]` rules,
which core `vcgen`, `vcstep` and `pvcgen` use.

The registry indexes each registered theorem by the left-hand computation of its conclusion, a
relational triple or `RelWP` bound. A separate constant-name filter on the right-hand head keeps
lookups precise without paying for two structural matches.

## Implementation notes

Patterns are constructed via `Lean.Meta.Sym.mkPatternFromDeclWithKey`. That pipeline
preprocesses the theorem type (unfolding reducibles, renaming universe parameters,
collecting proof / instance argument metadata), internalizes `∀`-bound variables as
de Bruijn indices, and lets us pick the index key (the computation expression) out
of the preprocessed body. The resulting `Sym.Pattern` is then inserted into a
`Lean.Meta.DiscrTree` via `Sym.insertPattern`, which wildcards proof / instance
arguments and bound variables in the key sequence.

Because `Sym.preprocessType` unfolds the user-facing abbreviations
(`RelTriple`, `RelWP`) into their cores (`MAlgRelOrdered.*`), the selector matches on the
unfolded heads (plus the folded abbreviations as a safety net). On the lookup side we apply
`withReducible <| whnf` to the goal's computation before querying, matching the
normalization performed during pattern preprocessing.

## Alignment with core `SpecTheorem`

Entries mirror the layout of `Lean.Elab.Tactic.VCGen.SpecAttr.SpecTheorem`
wherever possible:

* `proof : SpecProof` is reused directly, so entries can be global
  declarations (the common case for `@[vcspec]`), local hypotheses, or raw
  proof expressions.
* `pattern : Sym.Pattern` indexes the program sub-expression and carries binder types, universe
  parameters and proof/instance slot metadata.
* `priority : Nat` uses the same default as `SpecTheorem` so attribute
  overrides carry over cleanly.

## Future-proofing note

`Lean.Meta.Sym` is under active development upstream; minor shape changes to
`Sym.Pattern`, `Sym.insertPattern`, or `Sym.DiscrTree.getMatch` between Lean
releases should be expected. If a toolchain bump breaks the registry, the
affected surface is confined to the selector in `buildVCSpecEntry` and the
lookup path in `getRegisteredRelationalVCSpecEntries`; downstream tactic dispatch works
through `VCSpecEntry.declName?` / `VCSpecEntry.theoremName!` and is
insulated from `Sym` API churn.
-/

public meta section

open Lean Elab Meta Lean.Meta
open Lean.Elab.Tactic.VCGen.SpecAttr (SpecProof)

namespace OracleComp.ProgramLogic

/-- A registered `@[vcspec]` lemma together with everything the planner needs.

Layout mirrors `Lean.Elab.Tactic.VCGen.SpecAttr.SpecTheorem`: `proof` is a
shared `SpecProof`, `pattern` is a `Sym.Pattern` as in core,
and `priority` uses the same default macro expansion. `spec` and `rightHead?`
are VCVio-specific diagnostic / planner extras that core does not need. -/
structure VCSpecEntry where
  /-- Origin of the proof: a global declaration, a local hypothesis, or a
  raw proof expression. For `@[vcspec]` attribute registrations this is
  always `.global declName`, but keeping the full `SpecProof` ADT leaves
  room for a future tactic-level `vcspec` syntax that feeds hypotheses in
  directly, and for direct interop with core `SpecTheorem`. -/
  proof : SpecProof
  /-- Sym-level pattern used for discrimination-tree indexing. The pattern
  stores the program sub-expression plus enough bookkeeping (level params,
  ∀-binder types, proof / instance slots) for `Sym.insertPattern` and
  `Sym.getMatch` to work; it is also used by core `SpecTheorem.pattern`. -/
  pattern : Lean.Meta.Sym.Pattern
  /-- Normalized IR summary attached for diagnostics and planner ranking.
  Not consumed by the discrimination-tree layer. -/
  spec : NormalizedVCSpec
  /-- Right-hand head constant, used as a secondary filter on lookups. -/
  rightHead? : Option Name := none
  /-- User-supplied priority; same default as `SpecTheorem.priority`. -/
  priority : Nat := eval_prio default
  deriving Inhabited

instance : BEq VCSpecEntry where
  beq a b := a.proof == b.proof

/-- Global declaration name for entries registered via `@[vcspec]`; `none`
for entries backed by a local hypothesis or raw proof expression. -/
def VCSpecEntry.declName? (entry : VCSpecEntry) : Option Name :=
  match entry.proof with
  | .global n => some n
  | _ => none

/-- Global declaration name of an entry registered via `@[vcspec]` on a global theorem.
Returns `Name.anonymous` for entries backed by a local hypothesis or raw proof expression. -/
def VCSpecEntry.theoremName! (entry : VCSpecEntry) : Name :=
  entry.declName?.getD Name.anonymous

/-- Broad rule category (`RelTriple` / `RelWP`) of the entry,
read off the `kind` field of its `NormalizedVCSpec` (`VCSpecEntry.spec`). -/
def VCSpecEntry.kind (entry : VCSpecEntry) : VCSpecKind :=
  entry.spec.kind

/-- Persistent state for the `@[vcspec]` registry.

* `all` retains insertion order, used by `kind`-indexed iteration helpers.
* `relational` indexes the entries by their `oa` `Sym.Pattern`;
  the right-hand head check happens at lookup time. -/
structure VCSpecRegistry where
  /-- Every registered entry, in insertion order, used by `kind`-indexed iteration. -/
  all : Array VCSpecEntry := #[]
  /-- Relational entries, keyed by the pattern of their left computation; the head of the
  right computation is checked at lookup time. -/
  relational : DiscrTree VCSpecEntry := .empty
  deriving Inhabited

/-- The scoped environment extension holding the registered `@[vcspec]` entries. -/
initialize vcSpecRegistry :
    SimpleScopedEnvExtension
      VCSpecEntry
      VCSpecRegistry ←
  registerSimpleScopedEnvExtension {
    addEntry := fun registry entry =>
      { registry with
          all := registry.all.push entry
          relational := Lean.Meta.Sym.insertPattern registry.relational entry.pattern entry }
    initial := {}
  }

/-! ### Preprocessed-body head matchers

`Sym.preprocessType` aggressively unfolds reducible abbreviations (including our
own `RelTriple`, `RelWP` wrappers) before handing the body to
the selector. These helpers match on both the folded (`OracleComp.ProgramLogic.…`)
and unfolded (`MAlgRelOrdered.…`) heads so registrations are
robust to future reducibility shifts.
-/

private def relTripleHeadNames : Array Name :=
  #[``OracleComp.ProgramLogic.Relational.RelTriple, ``MAlgRelOrdered.Triple,
    ``VCVio.ProgramLogic.RelTriple]

/-- The heads of a relational weakest precondition with three explicit trailing arguments.
`VCVio.ProgramLogic.rwp` has five, and `relWpBodyParts?` treats it apart. -/
private def relWpHeadNames : Array Name :=
  #[``OracleComp.ProgramLogic.Relational.RelWP,
    ``MAlgRelOrdered.RelWP,
    ``MAlgRelOrdered.rwp]

/-- Preprocessed-body variant of `relTripleGoalParts?` that also matches the
unfolded `MAlgRelOrdered.Triple` head and `VCVio.ProgramLogic.RelTriple`.
The folded `RelTriple` has three explicit trailing args `(oa, ob, post)`;
the unfolded `MAlgRelOrdered.Triple` has four `(pre, oa, ob, post)`;
`VCVio.ProgramLogic.RelTriple` has six `(pre, oa, ob, post, epost₁, epost₂)`.
Returns `(oa, ob, post)` in all cases. -/
private def relTripleBodyParts? (body : Expr) : Option (Expr × Expr × Expr) := do
  let body := body.consumeMData
  let fn := body.getAppFn
  if fn.isConstOf ``OracleComp.ProgramLogic.Relational.RelTriple then
    let #[oa, ob, post] ← trailingArgs? body 3 | none
    some (oa, ob, post)
  else if fn.isConstOf ``MAlgRelOrdered.Triple then
    let #[_pre, oa, ob, post] ← trailingArgs? body 4 | none
    some (oa, ob, post)
  else if fn.isConstOf ``VCVio.ProgramLogic.RelTriple then
    let #[_pre, oa, ob, post, _epost₁, _epost₂] ← trailingArgs? body 6 | none
    some (oa, ob, post)
  else
    none

/-- Preprocessed-body variant of `relWPGoalParts?` that also matches the
unfolded `MAlgRelOrdered.rwp` head. Returns `(oa, ob, post)`. -/
private def relWpBodyParts? (body : Expr) : Option (Expr × Expr × Expr) := do
  let body := body.consumeMData
  let fn := body.getAppFn
  if fn.isConstOf ``VCVio.ProgramLogic.rwp then
    let #[oa, ob, post, _epost₁, _epost₂] ← trailingArgs? body 5 | none
    some (oa, ob, post)
  else if relWpHeadNames.any fn.isConstOf then
    let #[oa, ob, post] ← trailingArgs? body 3 | none
    some (oa, ob, post)
  else
    none

/-- Preprocessed-body variant of a raw relational WP goal under `≤` / `⊑`.
Returns `(pre, oa, ob, post)`. -/
private def rawRelWpBodyParts? (body : Expr) : Option (Expr × Expr × Expr × Expr) := do
  let body := body.consumeMData
  unless body.isAppOfArity ``LE.le 4 || body.isAppOfArity ``Lean.Order.PartialOrder.rel 4 do
    none
  let pre := body.getArg! 2
  let rhs := body.getArg! 3
  let (oa, ob, post) ← relWpBodyParts? rhs
  some (pre, oa, ob, post)

/-- Selector fed to `Sym.mkPatternFromDeclWithKey`. Given the preprocessed body
of a `@[vcspec]` theorem, returns the left computation to use as the pattern key, together
with the normalized spec description and the right-hand head constant used as a secondary
filter.

Handles both the folded (`RelTriple`, `RelWP`) and unfolded (`MAlgRelOrdered.Triple`,
`MAlgRelOrdered.rwp`) heads because `Sym.preprocessType` aggressively unfolds
the abbreviations in the source theorem before we see the body. -/
private def selectVCSpecKey (body : Expr) : MetaM (Expr × NormalizedVCSpec × Option Name) := do
  let body := body.consumeMData
  if let some (oa, ob, _post) := relTripleBodyParts? body then
    return ← mkKey .relTriple oa ob
  if let some (oa, ob, _post) := relWpBodyParts? body then
    return ← mkKey .relWP oa ob
  if let some (_pre, oa, ob, _post) := rawRelWpBodyParts? body then
    return ← mkKey .relWP oa ob
  throwError
    m!"@[vcspec] expects a theorem whose target is a relational `RelTriple` or a raw `RelWP` \
    bound; got:{indentExpr body}\n\
    Tag a unary triple with core's `@[spec]`, which `vcgen`, `vcstep` and `pvcgen` use."
where
  mkKey (kind : VCSpecKind) (oa ob : Expr) : MetaM (Expr × NormalizedVCSpec × Option Name) := do
    let oa' ← whnfReducible (← instantiateMVars oa)
    let ob' ← whnfReducible (← instantiateMVars ob)
    unless (headConstName? oa').isSome do
      throwError
        m!"@[vcspec] only supports relational left computations with a constant head symbol, got:\
        {indentExpr oa'}"
    let some rightHead := headConstName? ob'
      | throwError m!"@[vcspec] only supports relational right computations with a constant head \
          symbol, got:{indentExpr ob'}"
    return (oa, { kind, compPattern := classifyRelationalCompPattern oa ob }, some rightHead)

/-- Build a registry entry for `decl` from its type by extracting the indexed
sub-expression and producing a `Sym.Pattern` for discrimination-tree indexing. -/
private def buildVCSpecEntry (decl : Name) (priority : Nat) : MetaM VCSpecEntry := do
  let (pattern, extras) ←
    Lean.Meta.Sym.mkPatternFromDeclWithKey decl selectVCSpecKey
  let (spec, rightHead?) := extras
  return { proof := .global decl, spec, pattern, rightHead?, priority }

initialize registerBuiltinAttribute {
  name := `vcspec
  descr := "Register a relational program-logic theorem for rvcstep/rvcgen lookup."
  applicationTime := AttributeApplicationTime.afterCompilation
  add := fun decl stx kind => MetaM.run' do
    let prio ← getAttrParamOptPrio stx[1]
    let entry ← buildVCSpecEntry decl prio
    vcSpecRegistry.add entry kind
}

private def headOfWhnf (e : Expr) : MetaM (Option Name) := do
  let e ← whnfReducible (← instantiateMVars e)
  return headConstName? e

/-- Relational `@[vcspec]` entries whose `oa` pattern matches the left computation `oa`
and whose `rightHead?` equals the head constant of the right computation `ob`, queried
from the `relational` discrimination tree after reducing `oa` with reducible `whnf`. -/
def getRegisteredRelationalVCSpecEntries (oa ob : Expr) : MetaM (Array VCSpecEntry) := do
  let oa ← symMatchKey (← whnfReducible (← instantiateMVars oa))
  let some rightHead ← headOfWhnf ob | return #[]
  let registry := vcSpecRegistry.getState (← getEnv)
  let candidates := Lean.Meta.Sym.getMatch (← getMCtx) registry.relational oa
  return candidates.filter fun entry =>
    match entry.rightHead? with
    | some h => h == rightHead
    | none => false

/-- Declaration names of the relational `@[vcspec]` entries matching `(oa, ob)`; the
`declName?` projection of `getRegisteredRelationalVCSpecEntries`, dropping entries
backed by a local hypothesis or raw proof. -/
def getRegisteredRelationalVCSpecTheorems (oa ob : Expr) : MetaM (Array Name) := do
  return (← getRegisteredRelationalVCSpecEntries oa ob).filterMap (·.declName?)

/-- All registered `@[vcspec]` entries of the given `kind`, taken in registration order
from the registry's insertion-ordered `all` array. -/
def getVCSpecEntriesOfKind (kind : VCSpecKind) : CoreM (Array VCSpecEntry) := do
  let registry := vcSpecRegistry.getState (← getEnv)
  return registry.all.filter (·.kind == kind)

/-- Declaration names of all registered `@[vcspec]` entries of the given `kind`; the
`declName?` projection of `getVCSpecEntriesOfKind`, dropping entries backed by a local
hypothesis or raw proof. -/
def getVCSpecTheoremsOfKind (kind : VCSpecKind) : CoreM (Array Name) := do
  return (← getVCSpecEntriesOfKind kind).filterMap (·.declName?)

end OracleComp.ProgramLogic
