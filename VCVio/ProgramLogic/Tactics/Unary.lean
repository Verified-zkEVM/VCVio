/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public meta import VCVio.ProgramLogic.Tactics.Unary.Internals
public meta import VCVio.ProgramLogic.Tactics.Unary.Pvcgen

/-!
# Unary VC Tactics

This file defines the tactics for unary program-logic goals, which are about one `OracleComp`
computation `oa`: quantitative triples `Triple pre oa post`, raw `wp` goals such as
`pre ≤ wp oa post`, and probability goals such as `Pr{let x ← oa}[p x] = 1`,
`r ≤ Pr{let x ← oa}[p x]` and `Pr{…}[…] = Pr{…}[…]`. `vcstep` takes one step on the main goal.
`pvcgen` (`VCVio.ProgramLogic.Tactics.Unary.Pvcgen`) closes a goal through core `vcgen` or the
exact `wp` equations.

## Tactics

* `vcstep`: one step on the main goal. It splits binds, conditionals and `match`, applies loop
  rules with invariants from the context, rewrites with `wp` rules, lowers probability goals to
  `Triple` or `wp` form, and tries bind swaps and bind congruence on probability equalities.
  Variants: `vcstep using cut` (bind cut), `vcstep with thm` (explicit theorem), `vcstep inv I`
  (loop invariant), and on probability equalities `vcstep rw`, `vcstep rw under n`,
  `vcstep rw normalize`, `vcstep rw congr` and `vcstep rw congr'`. Most forms accept
  `as ⟨x, hx, …⟩` to name what the step introduces.
* `vcstep?`: one step chosen by the planner, with a suggested `vcstep …` call that replays it.
* `exp_norm`: normalizes expectation and indicator arithmetic with one `simp only` call.
* `by_hoare`: rewrites event probabilities `Pr{let x ← oa}[p x]` as `wp oa (fun x => 𝟙⟦p x⟧)`.

Tag a unary `Triple` or raw `wp` theorem with `@[vcspec]` to make it available to `vcstep` and
`vcstep?`.
-/
public meta section

open Lean Elab Tactic Meta

namespace OracleComp.ProgramLogic

/-! ## Unary VC tactics -/

private def binderIdentsToNames (ids : Syntax.TSepArray `Lean.binderIdent ",") : Array Name :=
  ids.getElems.map fun
    | `(binderIdent| $name:ident) => name.getId
    | _ => Name.anonymous

private def runVCGenStepWithNames (names : Array Name) : TacticM Bool := do
  let target ← instantiateMVars (← getMainTarget)
  if target.isForall then
    return (← introMainGoalNames names)
  if isProbEqGoal target then
    if names.size ≥ 2 then
      if ← TacticInternals.Unary.runProbEqCongrWithNames names then
        return true
    if names.size = 1 then
      if ← TacticInternals.Unary.runProbEqCongrNoSupportWithNames names then
        return true
  if ← TacticInternals.Unary.runVCGenStep then
    introAllGoalsNames names
    renameInaccessibleNames names
    return true
  return false

private def runVCGenStepWithTheoremNames
    (thm : TSyntax `term) (names : Array Name) : TacticM Bool := do
  if ← TacticInternals.Unary.runVCGenStepWithTheorem thm then
    introAllGoalsNames names
    renameInaccessibleNames names
    return true
  return false

private def logPlannerNotes (steps : Array PlannedStep) : TacticM Unit := do
  let mut emitted : Array String := #[]
  for step in steps do
    for note in step.notes do
      unless note = "continuing in raw `wp` mode" do
        continue
      unless emitted.contains note do
        emitted := emitted.push note
        logInfo m!"Planner note: {note}"

/-- `vcstep` applies one program-logic step to the main goal: a `Triple`, a raw `wp` goal, or a
probability goal. On a goal that starts with `∀` or `→` it introduces one binder.

On a `Triple` goal it splits a bind with `triple_bind` and tries to close the first triple with
hypotheses in the local context, falling back to a cut from the support of the first computation
and to the backward rule `triple_bind_wp`. It splits `if` and `dite` into branch goals,
case-splits `match`, applies the loop rule for `replicate`, `List.foldlM` or `List.mapM` with an
invariant found in the local context, and otherwise unfolds the triple and rewrites with a `wp`
rule, including the rules for `simulateQ` and `simulateQ ... run'`. If none of these steps
applies, it tries the `@[vcspec]` rules whose computation head matches the goal, and then the
other `@[vcspec]` rules of the same kind (`Triple` or raw `wp`), at most 8 from each group.
On a relational goal it takes the step of `rvcstep`.

`Pr{…}[…] = 1` goals and lower bounds such as `r ≤ Pr{let x ← oa}[p x]` become `Triple` goals.
On an equality of event probabilities or output measures, such as `Pr{…}[…] = Pr{…}[…]` or
`𝒟[oa] = 𝒟[ob]`, it tries a bind swap (`OracleComp.prEvent_bind_bind_swap`,
`OracleComp.evalDist_bind_bind_swap`), bind congruence on the support of the shared first
computation (`OracleComp.prEvent_bind_congr_of_support`,
`OracleComp.evalDist_bind_congr_of_support`), and short combinations of the two. If none
applies, it turns `Pr{let x ← oa}[p x] = Pr{let x ← ob}[p x]` into the relational goal
`⟪oa ~ ob | EqRel α⟫` (`OracleComp.ProgramLogic.Relational.prEvent_eq_of_relTriple_eqRel`).
Other `Pr{…}[…]` goals are rewritten to raw `wp` form, and stepping continues when a `wp` rule
applies.

Variants:
- `vcstep using cut` splits the bind of a `Triple` goal with the intermediate postcondition `cut`.
- `vcstep with thm` applies the theorem or hypothesis `thm`, directly or, on a `Triple` goal,
  after weakening the postcondition with `triple_conseq`.
- `vcstep inv I` applies the loop rule with the invariant `I`. The goal must be a `Triple` about
  `replicate`, `List.foldlM` or `List.mapM`. It leaves the goals of the rule: the precondition is
  at most the invariant, the invariant is at most the postcondition, and each iteration keeps
  the invariant.
- `vcstep rw` rewrites one bind swap at the top of a probability equality, without closing it.
- `vcstep rw under n` rewrites one bind swap under the first `n` binds of one side.
- `vcstep rw normalize` searches a bounded set of sequences of swaps and congruence steps, and
  succeeds only when one of them closes the goal.
- `vcstep rw congr` splits off one shared first computation `mx` and introduces its value `x`
  and the hypothesis `hx : x ∈ support mx`. `vcstep rw congr'` does the same but leaves the
  support hypothesis unnamed.
- `as ⟨x, hx, …⟩` names the variables and hypotheses that the step introduces. It follows
  `vcstep`, `vcstep rw`, `vcstep rw under n`, `vcstep rw congr` or `vcstep rw congr'`, and comes
  before a term argument: `vcstep as ⟨x, hx⟩ using cut`, `vcstep as ⟨x⟩ with thm`,
  `vcstep as ⟨x⟩ inv I`. With `rw congr` the names come in pairs and with `rw congr'` one at a
  time; each group splits off one more shared bind.
- `vcstep?` chooses one step with the planner, which also tries local hypotheses as cuts or
  invariants, the `@[vcspec]` rules and a deeper search on probability equalities. It runs the
  step and suggests the `vcstep …` call, or short sequence of calls, that replays it.

Tag a unary `Triple` or raw `wp` theorem with `@[vcspec]` to make it available to this lookup. -/
syntax "vcstep" ("using" term)? : tactic
@[inherit_doc tacticVcstepUsing_, tactic_alt tacticVcstepUsing_]
syntax "vcstep" "with" term : tactic
@[inherit_doc tacticVcstepUsing_, tactic_alt tacticVcstepUsing_]
syntax "vcstep" &"as" "⟨" binderIdent,* "⟩" : tactic
@[inherit_doc tacticVcstepUsing_, tactic_alt tacticVcstepUsing_]
syntax "vcstep" &"as" "⟨" binderIdent,* "⟩" "using" term : tactic
@[inherit_doc tacticVcstepUsing_, tactic_alt tacticVcstepUsing_]
syntax "vcstep" &"as" "⟨" binderIdent,* "⟩" "with" term : tactic
@[inherit_doc tacticVcstepUsing_, tactic_alt tacticVcstepUsing_]
syntax "vcstep?" : tactic

elab_rules : tactic
  | `(tactic| vcstep as ⟨ $ids,* ⟩) => do
      let names := binderIdentsToNames ids
      if ← runVCGenStepWithNames names then return
      TacticInternals.Unary.throwVCGenStepError
  | `(tactic| vcstep as ⟨ $ids,* ⟩ using $cut) => do
      let names := binderIdentsToNames ids
      if ← TacticInternals.Unary.runHoareStepRuleUsing cut then
        introAllGoalsNames names
        renameInaccessibleNames names
        return
      TacticInternals.Unary.throwVCGenStepError
  | `(tactic| vcstep as ⟨ $ids,* ⟩ with $thm) => do
      let names := binderIdentsToNames ids
      if ← runVCGenStepWithTheoremNames thm names then return
      TacticInternals.Unary.throwVCGenStepError
  | `(tactic| vcstep) => do
      if ← TacticInternals.Unary.runVCGenStep then return
      TacticInternals.Unary.throwVCGenStepError
  | `(tactic| vcstep using $cut) => do
      if ← TacticInternals.Unary.runHoareStepRuleUsing cut then return
      TacticInternals.Unary.throwVCGenStepError
  | `(tactic| vcstep with $thm) => do
      if ← TacticInternals.Unary.runVCGenStepWithTheorem thm then return
      TacticInternals.Unary.throwVCGenStepError
  | `(tactic| vcstep?) => do
      let some step ← TacticInternals.Unary.runVCGenPlannedStep?
        | TacticInternals.Unary.throwVCGenStepError
      addTryThisTextSuggestion (← getRef) step.replayText
      logPlannerNotes #[step]

@[inherit_doc tacticVcstepUsing_, tactic_alt tacticVcstepUsing_]
syntax "vcstep" &"rw" : tactic
@[inherit_doc tacticVcstepUsing_, tactic_alt tacticVcstepUsing_]
syntax "vcstep" &"rw" &"under" num : tactic
@[inherit_doc tacticVcstepUsing_, tactic_alt tacticVcstepUsing_]
syntax "vcstep" &"rw" &"normalize" : tactic
@[inherit_doc tacticVcstepUsing_, tactic_alt tacticVcstepUsing_]
syntax "vcstep" &"rw" &"congr" : tactic
@[inherit_doc tacticVcstepUsing_, tactic_alt tacticVcstepUsing_]
syntax "vcstep" &"rw" &"congr'" : tactic
@[inherit_doc tacticVcstepUsing_, tactic_alt tacticVcstepUsing_]
syntax "vcstep" &"rw" &"as" "⟨" binderIdent,* "⟩" : tactic
@[inherit_doc tacticVcstepUsing_, tactic_alt tacticVcstepUsing_]
syntax "vcstep" &"rw" &"under" num &"as" "⟨" binderIdent,* "⟩" : tactic
@[inherit_doc tacticVcstepUsing_, tactic_alt tacticVcstepUsing_]
syntax "vcstep" &"rw" &"congr" &"as" "⟨" binderIdent,* "⟩" : tactic
@[inherit_doc tacticVcstepUsing_, tactic_alt tacticVcstepUsing_]
syntax "vcstep" &"rw" &"congr'" &"as" "⟨" binderIdent,* "⟩" : tactic

elab_rules : tactic
  | `(tactic| vcstep rw as ⟨ $ids,* ⟩) => do
      let names := binderIdentsToNames ids
      if ← TacticInternals.Unary.runProbEqAction .rewrite then
        introAllGoalsNames names
        renameInaccessibleNames names
        return
      TacticInternals.Unary.throwVCGenStepRwError 0
  | `(tactic| vcstep rw under $n:num as ⟨ $ids,* ⟩) => do
      let depth := n.getNat
      let names := binderIdentsToNames ids
      if ← TacticInternals.Unary.runProbEqAction (.rewriteUnder depth) then
        introAllGoalsNames names
        renameInaccessibleNames names
        return
      TacticInternals.Unary.throwVCGenStepRwError depth
  | `(tactic| vcstep rw congr as ⟨ $ids,* ⟩) => do
      let names := binderIdentsToNames ids
      if ← TacticInternals.Unary.runProbEqCongrChainWithNames true names then return
      TacticInternals.Unary.throwVCGenStepRwCongrError true
  | `(tactic| vcstep rw congr' as ⟨ $ids,* ⟩) => do
      let names := binderIdentsToNames ids
      if ← TacticInternals.Unary.runProbEqCongrChainWithNames false names then return
      TacticInternals.Unary.throwVCGenStepRwCongrError false
  | `(tactic| vcstep rw) => do
      if ← TacticInternals.Unary.runProbEqAction .rewrite then return
      TacticInternals.Unary.throwVCGenStepRwError 0
  | `(tactic| vcstep rw under $n:num) => do
      let depth := n.getNat
      if ← TacticInternals.Unary.runProbEqAction (.rewriteUnder depth) then return
      TacticInternals.Unary.throwVCGenStepRwError depth
  | `(tactic| vcstep rw normalize) => do
      if ← TacticInternals.Unary.runProbEqNormalize then return
      TacticInternals.Unary.throwVCGenStepRwNormalizeError
  | `(tactic| vcstep rw congr) => do
      if ← TacticInternals.Unary.runProbEqAction .congr then return
      TacticInternals.Unary.throwVCGenStepRwCongrError true
  | `(tactic| vcstep rw congr') => do
      if ← TacticInternals.Unary.runProbEqAction .congrNoSupport then return
      TacticInternals.Unary.throwVCGenStepRwCongrError false

@[inherit_doc tacticVcstepUsing_, tactic_alt tacticVcstepUsing_]
syntax "vcstep" &"inv" term : tactic
@[inherit_doc tacticVcstepUsing_, tactic_alt tacticVcstepUsing_]
syntax "vcstep" &"as" "⟨" binderIdent,* "⟩" &"inv" term : tactic

elab_rules : tactic
  | `(tactic| vcstep as ⟨ $ids,* ⟩ inv $inv) => do
      let names := binderIdentsToNames ids
      if ← TacticInternals.Unary.runLoopInvExplicit inv then
        introAllGoalsNames names
        renameInaccessibleNames names
        return
      throwError
        "vcstep inv: expected a `Triple` goal about `replicate`, `List.foldlM`, \
        or `List.mapM`."
  | `(tactic| vcstep inv $inv) => do
      if ← TacticInternals.Unary.runLoopInvExplicit inv then return
      throwError
        "vcstep inv: expected a `Triple` goal about `replicate`, `List.foldlM`, \
        or `List.mapM`."

/-- `exp_norm` normalizes expectation and indicator arithmetic in the goal with one `simp only`
call. It splits `wp` over sums and constant factors (`wp_add`, `wp_mul_const`), simplifies and
unfolds indicators (`propInd_true`, `propInd_false`, `propInd_and`, `propInd_not` and the
definition of `propInd`), steps through `pure`, bind, `map`, `if` and `dite` with the `wp`
rules, simplifies `if` and arithmetic with `0` and `1`, and uses the `game_rule` simp set. It
also rewrites `wp oa post` to the sum `∑' x, Pr{let y ← oa}[y = x] * post x` (`wp_eq_tsum`)
when every oracle has a finite answer type. It fails when no rule applies. -/
macro (name := expNorm) "exp_norm" : tactic =>
  `(tactic| simp only [
    OracleComp.ProgramLogic.propInd_true, OracleComp.ProgramLogic.propInd_false,
    OracleComp.ProgramLogic.propInd_and, OracleComp.ProgramLogic.propInd_eq_ite,
    OracleComp.ProgramLogic.propInd_not, OracleComp.ProgramLogic.propInd_le_one,
    OracleComp.ProgramLogic.propInd,
    OracleComp.ProgramLogic.wp_add, OracleComp.ProgramLogic.wp_mul_const,
    OracleComp.ProgramLogic.wp_const, OracleComp.ProgramLogic.wp_eq_tsum,
    OracleComp.ProgramLogic.wp_pure, OracleComp.ProgramLogic.wp_bind,
    OracleComp.ProgramLogic.wp_map, OracleComp.ProgramLogic.wp_ite,
    OracleComp.ProgramLogic.wp_dite,
    ite_true, ite_false, ite_true, ite_false, dite_true, dite_false,
    one_mul, mul_one, zero_mul, mul_zero, zero_add, add_zero,
    game_rule])

/-- `by_hoare` rewrites each event probability `Pr{let x ← oa}[p x]` in the goal as the
expectation `wp oa (fun x => 𝟙⟦p x⟧)` (`prEvent_eq_wp_propInd`). It also splits the
probability of an `if` or `dite` computation into the probabilities of its branches, and it
folds `if P then 1 else 0` back into `𝟙⟦P⟧`. Continue with `wp` rules, `exp_norm` or `vcstep`. -/
macro (name := byHoare) "by_hoare" : tactic =>
  `(tactic|
    simp only [prEvent_ite, prEvent_dite, evalDist_ite_apply, evalDist_dite_apply,
      OracleComp.ProgramLogic.prEvent_eq_wp_propInd,
      ← OracleComp.ProgramLogic.propInd_eq_ite])

end OracleComp.ProgramLogic
