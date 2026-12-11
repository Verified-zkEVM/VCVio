/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public meta import VCVio.ProgramLogic.Tactics.Common.Suggestions
public meta import VCVio.ProgramLogic.Tactics.Unary.ProbEq
public meta import VCVio.ProgramLogic.Tactics.Unary.Pvcgen

/-!
# Unary VC Tactics

This file defines the tactics for unary program-logic goals, which are about one `OracleComp`
computation `oa`: quantitative triples `⦃pre⦄ oa ⦃post⦄`, bounds `pre ≤ wp oa post`, and
probability goals such as `Pr{let x ← oa}[p x] = 1`, `r ≤ Pr{let x ← oa}[p x]` and
`Pr{…}[…] = Pr{…}[…]`. `vcstep` takes one step on the main goal. `pvcgen`
(`VCVio.ProgramLogic.Tactics.Unary.Pvcgen`) closes a goal through core `vcgen` or the exact `wp`
equations.

## Tactics

* `vcstep`: one step on the main goal. On a triple, or a bound `pre ≤ wp oa post`, it is one step
  of core `vcgen` under the lower reading (`open scoped OracleComp.Lower`): one `@[spec]` rule
  applied to the head of the program. It lowers probability-one goals and lower bounds on events
  to triples, and takes bind swaps and bind congruence on probability equalities.
  Variants: `vcstep with thm` (an explicit specification), `vcstep using cut` (a bind with an
  intermediate postcondition), `vcstep inv I` (a loop invariant), and on probability equalities
  `vcstep rw`, `vcstep rw under n`, `vcstep rw normalize`, `vcstep rw congr` and
  `vcstep rw congr'`.
* `vcstep?`: one step on a probability equality chosen by the planner, with a suggested
  `vcstep …` call that replays it.
* `exp_norm`: normalizes expectation and indicator arithmetic with one `simp only` call.
* `by_hoare`: rewrites event probabilities `Pr{let x ← oa}[p x]` as `wp oa (fun x => 𝟙⟦p x⟧)`.

Specifications for `vcstep` are core's `@[spec]` rules: tag a unary triple with `@[spec]` to make
it available to `vcstep`, core `vcgen` and `pvcgen`.
-/
public meta section

open Lean Elab Tactic Meta

namespace OracleComp.ProgramLogic

namespace TacticInternals
namespace Unary

/-- Close a verification condition of one core step that holds by reflexivity, such as
`post x ≤ post x` or `∀ a, Q a ≤ Q a`, after removing core's binder-name hints and writing the
order `⊑` of core's assertions as `≤`. -/
def closeReflexiveGoal : TacticM Unit := do
  discard <| tryEvalTacticSyntax (← `(tactic| simp only [binderNameHint]))
  discard <| tryEvalTacticSyntax (← `(tactic| simp only [Lean.Order.rel_eq_le]))
  discard <| tryEvalTacticSyntax (← `(tactic|
    (intros; first | exact le_rfl | exact Lean.Order.PartialOrder.rel_refl)))

/-- Run `step` on the main goal alone, then close the reflexive goals it leaves. The other goals
keep their place after the goals of the step. -/
def runOnMainGoal (step : TacticM Unit) : TacticM Unit := do
  let goal :: rest ← getGoals | throwError "no goals to be proved"
  setGoals [goal]
  step
  let mut left : Array MVarId := #[]
  for g in ← getGoals do
    setGoals [g]
    closeReflexiveGoal
    left := left ++ (← getGoals)
  setGoals (left.toList ++ rest)

/-- Put the main goal into a form that core `vcgen` reads: introduce its leading binders, and
state a bound `pre ≤ wp oa post` as a triple. -/
def introAndTriple : TacticM Unit := do
  let goal ← getMainGoal
  let n ← getIntrosSize <$> instantiateMVars (← goal.getType)
  if n > 0 then
    let (_, goal) ← goal.introNP n
    replaceMainGoal [goal]
  discard <| tryEvalTacticSyntax (← `(tactic|
    refine OracleComp.ProgramLogic.triple_toLE ?_))

/-- One step of core `vcgen` under the lower reading, with the specification `thm?` and the loop
invariant `inv?` when they are given. -/
def coreStep (thm? : Option Term) (inv? : Option Term) : TacticM (TSyntax `tactic) := do
  let vc ← match thm?, inv? with
    | none, none => `(tactic| vcgen (stepLimit := some 1))
    | some t, none => `(tactic| vcgen (stepLimit := some 1) [$t:term])
    | none, some i => `(tactic| vcgen (stepLimit := some 1) invariants · $i)
    | some t, some i => `(tactic| vcgen (stepLimit := some 1) [$t:term] invariants · $i)
  `(tactic| (open scoped OracleComp.Lower in set_option experimental.vcgen true in $vc:tactic))

/-- Take one step of core `vcgen` on the main goal, failing with `name` and a hint when no
specification applies to the head of the program. -/
def runCoreStep (name : String) (thm? : Option Term) (inv? : Option Term) : TacticM Unit :=
  withMainContext do
    let target ← instantiateMVars (← getMainTarget)
    let stx ← coreStep thm? inv?
    try
      runOnMainGoal do
        introAndTriple
        evalTactic stx
    catch e =>
      let hint :=
        if hasProbGoal target then
          m!"\nOn this probability goal, `by_hoare` writes events as expectations and \
            `pvcgen` evaluates them."
        else
          m!"\nPass a specification with `vcstep with thm`, or tag one with `@[spec]`."
      throwError "{name}: {e.toMessageData}{hint}"

/-- Report a probability equality that no swap or congruence step changes. -/
def throwProbEqStepError : TacticM Unit := withMainContext do
  throwError
    "vcstep: found a probability equality but no swap or congruence rule applied.\n\
    Goal:{indentExpr (← instantiateMVars (← getMainTarget))}\n\
    Try `vcstep rw`, `vcstep rw under 1`, `vcstep rw congr`, `vcstep rw congr'`, `vcstep?`, \
    or manual rewriting with `OracleComp.evalDist_bind_bind_swap`."

/-- One `vcstep` on the main goal: a probability step when the goal is a probability equality,
an event of probability one or a lower bound on an event, and otherwise one core step. -/
def runStep : TacticM Unit := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  if hasProbGoal target then
    if isProbEqGoal target then
      if ← tryProbEqGoal then return
      throwProbEqStepError
    if ← lowerProbGoal then return
  runCoreStep "vcstep" none none

end Unary
end TacticInternals

/-! ## Unary VC tactics -/

private def binderIdentsToNames (ids : Syntax.TSepArray `Lean.binderIdent ",") : Array Name :=
  ids.getElems.map fun
    | `(binderIdent| $name:ident) => name.getId
    | _ => Name.anonymous

/-- `vcstep` applies one program-logic step to the main goal.

On a triple `⦃pre⦄ oa ⦃post⦄`, or a bound `pre ≤ wp oa post`, it takes one step of core `vcgen`
under the lower reading (`open scoped OracleComp.Lower`): it applies one `@[spec]` rule to the
head of the program, such as the rule for a bind, a conditional, a `match`, a transformer
primitive, a query, a uniform draw or `replicate (n + 1)`. It first introduces the leading
binders of the goal. Verification conditions that hold by reflexivity are closed, and the others
are left with `≤` for the order of the assertions. It fails when no rule applies to the head of
the program. Open a scope to add its rules, as in
`open scoped OracleComp.Lower.Pointwise in vcstep`.

`Pr{…}[…] = 1` goals and lower bounds such as `r ≤ Pr{let x ← oa}[p x]` become triples with the
indicator of the event as postcondition. On an equality of event probabilities or output
measures, such as `Pr{…}[…] = Pr{…}[…]` or `𝒟[oa] = 𝒟[ob]`, it tries a bind swap
(`OracleComp.prEvent_bind_bind_swap`, `OracleComp.evalDist_bind_bind_swap`), bind congruence on
the support of the shared first computation (`OracleComp.prEvent_bind_congr_of_support`,
`OracleComp.evalDist_bind_congr_of_support`), and short combinations of the two. If none
applies, it turns `Pr{let x ← oa}[p x] = Pr{let x ← ob}[p x]` into the relational goal
`⟪oa ~ ob | EqRel α⟫` (`OracleComp.ProgramLogic.Relational.prEvent_eq_of_relTriple_eqRel`).

Variants:
- `vcstep with thm` takes the step with the specification `thm`, a theorem or hypothesis.
- `vcstep using cut` splits a bind `oa >>= f` with the intermediate postcondition `cut`
  (`Std.WP.Triple.bind`), leaving `⦃pre⦄ oa ⦃cut⦄` and `∀ x, ⦃cut x⦄ f x ⦃post⦄`.
- `vcstep inv I` takes the step with the loop invariant `I`, in the form of core's loop rules,
  for a loop such as `List.foldlM` or `List.mapM`.
- `vcstep rw` rewrites one bind swap at the top of a probability equality, without closing it.
- `vcstep rw under n` rewrites one bind swap under the first `n` binds of one side.
- `vcstep rw normalize` searches a bounded set of sequences of swaps and congruence steps, and
  succeeds only when one of them closes the goal.
- `vcstep rw congr` splits off one shared first computation `mx` and introduces its value `x`
  and the hypothesis `hx : x ∈ support mx`. `vcstep rw congr'` does the same but leaves the
  support hypothesis unnamed.
- `as ⟨x, hx, …⟩`, after `vcstep rw`, `vcstep rw under n`, `vcstep rw congr` or
  `vcstep rw congr'`, names the variables and hypotheses that the step introduces. With
  `rw congr` the names come in pairs and with `rw congr'` one at a time; each group splits off
  one more shared bind.
- `vcstep?` chooses one step on a probability equality with the planner, which searches deeper
  sequences of swaps and congruence steps. It runs the step and suggests the `vcstep …` call, or
  short sequence of calls, that replays it. -/
syntax "vcstep" : tactic
@[inherit_doc tacticVcstep, tactic_alt tacticVcstep]
syntax "vcstep" "with" term : tactic
@[inherit_doc tacticVcstep, tactic_alt tacticVcstep]
syntax "vcstep" "using" term : tactic
@[inherit_doc tacticVcstep, tactic_alt tacticVcstep]
syntax "vcstep" &"inv" term : tactic
@[inherit_doc tacticVcstep, tactic_alt tacticVcstep]
syntax "vcstep?" : tactic

elab_rules : tactic
  | `(tactic| vcstep) => TacticInternals.Unary.runStep
  | `(tactic| vcstep with $thm) => TacticInternals.Unary.runCoreStep "vcstep with" thm none
  | `(tactic| vcstep inv $inv) => TacticInternals.Unary.runCoreStep "vcstep inv" none inv
  | `(tactic| vcstep using $cut) => withMainContext do
      TacticInternals.Unary.introAndTriple
      let split ← `(tactic| refine Std.WP.Triple.bind _ _ $cut ?_ ?_)
      unless ← tryEvalTacticSyntax split <||>
          tryEvalTacticSyntax (← `(tactic| open scoped OracleComp.Lower in $split:tactic)) do
        throwError
          "vcstep using: expected a triple about a bind `oa >>= f`; got:\
          {indentExpr (← instantiateMVars (← getMainTarget))}"
  | `(tactic| vcstep?) => do
      let some replay ← TacticInternals.Unary.runProbEqPlannedStep?
        | throwError
            "vcstep?: expected a probability equality where a swap or congruence step applies; \
            got:{indentExpr (← instantiateMVars (← getMainTarget))}"
      addTryThisTextSuggestion (← getRef) replay

@[inherit_doc tacticVcstep, tactic_alt tacticVcstep]
syntax "vcstep" &"rw" : tactic
@[inherit_doc tacticVcstep, tactic_alt tacticVcstep]
syntax "vcstep" &"rw" &"under" num : tactic
@[inherit_doc tacticVcstep, tactic_alt tacticVcstep]
syntax "vcstep" &"rw" &"normalize" : tactic
@[inherit_doc tacticVcstep, tactic_alt tacticVcstep]
syntax "vcstep" &"rw" &"congr" : tactic
@[inherit_doc tacticVcstep, tactic_alt tacticVcstep]
syntax "vcstep" &"rw" &"congr'" : tactic
@[inherit_doc tacticVcstep, tactic_alt tacticVcstep]
syntax "vcstep" &"rw" &"as" "⟨" binderIdent,* "⟩" : tactic
@[inherit_doc tacticVcstep, tactic_alt tacticVcstep]
syntax "vcstep" &"rw" &"under" num &"as" "⟨" binderIdent,* "⟩" : tactic
@[inherit_doc tacticVcstep, tactic_alt tacticVcstep]
syntax "vcstep" &"rw" &"congr" &"as" "⟨" binderIdent,* "⟩" : tactic
@[inherit_doc tacticVcstep, tactic_alt tacticVcstep]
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
