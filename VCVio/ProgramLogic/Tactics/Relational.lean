/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public meta import VCVio.ProgramLogic.Tactics.Common.Suggestions
public meta import VCVio.ProgramLogic.Tactics.Relational.Internals

/-!
# Relational VC Tactics

This file defines the tactics for relational program-logic goals, which relate two computations
`oa` and `ob`: couplings `⟪oa ~ ob | R⟫` (`OracleComp.ProgramLogic.Relational.RelTriple`),
`OracleComp.ProgramLogic.Relational.RelWP` goals, quantitative relational triples
`VCVio.ProgramLogic.RelTriple`, and equalities of distributions `oa =ᵈ ob` and
`𝒟[oa] = 𝒟[ob]`. `rvcstep` takes one step on the main goal and `rvcgen` steps every goal until
no step applies. The file also defines tactics that enter and leave relational reasoning, change
a postcondition, and chain game hops.

## Tactics

* `rvcstep`: one relational step. It turns a distribution equality into
  `⟪oa ~ ob | EqRel α⟫` and applies the structural rule for the shape of the two sides.
  Variants: `rvcstep using t` (cut relation, bijection, traversal input relation or simulation
  state relation), `rvcstep with thm`, `rvcstep left`, `rvcstep right`, `rvcstep sym`,
  `rvcstep upto R`, `rvcstep trans mid`, `rvcstep swap left` and `rvcstep swap right` (each
  optionally followed by `using R`), and `as ⟨…⟩` after `rvcstep`, also before `using t` or
  `with thm`.
* `rvcstep?`: one step chosen by the planner, with a suggested call that replays it.
* `rvcgen`: steps every goal, pass after pass, then closes the leaves it can. Variants:
  `rvcgen using t` and `rvcgen with thm` take the first step explicitly; `rvcgen using [t₁, …]`
  takes one step per hint and nothing more.
* `rvcgen!`: `rvcgen` followed by `rvcfinish`.
* `rvcgen?`: passes of planner-chosen steps, with a suggested replay script.
* `rvcfinish`: tries to close the remaining relational goals with leaf rules, registered
  `@[vcspec]` rules and postcondition weakening.
* `rel_conseq`, `rel_conseq with R`: splits a `RelTriple` goal into a triple with a new
  postcondition and the implication between the postconditions.
* `rel_inline`, `rel_inline foo …`: unfolds `foo …`, simplifies with `game_rule` and tries the
  leaf rules.
* `by_equiv`: turns `g₁ =ᵈ g₂` or `𝒟[g₁] = 𝒟[g₂]` into `⟪g₁ ~ g₂ | EqRel α⟫`.
* `rel_dist`: turns `⟪oa ~ ob | EqRel α⟫` into `oa =ᵈ ob`.
* `game_trans g₂`: splits `g₁ =ᵈ g₃` into `g₁ =ᵈ g₂` and `g₂ =ᵈ g₃`.
* `by_dist`, `by_dist ε`: bounds the advantage of a game by the advantage of another game plus
  their total variation distance.
* `by_upto bad`: the identical-until-bad bound for two `simulateQ` runs.

Tag a relational theorem with `@[vcspec]` to make it available to `rvcstep` and `rvcgen`.
-/

public meta section

open scoped OracleComp.Rel.Quantitative

open Lean Elab Tactic Meta

namespace OracleComp.ProgramLogic

private def binderIdentsToNames (ids : Syntax.TSepArray `Lean.binderIdent ",") : Array Name :=
  ids.getElems.map fun
    | `(binderIdent| $name:ident) => name.getId
    | _ => Name.anonymous

private def runRVCGenStepWithNames (names : Array Name) : TacticM Bool := do
  let target ← instantiateMVars (← getMainTarget)
  if target.isForall then
    return (← introMainGoalNames names)
  if ← TacticInternals.Relational.runRVCGenStep then
    introAllGoalsNames names
    renameInaccessibleNames names
    return true
  return false

private def runRVCGenStepWithTheoremNames
    (thm : TSyntax `term) (names : Array Name) : TacticM Bool := do
  if ← TacticInternals.Relational.runRVCGenStepWithTheorem thm then
    introAllGoalsNames names
    renameInaccessibleNames names
    return true
  return false

/-- `rvcstep` applies one relational step to the main goal. The goal is a coupling
`⟪oa ~ ob | R⟫` (`RelTriple`), a `RelWP` goal, a quantitative `VCVio.ProgramLogic.RelTriple`
goal, or an equality `oa =ᵈ ob` or `𝒟[oa] = 𝒟[ob]`, which it first turns into
`⟪oa ~ ob | EqRel α⟫`. On a goal that starts with `∀` or `→` it introduces one binder.

It closes immediate leaves, such as identical computations and two `pure` values, and
otherwise applies the structural rule for the shape of the two sides: synchronized conditionals,
`simulateQ`, `Functor.map`, `replicate`, `List.mapM` and `List.foldlM` traversals, bind
decomposition, or a coupling of two samples or two queries. It also applies the `@[vcspec]`
rules registered for the two computations. When exactly one local variable works as a `using`
hint, such as the relation in a coupling hypothesis or a function with a `Function.Bijective`
hypothesis, `rvcstep` uses it.

Variants:
- `rvcstep using t` supplies the argument that the shape of the goal needs:
  - a bind cut relation `t : α → β → Prop`;
  - a bijection `t : α → α` on two binds whose first steps are uniform samples or queries: the
    cut is `fun a b => b = t a`, `relTriple_uniformSample_bij` or `relTriple_query_bij` closes
    the sampling step, and the equality is substituted in the continuation;
  - a bijection `t : α → α` for the coupling of two samples or two queries;
  - the input relation of a `List.mapM` or `List.foldlM` traversal;
  - the state relation of a `simulateQ` run.
- `rvcstep with thm` applies the theorem or hypothesis `thm`, directly or after a consequence
  rule that weakens the postcondition.
- `rvcstep left` and `rvcstep right` split a bind on one side only, on raw
  `VCVio.ProgramLogic.rwp` goals and folded `VCVio.ProgramLogic.RelTriple` goals. No automatic
  step makes this split, because it fixes which steps of the two sides are coupled.
- `rvcstep sym` swaps the two sides of a `RelTriple` goal and the arguments of its
  postcondition (`relTriple_symm`).
- `rvcstep upto R` replaces the postcondition `R'` of a `RelTriple` goal by `R`, leaving
  `⟪oa ~ ob | R⟫` and the implication from `R` to `R'`. It is the same step as
  `rel_conseq with R`.
- `rvcstep trans mid` goes through the intermediate computation `mid`. It first tries the goals
  `⟪oa ~ mid | EqRel _⟫` and `⟪mid ~ ob | R⟫`, then `⟪oa ~ mid | R⟫` and `⟪mid ~ ob | EqRel _⟫`.
- `rvcstep swap left` and `rvcstep swap right` swap two adjacent independent binds on one side,
  by transitivity through an `EqRel` coupling. With `using R` they then split the aligned bind
  with the cut relation `R`.
- `as ⟨a, b, h⟩` names the variables and hypotheses that the step introduces. It follows
  `rvcstep` and comes before a term argument: `rvcstep as ⟨a, b, h⟩ using t`,
  `rvcstep as ⟨a, b, h⟩ with thm`.
- `rvcstep?` chooses one step with the planner, which compares the structural step, local
  `using` hints, registered rules and postcondition weakening. It runs the step and suggests the
  call that replays it. -/
syntax "rvcstep" ("using" term)? : tactic
@[inherit_doc tacticRvcstepUsing_, tactic_alt tacticRvcstepUsing_]
syntax "rvcstep" &"swap" &"left" "using" term : tactic
@[inherit_doc tacticRvcstepUsing_, tactic_alt tacticRvcstepUsing_]
syntax "rvcstep" &"swap" &"right" "using" term : tactic
@[inherit_doc tacticRvcstepUsing_, tactic_alt tacticRvcstepUsing_]
syntax "rvcstep" &"swap" &"left" : tactic
@[inherit_doc tacticRvcstepUsing_, tactic_alt tacticRvcstepUsing_]
syntax "rvcstep" &"swap" &"right" : tactic
@[inherit_doc tacticRvcstepUsing_, tactic_alt tacticRvcstepUsing_]
syntax "rvcstep" &"left" : tactic
@[inherit_doc tacticRvcstepUsing_, tactic_alt tacticRvcstepUsing_]
syntax "rvcstep" &"right" : tactic
@[inherit_doc tacticRvcstepUsing_, tactic_alt tacticRvcstepUsing_]
syntax "rvcstep" &"sym" : tactic
@[inherit_doc tacticRvcstepUsing_, tactic_alt tacticRvcstepUsing_]
syntax "rvcstep" &"upto" term : tactic
@[inherit_doc tacticRvcstepUsing_, tactic_alt tacticRvcstepUsing_]
syntax "rvcstep" &"trans" term : tactic
@[inherit_doc tacticRvcstepUsing_, tactic_alt tacticRvcstepUsing_]
syntax "rvcstep" "with" term : tactic
@[inherit_doc tacticRvcstepUsing_, tactic_alt tacticRvcstepUsing_]
syntax "rvcstep" &"as" "⟨" binderIdent,* "⟩" : tactic
@[inherit_doc tacticRvcstepUsing_, tactic_alt tacticRvcstepUsing_]
syntax "rvcstep" &"as" "⟨" binderIdent,* "⟩" "using" term : tactic
@[inherit_doc tacticRvcstepUsing_, tactic_alt tacticRvcstepUsing_]
syntax "rvcstep" &"as" "⟨" binderIdent,* "⟩" "with" term : tactic
@[inherit_doc tacticRvcstepUsing_, tactic_alt tacticRvcstepUsing_]
syntax "rvcstep?" : tactic

elab_rules : tactic
  | `(tactic| rvcstep as ⟨ $ids,* ⟩) => do
      let names := binderIdentsToNames ids
      if ← runRVCGenStepWithNames names then
        return
      TacticInternals.Relational.throwRVCGenStepError
  | `(tactic| rvcstep as ⟨ $ids,* ⟩ using $hint) => do
      let names := binderIdentsToNames ids
      if ← TacticInternals.Relational.runRVCGenStepUsingWithNames hint names then
        return
      TacticInternals.Relational.throwRVCGenStepUsingError hint
  | `(tactic| rvcstep as ⟨ $ids,* ⟩ with $thm) => do
      let names := binderIdentsToNames ids
      if ← runRVCGenStepWithTheoremNames thm names then
        return
      TacticInternals.Relational.throwRVCGenStepError
  | `(tactic| rvcstep swap left using $R) => do
      if ← TacticInternals.Relational.runRelSwapLeftRuleUsing R then
        return
      TacticInternals.Relational.throwRVCGenStepError
  | `(tactic| rvcstep swap right using $R) => do
      if ← TacticInternals.Relational.runRelSwapRightRuleUsing R then
        return
      TacticInternals.Relational.throwRVCGenStepError
  | `(tactic| rvcstep swap left) => do
      if ← TacticInternals.Relational.runRelSwapLeftRule then
        return
      TacticInternals.Relational.throwRVCGenStepError
  | `(tactic| rvcstep swap right) => do
      if ← TacticInternals.Relational.runRelSwapRightRule then
        return
      TacticInternals.Relational.throwRVCGenStepError
  | `(tactic| rvcstep using $hint) => do
      if ← TacticInternals.Relational.runRVCGenStepUsing hint then
        return
      TacticInternals.Relational.throwRVCGenStepUsingError hint
  | `(tactic| rvcstep left) => do
      if ← TacticInternals.Relational.runRVCGenRawBindLeftStep then
        return
      TacticInternals.Relational.throwRVCGenStepError
  | `(tactic| rvcstep right) => do
      if ← TacticInternals.Relational.runRVCGenRawBindRightStep then
        return
      TacticInternals.Relational.throwRVCGenStepError
  | `(tactic| rvcstep sym) => do
      if ← TacticInternals.Relational.runRelSymmRule then
        return
      TacticInternals.Relational.throwRVCGenStepError
  | `(tactic| rvcstep upto $R) => do
      if ← TacticInternals.Relational.runRelUptoRule R then
        return
      TacticInternals.Relational.throwRVCGenStepError
  | `(tactic| rvcstep trans $mid) => do
      if ← TacticInternals.Relational.runRelTransRule mid then
        return
      TacticInternals.Relational.throwRVCGenStepError
  | `(tactic| rvcstep) => do
      if ← TacticInternals.Relational.runRVCGenStep then
        return
      TacticInternals.Relational.throwRVCGenStepError
  | `(tactic| rvcstep with $thm) => do
      if ← TacticInternals.Relational.runRVCGenStepWithTheorem thm then
        return
      TacticInternals.Relational.throwRVCGenStepError
  | `(tactic| rvcstep?) => do
      let some step ← TacticInternals.Relational.runRVCGenPlannedStep?
        | TacticInternals.Relational.throwRVCGenStepError
      addTryThisTextSuggestion (← getRef) step.replayText

/-- `rvcgen` applies the step of `rvcstep` to every goal, pass after pass, until no step applies.
It then closes the remaining goals that are immediate leaves, such as identical computations
and two `pure` values.

Variants:
- `rvcgen using t` takes the first step on the main goal with the hint `t`, then continues as
  `rvcgen`. The hint is parsed at maximum precedence: write an application `(f x)` in
  parentheses.
- `rvcgen using [t₁, t₂, …]` takes one step with each hint in turn and stops: it runs no further
  passes and no finishing pass. Before and after each hint it introduces and substitutes an
  equality of the two bound values when the goal starts with one (`intro _ _ h; subst h`).
- `rvcgen with thm` takes the first step on the main goal with the theorem `thm`, then continues
  as `rvcgen`.
- `rvcgen!` runs the passes of `rvcgen` and then `rvcfinish` in place of the leaf finish.
- `rvcgen?` applies, in each pass, the step that `rvcstep?` chooses to every goal, then runs the
  leaf finish of `rvcgen`. It suggests a replay script: one `all_goals first | … | skip` line per
  pass, followed by `rvcfinish` when goals remained after the passes. -/
syntax "rvcgen" : tactic
@[inherit_doc tacticRvcgen, tactic_alt tacticRvcgen]
syntax (name := rvcgenUsingList) (priority := high) "rvcgen" "using" "[" term,* "]" : tactic
@[inherit_doc tacticRvcgen, tactic_alt tacticRvcgen]
syntax "rvcgen" "using" term:max : tactic
@[inherit_doc tacticRvcgen, tactic_alt tacticRvcgen]
syntax "rvcgen" "with" term : tactic
/-- `rvcfinish` tries to close the remaining relational goals. It simplifies with `game_rule`,
tries the leaf rules (also after `subst_vars`), then registered `@[vcspec]` rules, including
rules of the same kind that do not match the computations directly, and finally weakens the
postcondition with `relTriple_post_mono` and closes both parts from hypotheses. Goals that it
cannot close stay open. -/
syntax "rvcfinish" : tactic
@[inherit_doc tacticRvcgen, tactic_alt tacticRvcgen]
syntax "rvcgen!" : tactic
@[inherit_doc tacticRvcgen, tactic_alt tacticRvcgen]
syntax "rvcgen?" : tactic

elab_rules : tactic
  | `(tactic| rvcgen) => withVCGenRunTiming "rvcgen" do
      discard <| runBoundedPasses "rvcgen" TacticInternals.Relational.runRVCGenPass
      withVCGenFinishTiming TacticInternals.Relational.runRVCGenFinish
  | `(tactic| rvcgen!) => withVCGenRunTiming "rvcgen!" do
      discard <| runBoundedPasses "rvcgen!" TacticInternals.Relational.runRVCGenPass
      withVCGenFinishTiming TacticInternals.Relational.runRVCGenSearchFinish
  | `(tactic| rvcgen using $hint) => withVCGenRunTiming "rvcgen" do
      if ← TacticInternals.Relational.runRVCGenStepUsing hint then
        discard <| runBoundedPasses "rvcgen" TacticInternals.Relational.runRVCGenPass
        withVCGenFinishTiming TacticInternals.Relational.runRVCGenFinish
      else
        TacticInternals.Relational.throwRVCGenStepUsingError hint
  | `(tactic| rvcgen with $thm) => withVCGenRunTiming "rvcgen" do
      if ← TacticInternals.Relational.runRVCGenStepWithTheorem thm then
        discard <| runBoundedPasses "rvcgen" TacticInternals.Relational.runRVCGenPass
        withVCGenFinishTiming TacticInternals.Relational.runRVCGenFinish
      else
        TacticInternals.Relational.throwRVCGenStepError
  | `(tactic| rvcfinish) => withVCGenRunTiming "rvcfinish" do
      withVCGenFinishTiming TacticInternals.Relational.runRVCGenSearchFinish
  | `(tactic| rvcgen?) => withVCGenRunTiming "rvcgen?" do
      let batches ←
        runBoundedPassesCollect "rvcgen?" TacticInternals.Relational.runRVCGenPassPlanned
      let needsFinish := !(← getGoals).isEmpty
      withVCGenFinishTiming TacticInternals.Relational.runRVCGenFinish
      let mut lines : List String :=
        batches.toList.filterMap renderPassReplayLine
      if needsFinish then
        lines := lines ++ [
          "rvcfinish"
        ]
      if lines.isEmpty then
        lines := ["rvcgen"]
      addTryThisTextSuggestion (← getRef) <| String.intercalate "\n" lines

elab_rules (kind := rvcgenUsingList) : tactic
  | `(tactic| rvcgen using [ $hints,* ]) => withVCGenRunTiming "rvcgen" do
      for hint in hints.getElems do
        discard <| tryEvalTacticSyntax (← `(tactic|
          try (intro _ _ h; subst h)))
        unless ← TacticInternals.Relational.runRVCGenStrictStepUsing hint do
          TacticInternals.Relational.throwRVCGenStepUsingError hint
        discard <| tryEvalTacticSyntax (← `(tactic|
          try (intro _ _ h; subst h)))

/-- `rel_conseq` changes the postcondition of a `RelTriple` goal. On the goal `RelTriple oa ob R'`
it applies `relTriple_post_mono`, leaving two goals:
1. `RelTriple oa ob ?R`, the triple with a new postcondition `?R`;
2. `∀ ⦃x y⦄, ?R x y → R' x y`, the implication between the postconditions.

Use `rel_conseq with R` to set the new postcondition to `R`. -/
syntax "rel_conseq" ("with" term)? : tactic

macro_rules
  | `(tactic| rel_conseq) =>
    `(tactic|
      apply OracleComp.ProgramLogic.Relational.relTriple_post_mono)
  | `(tactic| rel_conseq with $R) =>
    `(tactic|
      refine OracleComp.ProgramLogic.Relational.relTriple_post_mono (R := $R) ?_ ?_)

/-- `rel_inline` simplifies a relational goal with the `game_rule` simp set and then tries to
close it with one leaf rule: `relTriple_true`, `relTriple_post_const` when the postcondition
holds by `trivial`, `relTriple_refl` or `relTriple_eqRel_of_eq rfl` for identical
computations, or `relTriple_pure_pure` for two `pure` values related by `rfl` or by an
assumption. A goal that no leaf rule closes stays open, simplified.

`rel_inline foo bar` first unfolds the definitions `foo` and `bar`. Plain `rel_inline` fails
when `game_rule` does not change the goal. -/
macro "rel_inline" ids:ident* : tactic =>
  if ids.size > 0 then
    `(tactic|
      (unfold $ids*
       try simp only [game_rule]
       try first
         | exact OracleComp.ProgramLogic.Relational.relTriple_true _ _
         | (refine OracleComp.ProgramLogic.Relational.relTriple_post_const ?_
            intros; trivial)
         | exact OracleComp.ProgramLogic.Relational.relTriple_refl _
         | exact OracleComp.ProgramLogic.Relational.relTriple_eqRel_of_eq rfl
         | exact OracleComp.ProgramLogic.Relational.relTriple_pure_pure rfl
         | (apply OracleComp.ProgramLogic.Relational.relTriple_pure_pure; assumption)))
  else
    `(tactic|
      (simp only [game_rule]
       try first
         | exact OracleComp.ProgramLogic.Relational.relTriple_true _ _
         | (refine OracleComp.ProgramLogic.Relational.relTriple_post_const ?_
            intros; trivial)
         | exact OracleComp.ProgramLogic.Relational.relTriple_refl _
         | exact OracleComp.ProgramLogic.Relational.relTriple_eqRel_of_eq rfl
         | exact OracleComp.ProgramLogic.Relational.relTriple_pure_pure rfl
         | (apply OracleComp.ProgramLogic.Relational.relTriple_pure_pure; assumption)))

/-! ## Proof mode entry tactics -/

/-- `by_equiv` transforms a `g₁ =ᵈ g₂` goal into `RelTriple g₁ g₂ (EqRel α)`.
Also works for output-measure equalities `𝒟[g₁] = 𝒟[g₂]`.
Always targets the coupling-based `RelTriple`, so that `rvcstep` / `rvcgen` work on the
resulting goal. -/
macro (name := byEquiv) "by_equiv" : tactic =>
  `(tactic|
    first
      | apply OracleComp.ProgramLogic.Relational.evalDistEq_of_relTriple_eqRel
      | (change OracleComp.ProgramLogic.Relational.RelTriple _ _ _)
      | (apply OracleComp.ProgramLogic.Relational.evalDist_eq_of_relTriple_eqRel))

/-- `rel_dist` reduces a `RelTriple oa ob (EqRel α)` goal to `oa =ᵈ ob`.

This is the reverse direction of `by_equiv`: while `by_equiv` enters relational mode from a
distributional equality, `rel_dist` exits relational mode back to distributional reasoning.

Useful when both sides are equal in distribution but not syntactically identical, and the
equality is easier to prove from events or output measures than via stepwise coupling. -/
macro (name := relDist) "rel_dist" : tactic =>
  `(tactic|
    apply OracleComp.ProgramLogic.Relational.relTriple_eqRel_of_evalDistEq)

/-- `game_trans` introduces an intermediate game in a chain of distributional equalities.

Given a goal `g₁ =ᵈ g₃`, `game_trans g₂` produces two subgoals:
1. `g₁ =ᵈ g₂`
2. `g₂ =ᵈ g₃`

Use it to split a chain of game hops into single hops. -/
syntax "game_trans" term : tactic

macro_rules
  | `(tactic| game_trans $g) =>
    `(tactic|
      refine EvalDistEq.trans (my := $g) ?_ ?_)

/-- `by_dist` bounds the advantage of a game through a second game. `AdvBound g ε` says that
the probability that `g` returns `true` is within `ε` of `1/2`. On a goal
`AdvBound game₂ (ε₁ + ε₂)`, `by_dist` applies `AdvBound.of_measureETVDist` and leaves
`AdvBound game₁ ε₁` and `measureETVDist game₁ game₂ ≤ ε₂`, where the second game `game₁` is a
metavariable. The bound in the goal must have the form `ε₁ + ε₂`. `by_dist ε` sets `ε₂` to `ε`,
the total variation part of the bound. -/
syntax "by_dist" (term)? : tactic

macro_rules
  | `(tactic| by_dist) =>
    `(tactic|
      apply OracleComp.ProgramLogic.AdvBound.of_measureETVDist)
  | `(tactic| by_dist $eps) =>
    `(tactic|
      (apply OracleComp.ProgramLogic.AdvBound.of_measureETVDist (ε₂ := $eps)))

/-- `by_upto bad` applies the identical-until-bad bound
`OracleComp.ProgramLogic.Relational.measureETVDist_simulateQ_run'_le_prEvent_bad_of_run_eq` for
two handlers `impl₁` and `impl₂` with state type `σ` and a predicate `bad : σ → Prop`. The goal
must have the form
`measureETVDist ((simulateQ impl₁ oa).run' s₀) ((simulateQ impl₂ oa).run' s₀) ≤
Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2]`. It leaves two goals: the two handlers
answer every query in the same way from a state that is not bad, and every possible result of a
query that `impl₁` answers from a bad state has a bad state. -/
syntax "by_upto" term : tactic

elab_rules : tactic
  | `(tactic| by_upto $bad) => do
      if ← TacticInternals.Relational.runByUptoRule bad then
        return
      let target ← instantiateMVars (← getMainTarget)
      throwError
        "by_upto: expected a `measureETVDist` goal for two `simulateQ ... run'` computations\n\
        bounded by\n\
        the probability of a bad event on the left simulation;\n\
        got:{indentExpr target}"

end OracleComp.ProgramLogic
