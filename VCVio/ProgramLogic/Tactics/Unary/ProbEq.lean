/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public meta import VCVio.ProgramLogic.Tactics.Common.Core
public meta import VCVio.ProgramLogic.Tactics.Common.Naming
public import VCVio.ProgramLogic.Relational.Basic

/-!
# Probability goals for `vcstep`

The probability steps of `vcstep`: lowering an event of probability one, or a lower bound on an
event, to a triple, and the planner for equalities of event probabilities and output measures.

The planner works with bind swaps (`OracleComp.prEvent_bind_bind_swap`,
`OracleComp.evalDist_bind_bind_swap` and their uniform variants), bind congruence on the support
of a shared first computation (`OracleComp.prEvent_bind_congr_of_support`,
`OracleComp.evalDist_bind_congr_of_support`), and short sequences of the two. An equality of
event probabilities that none of them closes becomes the relational goal `⟪oa ~ ob | EqRel α⟫`
(`OracleComp.ProgramLogic.Relational.prEvent_eq_of_relTriple_eqRel`).
-/

public meta section

open Lean Elab Tactic Meta

namespace OracleComp.ProgramLogic
namespace TacticInternals
namespace Unary

/-- Whether the goal mentions an event probability or an output measure. -/
def hasProbGoal (target : Expr) : Bool :=
  (findAppWithHead? ``prEvent target).isSome || (findAppWithHead? ``evalDist target).isSome

/-- A probability-equality planner action: close by swapping adjacent independent binds, reduce
by bind congruence with or without support hypotheses, or rewrite one swap at a given depth. -/
inductive ProbEqAction where
  | swap
  | congr
  | congrNoSupport
  | rewrite
  | rewriteUnder (depth : Nat)

/-- Bring both sides into the bind shape the swap and congruence laws match: events into the
normal form of `Pr{…}[…]`, output measures into plain bind chains. -/
private def normalizeProbEqGoal : TacticM Unit := do
  if (findAppWithHead? ``prEvent (← instantiateMVars (← getMainTarget))).isSome then
    discard <| tryEvalTacticSyntax (← `(tactic| simp only [prEvent_norm]))
  else
    discard <| tryEvalTacticSyntax (← `(tactic|
      simp only [map_eq_bind_pure_comp, bind_assoc]))

/-- Normalize a probability equality and try swapping adjacent independent binds. -/
def runProbEqSwap : TacticM Bool := do
  normalizeProbEqGoal
  tryEvalTacticSyntax (← `(tactic| (
    try simp only [bind_assoc]
    first
      | (rw [OracleComp.prEvent_bind_bind_swap]; done)
      | (rw [OracleComp.prEvent_bind_bind_swap_of_uniform]; done)
      | (rw [OracleComp.evalDist_bind_bind_swap]; done)
      | (rw [OracleComp.evalDist_bind_bind_swap_of_uniform]; done))))

/-- Reduce an equality of composed event masses, or of composed output measures, to the
continuations at the possible outputs of the shared prefix. The goal left behind quantifies
over a reachable prefix output and its support hypothesis. -/
private def runProbEqCongrCore : TacticM Bool := do
  tryEvalTacticSyntax (← `(tactic|
    first
      | refine OracleComp.prEvent_bind_congr_of_support _ _ _ ?_
      | (refine OracleComp.evalDist_bind_apply_congr_of_support _ _ _ ?_ ?_
         · first
             | exact measurableSet_singleton _
             | exact MeasurableSet.of_discrete)
      | refine OracleComp.evalDist_bind_congr_of_support _ _ _ ?_))

/-- Apply probability bind congruence without support hypotheses and introduce named values. -/
def runProbEqCongrNoSupportWithNames (names : Array Name) : TacticM Bool := do
  normalizeProbEqGoal
  if ← runProbEqCongrCore then
    discard <| introMainGoalNames names
    discard <| tryEvalTacticSyntax (← `(tactic| intro _))
    return true
  return false

/-- Apply probability bind congruence using fresh names without support hypotheses. -/
def runProbEqCongrNoSupport : TacticM Bool := do
  let names ← getProbCongrNames false
  runProbEqCongrNoSupportWithNames names

/-- Try to decompose a `Pr{let x ← mx; …}[…] = Pr{let x ← mx; …}[…]` goal, or an equality of output
measures of binds, by congruence, then auto-intro the bound variable and support hypothesis. -/
def runProbEqCongrWithNames (names : Array Name) : TacticM Bool := do
  normalizeProbEqGoal
  if ← runProbEqCongrCore then
    discard <| introMainGoalNames names
    return true
  return false

/-- Try support-sensitive probability congruence, then its unconditional variant. -/
def runProbEqCongr : TacticM Bool := do
  let names ← getProbCongrNames true
  if ← runProbEqCongrWithNames names then
    return true
  runProbEqCongrNoSupport

private def chunkNameArray
    (names : Array Name) (width : Nat) : Option (Array (Array Name)) := Id.run do
  if width = 0 || names.isEmpty then
    return none
  if names.size % width != 0 then
    return none
  let mut chunks : Array (Array Name) := #[]
  let mut i := 0
  while i < names.size do
    chunks := chunks.push (names.extract i (i + width))
    i := i + width
  return some chunks

/-- Apply successive congruence steps, grouping names by whether support hypotheses are
introduced. -/
def runProbEqCongrChainWithNames
    (supportSensitive : Bool) (names : Array Name) : TacticM Bool := do
  let width := if supportSensitive then 2 else 1
  let some chunks := chunkNameArray names width | return false
  let saved ← saveState
  for chunk in chunks do
    let ok ←
      if supportSensitive then
        runProbEqCongrWithNames chunk
      else
        runProbEqCongrNoSupportWithNames chunk
    if !ok then
      saved.restore
      return false
  return true

/-- Build an output-measure theorem that swaps adjacent binds under `depth` shared prefixes;
`uniform` selects the swap law that derives countable responses from a uniform specification. -/
partial def mkEvalDistSwapUnderProof (uniform : Bool) (depth : Nat) : TacticM (TSyntax `term) := do
  match depth with
  | 0 =>
      if uniform then `(term| OracleComp.evalDist_bind_bind_swap_of_uniform _ _ _)
      else `(term| OracleComp.evalDist_bind_bind_swap _ _ _)
  | depth + 1 =>
      let inner ← mkEvalDistSwapUnderProof uniform depth
      `(term| OracleComp.evalDist_bind_congr_of_support _ _ _ fun _ _ => $inner)

/-- Build an event theorem that swaps adjacent binds under `depth` shared prefixes; `uniform`
selects the swap law that derives countable responses from a uniform specification. -/
partial def mkPrEventSwapUnderProof (uniform : Bool) (depth : Nat) : TacticM (TSyntax `term) := do
  match depth with
  | 0 =>
      if uniform then `(term| OracleComp.prEvent_bind_bind_swap_of_uniform _ _ _)
      else `(term| OracleComp.prEvent_bind_bind_swap _ _ _)
  | depth + 1 =>
      let inner ← mkPrEventSwapUnderProof uniform depth
      `(term| OracleComp.prEvent_bind_congr_of_support _ _ _ fun _ _ => $inner)

/-- Try to rewrite one top-level bind-swap without closing the goal. -/
def runProbEqRewrite : TacticM Bool := do
  normalizeProbEqGoal
  tryEvalTacticSyntax (← `(tactic| (
    first
      | rw [OracleComp.prEvent_bind_bind_swap]
      | rw [OracleComp.prEvent_bind_bind_swap_of_uniform]
      | rw [OracleComp.evalDist_bind_bind_swap]
      | rw [OracleComp.evalDist_bind_bind_swap_of_uniform])))

/-- Try to rewrite one bind-swap under `depth` shared prefixes on either side. -/
def runProbEqRewriteUnder (depth : Nat) : TacticM Bool := do
  normalizeProbEqGoal
  let measure ← mkEvalDistSwapUnderProof false depth
  let measureUniform ← mkEvalDistSwapUnderProof true depth
  let event ← mkPrEventSwapUnderProof false depth
  let eventUniform ← mkPrEventSwapUnderProof true depth
  tryEvalTacticSyntax (← `(tactic| (
    first
      | (conv_lhs => rw [show _ from $event])
      | (conv_rhs => rw [show _ from $event])
      | (conv_lhs => rw [show _ from $eventUniform])
      | (conv_rhs => rw [show _ from $eventUniform])
      | (conv_lhs => rw [show _ from $measure])
      | (conv_rhs => rw [show _ from $measure])
      | (conv_lhs => rw [show _ from $measureUniform])
      | (conv_rhs => rw [show _ from $measureUniform]))))

/-- Execute a probability-equality planner action. -/
def runProbEqAction : ProbEqAction → TacticM Bool
  | .swap => runProbEqSwap
  | .congr => runProbEqCongr
  | .congrNoSupport => runProbEqCongrNoSupport
  | .rewrite => runProbEqRewrite
  | .rewriteUnder depth =>
      if depth = 0 then
        runProbEqRewrite
      else
        runProbEqRewriteUnder depth

private def renderProbEqAction : ProbEqAction → TacticM String
  | .swap => pure "vcstep"
  | .congr => do
      let names ← getProbCongrNames true
      pure s!"vcstep rw congr{renderAsClause names}"
  | .congrNoSupport => do
      let names ← getProbCongrNames false
      pure s!"vcstep rw congr'{renderAsClause names}"
  | .rewrite => pure "vcstep rw"
  | .rewriteUnder depth => pure s!"vcstep rw under {depth}"

private def renderProbEqPlan (actions : List ProbEqAction) : TacticM String := do
  let parts ← actions.mapM renderProbEqAction
  match parts with
  | [] => pure "vcstep"
  | [part] => pure part
  | _ => pure s!"({String.intercalate "; " parts})"

/-- Try a small backtracking-free sequence of probability-equality steps. -/
def tryProbEqActions (steps : List ProbEqAction) : TacticM Bool := do
  let saved ← saveState
  for step in steps do
    if (← getGoals).isEmpty then
      return true
    if !(← runProbEqAction step) then
      saved.restore
      return false
  return true

private def chooseBestProbEqPlan? (plans : List (List ProbEqAction)) :
    TacticM (Option (List ProbEqAction × PreviewResult)) := do
  withVCGenProbPlannerTiming do
    let mut best? : Option (List ProbEqAction × PreviewResult) := none
    for plan in plans do
      let preview ← previewActionWithGoals (tryProbEqActions plan)
      if preview.ok then
        if preview.goalCount = 0 then
          return some (plan, preview)
        match best? with
        | none => best? := some (plan, preview)
        | some (_, bestPreview) =>
            if preview.goalCount < bestPreview.goalCount then
              best? := some (plan, preview)
    return best?

private def mkRewriteChain (depth : Nat) : List ProbEqAction :=
  ((List.range depth).reverse.map fun idx => ProbEqAction.rewriteUnder (idx + 1)) ++
    [ProbEqAction.rewrite]

private def probEqCongrPlans (maxDepth : Nat) : List (List ProbEqAction) :=
  let layers := (List.range maxDepth).map fun idx =>
    let depth := idx + 1
    [List.replicate depth ProbEqAction.congr,
      List.replicate depth ProbEqAction.congrNoSupport]
  layers.foldr List.append []

private def probEqRewritePlans (maxDepth : Nat) : List (List ProbEqAction) :=
  let layers := ((List.range (maxDepth + 1)).reverse.map fun depth =>
    let chain := mkRewriteChain depth
    [chain ++ [ProbEqAction.congr], chain ++ [ProbEqAction.congrNoSupport], chain])
  layers.foldr List.append []

/-- Candidate sequences of swapping, rewriting, and congruence for probability equalities. -/
def probEqActionPlans : List (List ProbEqAction) :=
  [ [.swap]
  , [.congr]
  , [.congrNoSupport]
  , [.rewrite, .congr]
  , [.rewrite, .congrNoSupport]
  , [.congr, .swap]
  , [.congrNoSupport, .swap]
  , [.rewriteUnder 1, .rewrite, .congr]
  , [.rewriteUnder 1, .rewrite, .congrNoSupport]
  , [.rewriteUnder 1, .rewrite]
  , [.rewriteUnder 2, .rewriteUnder 1, .rewrite, .congr]
  , [.rewriteUnder 2, .rewriteUnder 1, .rewrite, .congrNoSupport]
  , [.rewriteUnder 2, .rewriteUnder 1, .rewrite]
  ]

private def probEqPlannerActionPlans : List (List ProbEqAction) :=
  probEqRewritePlans 4 ++ probEqCongrPlans 3 ++
    [ [.congr]
    , [.congrNoSupport]
    , [.congr, .swap]
    , [.congrNoSupport, .swap]
    , [.swap]
    ]

/-- The observed computation of a `Pr{…}[…]` event is `p <$> comp`, or
`comp >>= fun x => pure (p x)` once unfolded to its measure; its bind depth is that of `comp`. -/
private def stripEventObservation (comp : Expr) : Expr :=
  let comp := comp.consumeMData
  if comp.isAppOfArity ``Functor.map 6 then comp.appArg!
  else if isBindExpr comp then
    let args := comp.getAppArgs
    match args.back?, args[args.size - 2]? with
    | some (.lam _ _ body _), some inner =>
        if body.consumeMData.getAppFn.isConstOf ``Pure.pure then inner else comp
    | _, _ => comp
  else
    comp

private def probExprComp? (expr : Expr) : Option Expr :=
  stripEventObservation <$> evalDistComp? expr

private partial def topBindDepth (expr : Expr) : Nat :=
  let expr := expr.consumeMData
  if isBindExpr expr then
    let args := expr.getAppArgs
    if h : 0 < args.size then
      let k := args[args.size - 1]
      match k.consumeMData with
      | .lam _ _ body _ => topBindDepth body + 1
      | _ => 1
    else
      1
  else
    0

private def probEqBindDepth? (target : Expr) : Option Nat := do
  let target := target.consumeMData
  guard <| target.isAppOfArity ``Eq 3
  let lhsComp ← probExprComp? (target.getArg! 1)
  let rhsComp ← probExprComp? (target.getArg! 2)
  some (Nat.min (topBindDepth lhsComp) (topBindDepth rhsComp))

private def probEqPlannerActionPlansForDepth (bindDepth : Nat) : List (List ProbEqAction) :=
  let maxRewriteDepth := Nat.min 4 (bindDepth - 2)
  let maxCongrDepth := Nat.min 3 bindDepth
  probEqRewritePlans maxRewriteDepth ++ probEqCongrPlans maxCongrDepth ++
    [ [.congr]
    , [.congrNoSupport]
    , [.congr, .swap]
    , [.congrNoSupport, .swap]
    , [.swap]
    ]

private def probEqPlannerActionPlansForGoal : TacticM (List (List ProbEqAction)) := do
  let target ← instantiateMVars (← getMainTarget)
  match probEqBindDepth? target with
  | some depth => return probEqPlannerActionPlansForDepth depth
  | none => return probEqPlannerActionPlans

/-- Preview candidate probability-equality plans and execute the best successful candidate. -/
def tryProbEqPlans (plans : List (List ProbEqAction)) : TacticM Bool := do
  match ← chooseBestProbEqPlan? plans with
  | none => return false
  | some (plan, _) => tryProbEqActions plan

/-- Explicit probability-equality normalization.

This runs the deeper planner-backed bind-rewrite/congruence search used by `vcstep?`, but only
when the user asks for it. Plain `vcstep` keeps the smaller default plan set. -/
def runProbEqNormalize : TacticM Bool := do
  for plan in ← probEqPlannerActionPlansForGoal do
    let preview ← previewActionWithGoals (tryProbEqActions plan)
    if preview.ok && preview.goalCount = 0 then
      return (← tryProbEqActions plan)
  return false

/-- Reduce an equality of event probabilities `Pr{let a ← oa}[p a] = Pr{let b ← ob}[p b]`
to the relational triple `RelTriple oa ob (EqRel α)` by applying
`OracleComp.ProgramLogic.Relational.prEvent_eq_of_relTriple_eqRel`, first as stated and then
after `symm`. -/
def runProbOutputEqRelBridge : TacticM Bool := do
  let saved ← saveState
  let tryBridge (symmFirst : Bool) : TacticM Bool := do
    match ← observing? do
      if symmFirst then
        evalTactic (← `(tactic| symm))
      evalTactic (← `(tactic|
        apply OracleComp.ProgramLogic.Relational.prEvent_eq_of_relTriple_eqRel))
    with
    | some _ => return true
    | none => return false
  if ← tryBridge false then
    return true
  saved.restore
  if ← tryBridge true then
    return true
  saved.restore
  return false

/-- Try to handle a probability equality goal by swap, congr, or swap+congr. -/
def tryProbEqGoal : TacticM Bool := do
  if ← tryProbEqPlans probEqActionPlans then
    return true
  runProbOutputEqRelBridge

/-- Explain why a bind-swap rewrite at the requested prefix depth failed. -/
def throwVCGenStepRwError (depth : Nat) : TacticM Unit := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  if depth = 0 then
    throwError
      "vcstep rw: expected a probability-equality goal where one top-level\n\
      bind-swap rewrite applies.\n\
      Goal:{indentExpr target}"
  else
    throwError
      "vcstep rw under {depth}: expected a probability-equality goal where one\n\
      bind-swap rewrite applies under {depth} shared bind prefix(es).\n\
      Goal:{indentExpr target}"

/-- Explain a failed combined bind-swap and congruence step. -/
def throwVCGenStepRwCongrError (supportSensitive : Bool) : TacticM Unit := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  if supportSensitive then
    throwError
      "vcstep rw congr: expected a probability-equality goal with a shared outer\n\
      bind, leaving the bound variable and a support hypothesis.\n\
      Goal:{indentExpr target}"
  else
    throwError
      "vcstep rw congr': expected a probability-equality goal with a shared outer\n\
      bind, leaving only the bound variable.\n\
      Goal:{indentExpr target}"

/-- Explain why the bounded probability-equality normalization search failed. -/
def throwVCGenStepRwNormalizeError : TacticM Unit := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  throwError
    "vcstep rw normalize: expected a probability-equality goal where the bounded\n\
    probability-equality planner can close the goal by bind-swap and congruence steps.\n\
    Goal:{indentExpr target}"

/-- Lower an event of probability one, or a lower bound on an event, to a triple whose
postcondition is the indicator of the event: `Pr{let x ← oa}[p x] = 1` becomes
`⦃1⦄ oa ⦃fun x => 𝟙⟦p x⟧⦄`, and `r ≤ Pr{let x ← oa}[p x]` becomes `⦃r⦄ oa ⦃fun x => 𝟙⟦p x⟧⦄`.
An event over several draws is the probability of a proposition-valued computation, with the
indicator of the result as postcondition. Also accepts `1 = Pr{…}[…]` and `Pr{…}[…] ≥ r`. -/
def lowerProbGoal : TacticM Bool := do
  if ← tryEvalTacticSyntax (← `(tactic|
      rw [← OracleComp.ProgramLogic.triple_propInd_iff_prEvent_eq_one];
      simp only [OracleComp.ProgramLogic.propInd_true])) then
    return true
  if ← tryEvalTacticSyntax (← `(tactic|
      rw [eq_comm (a := 1),
          ← OracleComp.ProgramLogic.triple_propInd_iff_prEvent_eq_one];
      simp only [OracleComp.ProgramLogic.propInd_true])) then
    return true
  if ← tryEvalTacticSyntax (← `(tactic|
      rw [← OracleComp.ProgramLogic.triple_propInd_iff_le_prEvent])) then
    return true
  if ← tryEvalTacticSyntax (← `(tactic|
      rw [ge_iff_le, ← OracleComp.ProgramLogic.triple_propInd_iff_le_prEvent])) then
    return true
  if ← tryEvalTacticSyntax (← `(tactic|
      rw [← OracleComp.ProgramLogic.triple_propInd_self_iff_prEvent_eq_one];
      simp only [OracleComp.ProgramLogic.propInd_true])) then
    return true
  if ← tryEvalTacticSyntax (← `(tactic|
      rw [eq_comm (a := 1),
          ← OracleComp.ProgramLogic.triple_propInd_self_iff_prEvent_eq_one];
      simp only [OracleComp.ProgramLogic.propInd_true])) then
    return true
  if ← tryEvalTacticSyntax (← `(tactic|
      rw [← OracleComp.ProgramLogic.triple_propInd_self_iff_le_prEvent])) then
    return true
  tryEvalTacticSyntax (← `(tactic|
      rw [ge_iff_le, ← OracleComp.ProgramLogic.triple_propInd_self_iff_le_prEvent]))

/-- One planned step on an equality of event probabilities or output measures: the candidate
sequence of swaps and congruence steps that closes the goal, or else leaves the fewest goals.
Returns the `vcstep` call that replays it. -/
def runProbEqPlannedStep? : TacticM (Option String) := do
  match ← chooseBestProbEqPlan? (← probEqPlannerActionPlansForGoal) with
  | none => return none
  | some (plan, _) =>
      let step : PlannedStep :=
        { label := "probability plan", replayText := ← renderProbEqPlan plan,
          run := tryProbEqActions plan }
      if ← executePlannedStep step then
        return some step.replayText
      return none

end Unary
end TacticInternals
end OracleComp.ProgramLogic
