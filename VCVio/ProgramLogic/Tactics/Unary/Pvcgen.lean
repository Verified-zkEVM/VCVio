/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.NotationCore
public import VCVio.ProgramLogic.Unary.HandlerRuns
public import VCVio.ProgramLogic.Unary.WP.LowerSpecs
public import VCVio.ProgramLogic.Unary.WP.Run
public import ToMathlib.Tactic.Simproc.ReindexSum
public import VCVio.ProgramLogic.Tactics.Unary.PvcgenAttr
public meta import VCVio.ProgramLogic.Tactics.Common.Core
public meta import VCVio.ProgramLogic.Tactics.Common.Suggestions
public meta import Lean.Elab.Tactic.VCGen.Frontend

/-!
# `pvcgen`

`pvcgen` closes unary goals about `OracleComp` computations by putting them into the forms that
core `Std.WP` handles, and then using core's tools: core `vcgen` with the specifications of the
lower reading (`VCVio.ProgramLogic.Unary.WP.LowerSpecs`), and the exact `wp` equations of the
interpretation. It keeps no rule registry and no stepper of its own.

Each goal takes the first of these routes that closes it, in this order, except that a comparison
of two expectations tries `compute` before `pointwise` and `lower`:

* **`triple`.** A triple, or a bound `pre ≤ wp oa post`, goes to core `vcgen` as it stands. A
  loop over `List.foldlM` without an invariant tries the goal's postcondition, and the
  postcondition of each hypothesis about the loop body, as the invariant.
* **`pointwise`.** `Pr{let x ← oa}[p x] = 1` is the core triple `⦃1⦄ oa ⦃𝟙⟦p ·⟧⦄`
  (`triple_propInd_self_iff_prEvent_eq_one`), and `r ≤ Pr{let x ← oa}[p x]` is `⦃r⦄ oa ⦃𝟙⟦p ·⟧⦄`
  (`triple_propInd_self_iff_le_prEvent`). Core `vcgen` steps the triple with the pointwise rules
  of the lower reading, which descend through every draw (`OracleComp.Lower.Pointwise`), for a
  bound that holds on every path.
* **`lower`.** `r ≤ Pr{let x ← oa}[p x]` as the same triple, stepped with the exact rules, which
  keep the value of a fractional event.
* **`compute`.** Any other event is an expectation (`prEvent_eq_wp`), which the exact `wp`
  equations evaluate (`ExactWPMonad.wp_bind` and its siblings), together with the equations of
  the oracle primitives, loops and simulations. A comparison of two expectations of one program
  becomes a comparison of their postconditions on its support (`wp_mono_of_support`). The goal is
  evaluated once, for the finish and for the comparison. When neither closes a goal that runs a
  handler, a whole run of a standard handler is rewritten into the program it runs, where the
  library relates the two (`Unary/HandlerRuns.lean`), and evaluated again: a logged run is the
  program, and a lazy random oracle is a table sampled up front. A bound
  `Pr{…}[p] ≤ Pr{…}[q] + ε` up to bad takes the complement of the premise of a hypothesis
  `∀ x, A x → …` as the bad event (`prEvent_le_prEvent_add_prEvent_of_imp`), and evaluates its
  probability.
* **`programs`.** Queries and simulations in their normal form, for the default simp set.

Before routing, an equality in distribution becomes an equality of every expectation
(`evalDistEq_iff_forall_wp_eq`). In the event routes, the run of a `StateT` or `ReaderT` program
is handed back to the transformer (`StateT.wp_run_eq`, `ReaderT.wp_run_eq`), so that core
`vcgen` steps the transformer program with its own rules. Each route ends with a finish
(*Finishing* below): `grind` for logic over support statements whose programs are opaque, and
otherwise a finishing `simp` that closes the arithmetic that remains, uses `wp_bind_bind_swap` for
independent draws, evaluates a filter of an explicit finite set such as the outputs
`{true, false}` of a `Bool` draw, and reindexes a sum along a bijection in its body (`reindexSum`,
`reindexTsum`), so that the average of `post (m ^^^ k)` over a uniform `k` is the average of
`post k`.

When no route closes a goal that, once evaluated, looks up a cache at a query other than the one
stored there, `(c.cacheQuery t u) t'` or `Function.update f t v t'`, `pvcgen` splits on whether
`t' = t` and tries the routes on each case, as a reader does for a random oracle asked twice. The
cases split again, up to two nested splits.

A route starts only when its first step applies to the goal (see *Goal shape* below), so a route
that cannot apply costs nothing. If neither a route nor a split closes the goal, `pvcgen` leaves
the state that the `compute` route reached.

Each fixed list of lemmas that a step rewrites with is a simp set
(`VCVio.ProgramLogic.Tactics.Unary.PvcgenAttr`), registered below. A set is indexed once, when its
lemmas are registered, whereas a list of lemmas in a tactic is elaborated again by every call, and
`pvcgen` makes many calls on every route it tries.
-/

/-! ## Simp sets -/

attribute [pvcgen_events] OracleComp.prEvent_not_eq_one_sub
  OracleComp.ProgramLogic.evalDistEq_iff_forall_wp_eq

attribute [pvcgen_triple] OracleComp.ProgramLogic.Triple Std.WP.Triple.iff Lean.Order.rel_eq_le

attribute [pvcgen_bridge] OracleComp.ProgramLogic.Triple Std.WP.Triple.iff ExactWPMonad.wp_map

attribute [pvcgen_structure] OracleComp.ProgramLogic.prEvent_eq_wp ExactWPMonad.wp_pure
  ExactWPMonad.wp_bind ExactWPMonad.wp_map Function.comp_def

attribute [pvcgen_uniform] OracleComp.ProgramLogic.wp_query_uniform
  OracleComp.ProgramLogic.wp_HasQuery_query_uniform OracleComp.ProgramLogic.wp_uniformFin

attribute [pvcgen_wp] OracleComp.ProgramLogic.prEvent_eq_wp ExactWPMonad.wp_pure
  ExactWPMonad.wp_bind ExactWPMonad.wp_map ExactWPMonad.wp_ite ExactWPMonad.wp_dite
  OracleComp.ProgramLogic.wp_replicate_zero OracleComp.ProgramLogic.wp_replicate_succ
  OracleComp.ProgramLogic.wp_list_mapM_nil OracleComp.ProgramLogic.wp_list_mapM_cons
  OracleComp.ProgramLogic.wp_list_foldlM_nil OracleComp.ProgramLogic.wp_list_foldlM_cons
  OracleComp.Lower.wp_uniformSample_eq_tsum OracleComp.ProgramLogic.wp_query
  OracleComp.ProgramLogic.wp_HasQuery_query OracleComp.ProgramLogic.wp_liftM_query
  OracleComp.ProgramLogic.wp_monadLift_query OracleComp.ProgramLogic.wp_simulateQ_eq
  OracleComp.ProgramLogic.wp_simulateQ_run'_eq OracleComp.ProgramLogic.wp_liftComp
  Function.comp_def OracleComp.ProgramLogic.propInd_and OracleComp.ProgramLogic.wp_add
  OracleComp.ProgramLogic.wp_mul_const OracleComp.ProgramLogic.wp_const_mul
  OracleComp.ProgramLogic.wp_const

attribute [pvcgen_runs] loggingOracle.map_fst_run_simulateQ OracleComp.ProgramLogic.prEvent_eq_wp
  ExactWPMonad.wp_pure ExactWPMonad.wp_bind ExactWPMonad.wp_map Function.comp_def
  OracleComp.ProgramLogic.wp_run_simulateQ_loggingOracle
  OracleComp.ProgramLogic.wp_simulateQ_randomOracle_run'_eq_tableExtending
  OracleComp.tableExtending_empty

attribute [pvcgen_programs] StateT.run'_eq HasQuery.instOfMonadLift_query simulateQ_query
  OracleQuery.input_query OracleQuery.cont_query LawfulFunctor.id_map

attribute [pvcgen_finish] OracleComp.ProgramLogic.propInd_eq_ite tsum_bool
  Nat.card_eq_fintype_card Finset.filter_eq' tsum_fintype Finset.sum_ite_eq Finset.sum_ite_eq'
  Finset.filter_insert Finset.filter_singleton pow_succ one_div Fin.is_le

attribute [pvcgen_finish ↓] reindexSum reindexTsum

public meta section

open Lean Elab Tactic Meta

namespace OracleComp.ProgramLogic.Pvcgen

/-- The routes of `pvcgen`. Each goal tries them in the order of `routeOrder`. -/
inductive Route where
  | triple
  | pointwise
  | lower
  | compute
  | programs
  deriving BEq, Inhabited

/-- Every route, in the order in which `pvcgen` tries them on a goal that does not compare two
expectations (`routeOrder`). -/
def Route.all : List Route := [.triple, .pointwise, .lower, .compute, .programs]

/-- The keyword that selects a route. -/
def Route.keyword : Route → String
  | .triple => "triple"
  | .pointwise => "pointwise"
  | .lower => "lower"
  | .compute => "compute"
  | .programs => "programs"

/-- Whether a route passes a loop invariant to core `vcgen`. -/
def Route.takesInvariant : Route → Bool
  | .triple | .pointwise | .lower => true
  | .compute | .programs => false

/-- Laws of events used before routing: `1 = Pr{…}[…]` is `Pr{…}[…] = 1`, complements are
differences, and an equality in distribution is an equality of every expectation. -/
def events : TacticM (TSyntax `tactic) := `(tactic| (
  try rw [@eq_comm ENNReal 1]
  try simp only [pvcgen_events] at *
  try intro _))

/-- Core `vcgen` under the lower reading, with the pointwise rules when `pointwise` holds, and
with the loop invariant `inv?` when one is given. -/
def core (pointwise : Bool) (inv? : Option Term) : TacticM (TSyntax `tactic) := do
  let vc ← match inv? with
    | some t => `(tactic| vcgen (errorOnMissingSpec := false) invariants · $t)
    | none => `(tactic| vcgen (errorOnMissingSpec := false))
  let vc ← `(tactic| (set_option experimental.vcgen true in $vc:tactic))
  if pointwise then
    `(tactic| (open scoped OracleComp.Lower OracleComp.Lower.Pointwise in $vc:tactic))
  else
    `(tactic| (open scoped OracleComp.Lower in $vc:tactic))

/-- A triple about the run of a state or reader transformer becomes a triple about the
transformer program at its initial state. -/
def bridge : TacticM (TSyntax `tactic) := `(tactic| (
  open scoped OracleComp.Lower in
  try (simp only [pvcgen_bridge]
       first | rw [StateT.wp_run_eq] | rw [ReaderT.wp_run_eq])))

/-- An event of probability one as a core triple. -/
def oneTriple : TacticM (TSyntax `tactic) :=
  `(tactic| rw [← OracleComp.ProgramLogic.triple_propInd_self_iff_prEvent_eq_one])

/-- A lower bound on an event as a core triple. -/
def lowerTriple : TacticM (TSyntax `tactic) :=
  `(tactic| rw [← OracleComp.ProgramLogic.triple_propInd_self_iff_le_prEvent])

/-- An event of probability one, or a lower bound on an event, as a core triple. -/
def eventTriple : TacticM (TSyntax `tactic) := do
  `(tactic| first | $(← oneTriple):tactic | $(← lowerTriple):tactic)

/-- Events as expectations and triples as bounds on them, evaluated by the exact `wp` equations.
The structural equations run first, so that the finite averages of uniform draws apply before the
integral forms. -/
def compute : TacticM (TSyntax `tactic) := `(tactic| (
  try simp only [pvcgen_triple] at *
  try simp only [pvcgen_structure] at *
  try simp only [pvcgen_uniform] at *
  try simp only [pvcgen_wp] at *))

/-- Whole runs of the standard handlers rewritten into the programs they run: the output of a
logged run is the program (`loggingOracle.map_fst_run_simulateQ`, and
`wp_run_simulateQ_loggingOracle` for expectations), and a lazy random oracle is a uniform table
sampled up front (`wp_simulateQ_randomOracle_run'_eq_tableExtending`). An event goes to an
expectation in the same pass, after the program equations have rewritten the program it observes.
The pass fails when it rewrites nothing. -/
def runs : TacticM (TSyntax `tactic) := `(tactic| simp only [pvcgen_runs] at *)

/-- A comparison of expectations of one program as a comparison of postconditions on its
support; a sum of expectations of one program is first one expectation. -/
def compare : TacticM (TSyntax `tactic) := `(tactic| (
  try simp only [← OracleComp.ProgramLogic.wp_add]
  first
  | (apply OracleComp.ProgramLogic.wp_mono_of_support; intro _ _)
  | (apply OracleComp.ProgramLogic.wp_le_const_of_support; intro _ _)))

/-- Indicators compared pointwise, by cases on each event. -/
def cases : TacticM (TSyntax `tactic) := `(tactic| (
  classical
  simp only [OracleComp.ProgramLogic.propInd_eq_ite] at *
  first | (split_ifs <;> simp_all) | simp_all))

/-- Queries and simulations in their normal form, for the default simp set. -/
def programs : TacticM (TSyntax `tactic) := `(tactic| simp only [pvcgen_programs] at *)

/-! ## Goal shape

Each route begins with a step whose applicability can be read off the goal: core `vcgen` needs a
triple or a `wp` bound, the lowerings of events rewrite an occurrence of `prEvent`, the run
bridges rewrite `StateT.run` or `ReaderT.run`, and the handler runs rewrite a `simulateQ`.
`pvcgen` checks these before it runs the step, so that a route that cannot apply costs nothing. -/

/-- Whether core `vcgen` accepts the main goal. `vcgen` reads the program type off the goal after
unfolding reducible constants, and rejects a goal that is not a triple, a `wp` application or a
`⊑` bound on one (`Lean.Elab.Tactic.VCGen.inferProgType?`), but only after it has prepared the
goal for `grind`, which is costly on a large goal. The check copies core's; the *SymM Stability
Note* of `docs/agents/program-logic.md` says what to watch at a toolchain bump. -/
def vcgenApplies : TacticM Bool := withMainContext do
  let target ← Sym.unfoldReducible (← instantiateMVars (← getMainTarget))
  return (← Lean.Elab.Tactic.VCGen.inferProgType? target).isSome

/-- Whether the target of the main goal mentions one of the constants `names`, as it stands or
after unfolding reducible constants, the transparency at which `rw` matches. -/
def targetMentions (names : Array Name) : TacticM Bool := withMainContext do
  let mentions (e : Expr) := (e.find? fun e => e.isConst && names.contains e.constName!).isSome
  let target ← instantiateMVars (← getMainTarget)
  return mentions target || mentions (← Sym.unfoldReducible target)

/-- Whether the main goal is a lower bound `r ≤ e` whose bound `r` is itself an expectation or the
probability of an event: a comparison of two expectations, which the `compute` route compares
pointwise. -/
def comparesExpectations : TacticM Bool := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let_expr LE.le _ _ lhs _ := target | return false
  return (lhs.find? fun e => e.isConstOf ``prEvent || e.isConstOf ``Std.WP.wp ||
    e.isConstOf ``OracleComp.ProgramLogic.wp).isSome

/-! ## Attempts -/

/-- How a step ended: it closed every goal, left goals in the given state, or stopped at the
recursion limit, which `simp_all` reaches on hypotheses that rewrite into each other. -/
inductive Outcome where
  | closed
  | left (s : Tactic.SavedState)
  | recursionLimit

/-- Run `tac` on the main goal and report how it ended. A failure counts as leaving the goal as it
was; any runtime error other than the recursion limit, such as the heartbeat limit, is
rethrown. `tac` runs without error recovery, as an alternative of `first` does, so that an error
fails the attempt instead of admitting a goal. The info trees of the attempt are discarded, as
core's `try?` discards those of the tactics it tries. -/
def attempt (tac : TacticM Unit) : TacticM Outcome := do
  let s ← saveState
  tryCatchRuntimeEx
    (do
      withoutRecover tac
      if (← getGoals).isEmpty then return .closed
      let left ← saveState
      s.restore (restoreInfo := true)
      return .left left)
    fun ex => do
      if ex.isRuntime && !ex.isMaxRecDepth then throw ex
      s.restore (restoreInfo := true)
      return if ex.isMaxRecDepth then .recursionLimit else .left s

/-- Run `tac` on the main goal and keep the result only if it closes the goal. -/
def closes (tac : TacticM Unit) : TacticM Bool := do
  match ← attempt tac with
  | .closed => return true
  | _ => return false

/-! ## Finishing

Each route ends by finishing the goals it leaves. A goal that is logic over support statements, in
which every program is the argument of `support` and is not a bind, a return, a map, a sequence or
a conditional, goes to `grind` first: such a goal asks for first-order reasoning over facts about
opaque programs, which `grind` does with the `@[grind]` support lemmas and the hypotheses. Every
other goal, and a goal that `grind` does not close, goes to `simp`, which evaluates what is left
of its programs with the default simp set and closes the arithmetic of expectations: first without
the hypotheses, keeping its progress, then with them. -/

/-- Heads of programs that the finishing `simp` still evaluates. -/
def evaluableHeads : Array Name := #[``Bind.bind, ``Pure.pure, ``Functor.map, ``Seq.seq,
  ``SeqLeft.seqLeft, ``SeqRight.seqRight, ``ite, ``dite]

/-- Whether the program `p` is one that the finishing `simp` still evaluates: a bind, a return, a
map, a sequence, a conditional or a `match`. -/
def isEvaluable (env : Environment) (p : Expr) : Bool :=
  let p := p.headBeta.consumeMData
  evaluableHeads.any p.isAppOf || p.isLet ||
    match p.getAppFn with
    | .const n _ => Meta.isMatcherCore env n
    | _ => false

/-- The program `p` when `e` is its support, `support p`. -/
def supportProgram? (e : Expr) : Option Expr :=
  if e.isAppOf ``MonadAttach.support && e.getAppNumArgs ≥ 4 then some (e.getArg! 3) else none

/-- Whether `e` mentions the support of a program that the finishing `simp` still evaluates. -/
def hasEvaluableSupport (env : Environment) (e : Expr) : Bool :=
  (e.find? fun s => (supportProgram? s).any (isEvaluable env)).isSome

/-- Constants of programs and of their runs. -/
def programConsts : Array Name := evaluableHeads ++ #[``simulateQ, ``StateT.run, ``StateT.run',
  ``OptionT.run, ``OptionT.mk, ``ReaderT.run]

/-- Constants of expectations, events, sums and extended nonnegative reals. -/
def numericConsts : Array Name := #[``Std.WP.wp, ``OracleComp.ProgramLogic.wp, ``prEvent, ``tsum,
  ``Finset.sum, ``ENNReal]

/-- Whether the main goal is logic over support statements: a proposition about the support of
programs, with no expectation, event, sum or extended nonnegative real, in which every program is
the argument of `support` and is not one that the finishing `simp` still evaluates, and with no
hypothesis about the support of such a program. -/
def supportLogic : TacticM Bool := withMainContext do
  let env ← getEnv
  let target ← instantiateMVars (← getMainTarget)
  unless ← isProp target do return false
  unless (target.find? (supportProgram? · |>.isSome)).isSome do return false
  if (target.find? fun e => e.isConst && numericConsts.contains e.constName!).isSome then
    return false
  if hasEvaluableSupport env target then return false
  let outside := target.replace fun e =>
    if (supportProgram? e).isSome then some (mkConst ``True) else none
  if (outside.find? fun e => e.isConst && programConsts.contains e.constName!).isSome then
    return false
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    if hasEvaluableSupport env (← instantiateMVars decl.type) then return false
  return true

/-- The steps that every finish begins with: order notation, and independent draws swapped when
that closes the goal. -/
def finishPrep : TacticM (TSyntax `tactic) := `(tactic| (
  all_goals try simp only [Lean.Order.rel_eq_le] at *
  all_goals try (rw [OracleComp.ProgramLogic.wp_bind_bind_swap]; done)))

/-- Whether a hypothesis says that a type is empty, as `IsEmpty α` or `¬Nonempty α`. -/
def assumesEmpty : TacticM Bool := withMainContext do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let t := (← instantiateMVars decl.type).consumeMData
    if t.isAppOfArity ``IsEmpty 1 then return true
    if let some p := t.not? then
      if p.consumeMData.isAppOfArity ``Nonempty 1 then return true
  return false

/-- The finishing `simp`: the default simp set with the indicators, finite sums, filters of
explicit finite sets and reindexings of `pvcgen_finish`, first without the hypotheses and keeping
its progress, then with them, and last the quotients of a number by itself. Unless `empty`, the
default set's `IsEmpty.forall_iff` and `IsEmpty.exists_iff` are left out: each try synthesizes
`IsEmpty α`, and on a type with no such instance the search fails slowly. `empty` is for a goal
with a hypothesis that a type is empty (`assumesEmpty`), where they remove its quantifiers. -/
def finishSimp (empty : Bool) : TacticM (TSyntax `tactic) :=
  if empty then `(tactic| (
    all_goals try (classical simp [pvcgen_finish, add_comm])
    all_goals try (classical simp_all [pvcgen_finish])
    all_goals try (simp_all [ENNReal.div_self, ENNReal.mul_inv_cancel]; done)))
  else `(tactic| (
    all_goals try (classical
      simp [pvcgen_finish, add_comm, -IsEmpty.forall_iff, -IsEmpty.exists_iff])
    all_goals try (classical simp_all [pvcgen_finish, -IsEmpty.forall_iff, -IsEmpty.exists_iff])
    all_goals try (simp_all [ENNReal.div_self, ENNReal.mul_inv_cancel]; done)))

/-- Finish every goal: `grind` on logic over support statements (`supportLogic`), and the finishing
`simp` (`finishSimp`) on the other goals and on those that `grind` does not close. A sum is
reindexed along a bijection in its body (`reindexSum`, `reindexTsum`), so that the average of
`post (m ^^^ x)` over a uniform `x` is the average of `post x`. A filter of an explicit finite set
is evaluated element by element (`Finset.filter_insert`), so that the count
`{x ∈ {true, false} | p x}.card` of a `Bool` draw, the default simp set's form of its average, is
a number once each `p x` is decided. -/
def finish : TacticM Unit := do
  evalTactic (← finishPrep)
  let mut remaining : Array MVarId := #[]
  for g in ← getGoals do
    if ← g.isAssigned then continue
    setGoals [g]
    if ← supportLogic then
      if ← closes (evalTactic (← `(tactic| grind))) then continue
    evalTactic (← finishSimp (← assumesEmpty))
    remaining := remaining ++ (← getGoals)
  setGoals remaining.toList

/-! ## Routes -/

/-- Core `vcgen` on the main goal, as `core pointwise inv?`; fails at once on a goal that `vcgen`
rejects. -/
def runCore (pointwise : Bool) (inv? : Option Term) : TacticM Unit := do
  unless ← vcgenApplies do throwError "pvcgen: core vcgen does not apply to this goal"
  evalTactic (← core pointwise inv?)

/-- Fail unless every goal is closed. -/
def ensureClosed : TacticM Unit := do
  unless (← getUnsolvedGoals).isEmpty do throwError "pvcgen: goals remain"

/-- The run bridges, on a goal that runs a state or reader transformer. -/
def runBridge : TacticM Unit := do
  if ← targetMentions #[``StateT.run, ``ReaderT.run] then evalTactic (← bridge)

/-- The route `r`, other than `compute`, on the main goal with the loop invariant `inv?`; fails
unless it closes the goal. -/
def runRoute (r : Route) (inv? : Option Term) : TacticM Unit := do
  match r with
  | .triple =>
      runCore false inv?
  | .pointwise =>
      if ← targetMentions #[``prEvent] then evalTactic (← `(tactic| try $(← eventTriple):tactic))
      runBridge
      runCore true inv?
  | .lower =>
      unless ← targetMentions #[``prEvent] do throwError "pvcgen: no event to lower"
      evalTactic (← lowerTriple)
      runBridge
      runCore false inv?
  | .compute => throwError "pvcgen: the compute route runs through `computeRoute`"
  | .programs =>
      evalTactic (← programs)
      evalTactic (← `(tactic| simp))
      ensureClosed
      return
  finish
  ensureClosed

/-- The `compute` route on the main goal: the goal is evaluated once by the exact equations, and
then either finished by arithmetic or compared pointwise. When neither closes a goal that runs a
handler, its whole runs of standard handlers are rewritten (`runs`), and the result is evaluated
and finished. Returns whether the route closed the goal and, if not, the state that `pvcgen` leaves
when no route closes the goal: the goal evaluated and finished, or only evaluated when the finish
reaches the recursion limit. When the evaluation itself reaches it, there is no such state, and
`pvcgen` leaves the goal as it was. -/
def computeRoute : TacticM (Bool × Option Tactic.SavedState) := do
  let s₀ ← saveState
  let left? ← match ← attempt (do evalTactic (← compute)) with
    | .closed => return (true, none)
    | .recursionLimit => pure none
    | .left evaluated =>
        evaluated.restore
        match ← attempt (do finish) with
        | .closed => return (true, none)
        | .recursionLimit => pure (some evaluated)
        | .left finished =>
            evaluated.restore
            if ← closes (do evalTactic (← compare); evalTactic (← cases); ensureClosed) then
              return (true, none)
            pure (some finished)
  s₀.restore
  if ← targetMentions #[``simulateQ] then
    if ← closes (do
        evalTactic (← runs); evalTactic (← compute); finish; ensureClosed) then
      return (true, none)
  return (false, left?)

/-- Candidate bad events for a bound `Pr{let x ← oa}[p x] ≤ Pr{let x ← oa}[q x] + ε`: the
complement `fun x => ¬ A x` of the premise of each hypothesis `∀ x, A x → …`. Where the
hypothesis makes `p` imply `q` off the bad event, `p` exceeds `q` by at most its probability
(`prEvent_le_prEvent_add_prEvent_of_imp`). -/
def badEvents : TacticM (Array Term) := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  unless target.isAppOfArity ``LE.le 4 && (target.getArg! 3).isAppOfArity ``HAdd.hAdd 6 do
    return #[]
  let mut bads := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let bad? ← forallBoundedTelescope (← instantiateMVars decl.type) (some 2) fun xs _ => do
      let #[x, h] := xs | return none
      let premise ← inferType h
      unless (← isProp premise) && premise.containsFVar x.fvarId! do return none
      return some (← mkLambdaFVars #[x] (mkNot premise))
    if let some bad := bad? then
      bads := bads.push (← Term.exprToSyntax bad)
  return bads

/-- A bound `Pr{…}[p] ≤ Pr{…}[q] + ε` up to the bad event `bad`: `p` implies `q` off `bad`, by
the hypotheses, and the `compute` route bounds the probability of `bad` by `ε`. Fails unless both
close. -/
def upToBad (bad : Term) : TacticM Unit := do
  evalTactic (← `(tactic|
    refine (prEvent_le_prEvent_add_prEvent_of_imp _ (r := $bad) ?_).trans
      (add_le_add le_rfl ?_)))
  let [imp, bound] ← getGoals | throwError "pvcgen: unexpected goals in a bound up to bad"
  setGoals [imp]
  evalTactic (← `(tactic| (intro _ _ _; simp_all)))
  ensureClosed
  setGoals [bound]
  let (closed, _) ← computeRoute
  unless closed do throwError "pvcgen: the bad event is not bounded"

/-- What `pvcgen` does with a loop invariant when no route closes the goal: it leaves the
verification conditions of core `vcgen`. -/
def fallbackInv (inv : Term) : TacticM Unit := do
  let br ← bridge
  let one ← oneTriple
  let low ← lowerTriple
  let vcPointwise ← core true (some inv)
  let vc ← core false (some inv)
  evalTactic (← `(tactic| first
    | ($one:tactic; $br:tactic; $vcPointwise:tactic)
    | ($low:tactic; $br:tactic; $vc:tactic)
    | $vc:tactic))
  finish

/-- The replay text of the invariant `fun _ _ s => p s`, with `p s` reduced. -/
def invariantText (p : Expr) : MetaM String := do
  let .forallE _ dom _ _ ← whnf (← inferType p) | return s!"(fun _ _ s => ({← ppExpr p}) s)"
  let name := (← getLCtx).getUnusedName `s
  withLocalDeclD name dom fun s => do
    return s!"(fun _ _ {name} => {← ppExpr (p.beta #[s]).headBeta})"

/-- Candidate loop invariants for a triple about `List.foldlM f init l`, in core's form
`fun pref suff s => I s`: the postcondition of the goal, and the postcondition of each
hypothesis that concludes a triple about `f`. Each comes with the text that `pvcgen?` suggests
for it. -/
def foldlMInvariants : TacticM (Array (Term × String)) := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let some (_, comp, post) := tripleGoalParts? target | return #[]
  let comp ← instantiateMVars comp
  unless comp.isAppOfArity ``List.foldlM 7 do return #[]
  let body := (comp.getArg! 4).getAppFn
  let mut posts : Array Expr := #[post]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let post? ← forallTelescopeReducing (← instantiateMVars decl.type) fun xs ty => do
      let some (_, c, p) := tripleGoalParts? ty | return none
      unless c.getAppFn == body do return none
      if p.hasAnyFVar (fun fv => xs.any (·.fvarId! == fv)) then return none
      return some p
    if let some p := post? then
      unless ← posts.anyM (isDefEq · p) do
        posts := posts.push p
  posts.mapM fun p => do
    let t ← Term.exprToSyntax p
    let text ← invariantText p
    return (← `(fun _ _ s => $t s), text)

/-- Try one route on the main goal. Without an invariant, the `triple` route also tries the
candidate invariants of a `List.foldlM` loop, and the `compute` route the candidate bad events of
a bound up to bad. Returns the replay text of the route that closed the goal, and the state that
the `compute` route leaves when it does not close the goal. -/
def tryRoute (r : Route) (inv? : Option Term) :
    TacticM (Option String × Option Tactic.SavedState) := do
  if inv?.isSome && !r.takesInvariant then return (none, none)
  let text := s!"pvcgen {r.keyword}"
  if r == .compute then
    let (closed, left?) ← computeRoute
    if closed then return (some text, none)
    if inv?.isNone then
      for bad in ← badEvents do
        if ← closes (upToBad bad) then
          return (some text, none)
    return (none, left?)
  if ← closes (runRoute r inv?) then
    return (some text, none)
  if r == .triple && inv?.isNone then
    for (t, invText) in ← foldlMInvariants do
      if ← closes (runRoute r (some t)) then
        return (some s!"pvcgen triple inv {invText}", none)
  return (none, none)

/-- The order in which `pvcgen` tries the routes on the main goal: a comparison of two
expectations goes to `compute` before the routes that lower an event to a triple; every other
goal takes the routes in the order of `Route.all`. -/
def routeOrder : TacticM (List Route) := do
  if ← comparesExpectations then
    return [.triple, .compute, .pointwise, .lower, .programs]
  return Route.all

/-- The routes on the main goal, in the order of `routeOrder`. Returns the replay text of the route
that closed the goal, if one did, and otherwise the state that the `compute` route left. -/
def routes (inv? : Option Term) : TacticM (Option String × Option Tactic.SavedState) := do
  let mut left? := none
  for r in ← routeOrder do
    let (text?, l?) ← tryRoute r inv?
    if let some text := text? then
      return (some text, none)
    if l?.isSome then left? := l?
  return (none, left?)

/-! ## Splitting on two queries -/

/-- The two queries `(t, t')` of `e` when it looks up, at `t'`, a cache or a table updated at `t`:
`(c.cacheQuery t u) t'` or `Function.update f t v t'`. -/
def lookupQueries? (e : Expr) : Option (Expr × Expr) :=
  let args := e.getAppArgs
  match e.getAppFn with
  | .const ``OracleSpec.QueryCache.toFn _ =>
      if args.size == 4 && args[2]!.isAppOfArity ``OracleSpec.QueryCache.cacheQuery 6 then
        some (args[2]!.getArg! 4, args[3]!)
      else none
  | .proj ``OracleSpec.QueryCache 0 c =>
      if args.size == 1 && c.isAppOfArity ``OracleSpec.QueryCache.cacheQuery 6 then
        some (c.getArg! 4, args[0]!)
      else none
  | .const ``Function.update _ => if args.size == 7 then some (args[4]!, args[6]!) else none
  | _ => none

/-- A lookup in `e` whose two queries differ, mention no bound variable, and are not a pair in
`done`, in either order. -/
def findLookup? (done : Array (Expr × Expr)) (e : Expr) : Option (Expr × Expr) := do
  let s ← e.find? fun s => match lookupQueries? s with
    | some (t, t') =>
        !t.hasLooseBVars && !t'.hasLooseBVars && t != t' &&
          !done.any fun (a, b) => (a == t && b == t') || (a == t' && b == t)
    | none => false
  lookupQueries? s

/-- The queries of a cache lookup that the main goal makes once evaluated, and that are not a pair
in `done`. The evaluated goal is `left?`, the state that the `compute` route left, or else the goal
evaluated and finished here. The goal itself is left as it was. -/
def nextLookup? (left? : Option Tactic.SavedState) (done : Array (Expr × Expr)) :
    TacticM (Option (Expr × Expr)) := do
  let s ← saveState
  let found ← tryCatchRuntimeEx
    (do
      match left? with
      | some left => left.restore
      | none => withoutRecover do evalTactic (← compute); finish
      let [g] ← getGoals | return none
      return findLookup? done (← instantiateMVars (← g.getType)))
    fun ex => do
      if ex.isRuntime && !ex.isMaxRecDepth then throw ex
      return none
  s.restore (restoreInfo := true)
  return found

/-- Split the main goal on whether the queries `t'` and `t` are equal. The equal case substitutes
one for the other, after generalizing `t'` to a variable when neither is one: the type of an
answer depends on its query, so a rewrite must change every occurrence at once. The other case
records the difference in both orientations, so that a lookup rewrites whichever query it is made
at. -/
def splitQueries (t t' : Expr) : TacticM Unit := withMainContext do
  let t ← Term.exprToSyntax t
  let t' ← Term.exprToSyntax t'
  evalTactic (← `(tactic| (
    rcases eq_or_ne $t' $t with h | h
    all_goals first
      | subst h
      | have h' := Ne.symm h
      | (generalize $t' = x at h ⊢; subst h)
      | skip)))

/-- `pvcgen` by the routes on the main goal, or else by a split on the queries of a cache lookup
that the evaluated goal makes, with each case closed in the same way, up to `fuel` nested splits.
The pairs in `done` have been split on already. Restores the state unless the goal is closed.
Returns the replay text if the goal is closed, and otherwise the state that the `compute` route
left on the main goal. -/
partial def routesOrSplit (inv? : Option Term) (fuel : Nat) (done : Array (Expr × Expr)) :
    TacticM (Option String × Option Tactic.SavedState) := do
  let (text?, left?) ← routes inv?
  if text?.isSome then return (text?, none)
  if fuel == 0 then return (none, left?)
  let some (t, t') ← nextLookup? left? done | return (none, left?)
  let s ← saveState
  try
    withoutRecover <| splitQueries t t'
    for g in ← getGoals do
      setGoals [g]
      if (← routesOrSplit inv? (fuel - 1) (done.push (t, t'))).1.isNone then failure
    setGoals []
    return (some "pvcgen", none)
  catch _ =>
    s.restore (restoreInfo := true)
    return (none, left?)

/-- `pvcgen` on the main goal. With a route, only that route is tried, and it must close the
goal. Returns the replay text of the route that closed the goal, if one did. -/
def runOnMain (route? : Option Route) (inv? : Option Term) : TacticM (Option String) := do
  evalTactic (← events)
  if (← getGoals).isEmpty then return some "pvcgen"
  match route? with
  | some r =>
      if inv?.isSome && !r.takesInvariant then
        throwError "pvcgen {r.keyword}: this route takes no loop invariant"
      let (some text, _) ← tryRoute r inv?
        | throwError "pvcgen {r.keyword}: this route does not close the goal"
      return some text
  | none =>
      let (text?, left?) ← routesOrSplit inv? 2 #[]
      if let some text := text? then
        return some text
      match inv?, left? with
      | some inv, _ =>
          let s ← saveState
          tryCatchRuntimeEx (fallbackInv inv) fun ex => do
            unless ex.isMaxRecDepth do throw ex
            s.restore
            evalTactic (← compute)
      | none, some left => left.restore
      | none, none => pure ()
      return none

/-- `pvcgen` on every goal, one at a time. Returns the replay text for each goal, if a route
closed it. -/
def run (route? : Option Route) (inv? : Option Term) : TacticM (Array (Option String)) := do
  let mut remaining : Array MVarId := #[]
  let mut texts := #[]
  for g in ← getGoals do
    if ← g.isAssigned then continue
    setGoals [g]
    texts := texts.push (← runOnMain route? inv?)
    remaining := remaining ++ (← getGoals)
  setGoals remaining.toList
  return texts

/-- The keyword of a route, from the syntax that selects it. -/
partial def firstAtom : Syntax → Option String
  | .atom _ v => some v
  | .node _ _ args => args.findSome? firstAtom
  | _ => none

/-- The route that a keyword selects. -/
def Route.ofKeyword? (s : String) : Option Route :=
  Route.all.find? (·.keyword == s)

end OracleComp.ProgramLogic.Pvcgen

/-- A route of `pvcgen`; see `pvcgen`. -/
syntax pvcgenRoute := &"triple" <|> &"pointwise" <|> &"lower" <|> &"compute" <|> &"programs"

/-- `pvcgen` closes a unary goal about an `OracleComp` computation: a triple `⦃pre⦄ oa ⦃post⦄`, a
bound `pre ≤ wp oa post`, or a goal about event probabilities such as `Pr{let x ← oa}[p x] = 1`,
`r ≤ Pr{let x ← oa}[p x]`, an equality of two events, or `oa =ᵈ ob`. It hands the goal to core
`vcgen` as a triple, or evaluates it with the exact `wp` equations. Each goal takes the first of
these routes that closes it, in this order, except that a comparison of two expectations tries
`compute` before `pointwise` and `lower`:

* `triple`: core `vcgen` on the triple as stated. A `List.foldlM` loop without an invariant tries
  the postcondition of the goal, and that of each hypothesis about the loop body, as the
  invariant.
* `pointwise`: an event of probability one, or a lower bound on an event, as a core triple,
  stepped with the pointwise rules of the lower reading.
* `lower`: a lower bound on an event as a core triple, stepped with the exact rules.
* `compute`: events as expectations, evaluated by the exact `wp` equations; a comparison of two
  expectations of one program is compared pointwise on its support. A logged run, or a run of
  the lazy random oracle, is rewritten into the program it runs when evaluation alone does not
  close the goal. A bound `Pr{…}[p] ≤ Pr{…}[q] + ε` tries the complement of the premise of each
  hypothesis `∀ x, A x → …` as a bad event off which `p` implies `q`.
* `programs`: queries and simulations put in normal form for `simp`.

A finish closes what each route leaves: `grind` a statement of logic about the support of opaque
programs, and a finishing `simp` the arithmetic, reindexing a sum along a bijection that it finds
in the body, such as `k ↦ m ^^^ k`. If no route closes the goal and the
evaluated goal looks up a cache at a query other than the one stored there, `pvcgen` splits on
whether the two queries are equal and tries the routes on each case, up to two nested splits.
Otherwise it leaves the goal as far as evaluation takes it. `pvcgen` acts on every goal.

Variants:
* `pvcgen r`, for a route `r` above, tries only that route, which must close the goal.
* `pvcgen inv I` passes the loop invariant `I` to core `vcgen`, in core's form: a function of
  the prefix and suffix of the list, the loop state and, under `StateT`, the program state, such
  as `fun pref suff s => I s` for `List.foldlM`. If no route closes the goal, it leaves the
  verification conditions that core `vcgen` cannot close. `pvcgen r inv I` combines the two for
  the routes `triple`, `pointwise` and `lower`.
* `pvcgen using cut` lowers an event to a triple, splits the bind of the triple with the
  intermediate postcondition `cut` (`triple_bind`), and runs `pvcgen` on both goals.
* `pvcgen?` runs `pvcgen` and suggests the route that closed each goal, as `pvcgen r` or
  `pvcgen triple inv I`. -/
syntax (name := pvcgen) "pvcgen" (ppSpace pvcgenRoute)? (ppSpace &"inv" ppSpace term)? : tactic
@[inherit_doc pvcgen, tactic_alt pvcgen]
syntax (name := pvcgenUsing) "pvcgen" " using " term : tactic
@[inherit_doc pvcgen, tactic_alt pvcgen]
syntax (name := pvcgenQuestion) "pvcgen?" : tactic

namespace OracleComp.ProgramLogic.Pvcgen

/-- Elaborate `pvcgen`, `pvcgen r`, `pvcgen inv I` and `pvcgen r inv I`. -/
@[tactic pvcgen] def evalPvcgen : Tactic := fun stx => do
  let route? ← if stx[1].getNumArgs == 0 then pure none else
    match (firstAtom stx[1]).bind Route.ofKeyword? with
    | some route => pure (some route)
    | none => throwErrorAt stx[1] "pvcgen: unknown route"
  let inv? : Option Term := if stx[2].getNumArgs < 2 then none else some ⟨stx[2][1]⟩
  discard <| run route? inv?

/-- Elaborate `pvcgen using cut`. -/
@[tactic pvcgenUsing] def evalPvcgenUsing : Tactic := fun stx => do
  let cut : Term := ⟨stx[2]⟩
  evalTactic (← events)
  let ev ← eventTriple
  evalTactic (← `(tactic|
    ((try $ev:tactic); refine OracleComp.ProgramLogic.triple_bind (cut := $cut) ?_ ?_)))
  discard <| run none none

/-- Elaborate `pvcgen?`. -/
@[tactic pvcgenQuestion] def evalPvcgenQuestion : Tactic := fun _ => do
  let texts ← run none none
  if texts.isEmpty || texts.any Option.isNone then
    logInfo "pvcgen?: no route closes every goal"
    return
  let lines := texts.filterMap id
  let suggestion := if lines.size == 1 then lines[0]!
    else String.intercalate "\n" (lines.toList.map ("· " ++ ·))
  addTryThisTextSuggestion (← getRef) suggestion

end OracleComp.ProgramLogic.Pvcgen

end
