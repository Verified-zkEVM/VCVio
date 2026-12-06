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
public meta import VCVio.ProgramLogic.Tactics.Common.Core
public meta import VCVio.ProgramLogic.Tactics.Common.Suggestions

/-!
# `pvcgen`

`pvcgen` closes unary goals about `OracleComp` computations by putting them into the forms that
core `Std.WP` handles, and then using core's tools: core `vcgen` with the specifications of the
lower reading (`VCVio.ProgramLogic.Unary.WP.LowerSpecs`), and the exact `wp` equations of the
interpretation. It keeps no rule registry and no stepper of its own.

Each goal takes the first of these routes that closes it:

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
  becomes a comparison of their postconditions on its support (`wp_mono_of_support`). A whole
  run of a standard handler is first rewritten into the program it runs, when the library
  relates the two (`Unary/HandlerRuns.lean`): a logged run is the program, and a lazy random
  oracle is a table sampled up front. A bound `Pr{…}[p] ≤ Pr{…}[q] + ε` up to bad takes the
  complement of the premise of a hypothesis `∀ x, A x → …` as the bad event
  (`prEvent_le_prEvent_add_prEvent_of_imp`), and evaluates its probability.
* **`programs`.** Queries and simulations in their normal form, for the default simp set.

Before routing, an equality in distribution becomes an equality of every expectation
(`evalDistEq_iff_forall_wp_eq`). In the event routes, the run of a `StateT` or `ReaderT` program
is handed back to the transformer (`StateT.wp_run_eq`, `ReaderT.wp_run_eq`), so that core
`vcgen` steps the transformer program with its own rules. A finishing `simp` closes the
arithmetic that remains, uses `wp_bind_bind_swap` for independent draws, and reindexes a sum along
a bijection in its body (`reindexSum`, `reindexTsum`), so that the average of `post (m ^^^ k)`
over a uniform `k` is the average of `post k`.

When no route closes a goal that, once evaluated, looks up a cache at a query other than the one
stored there, `(c.cacheQuery t u) t'` or `Function.update f t v t'`, `pvcgen` splits on whether
`t' = t` and tries the routes on each case, as a reader does for a random oracle asked twice. The
cases split again, up to two nested splits.
-/

public meta section

open Lean Elab Tactic Meta

namespace OracleComp.ProgramLogic.Pvcgen

/-- The routes of `pvcgen`, in the order in which it tries them. -/
inductive Route where
  | triple
  | pointwise
  | lower
  | compute
  | programs
  deriving BEq, Inhabited

/-- Every route, in the order in which `pvcgen` tries them. -/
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
  try simp only [OracleComp.prEvent_not_eq_one_sub,
    OracleComp.ProgramLogic.evalDistEq_iff_forall_wp_eq] at *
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
  try (simp only [OracleComp.ProgramLogic.Triple, Std.WP.Triple.iff, ExactWPMonad.wp_map]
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
  try simp only [OracleComp.ProgramLogic.Triple, Std.WP.Triple.iff, Lean.Order.rel_eq_le] at *
  try simp only [OracleComp.ProgramLogic.prEvent_eq_wp, ExactWPMonad.wp_pure,
    ExactWPMonad.wp_bind, ExactWPMonad.wp_map, Function.comp_def] at *
  try simp only [OracleComp.ProgramLogic.wp_query_uniform,
    OracleComp.ProgramLogic.wp_HasQuery_query_uniform, OracleComp.ProgramLogic.wp_uniformFin] at *
  try simp only [OracleComp.ProgramLogic.prEvent_eq_wp, ExactWPMonad.wp_pure,
    ExactWPMonad.wp_bind, ExactWPMonad.wp_map, ExactWPMonad.wp_ite, ExactWPMonad.wp_dite,
    OracleComp.ProgramLogic.wp_replicate_zero, OracleComp.ProgramLogic.wp_replicate_succ,
    OracleComp.ProgramLogic.wp_list_mapM_nil, OracleComp.ProgramLogic.wp_list_mapM_cons,
    OracleComp.ProgramLogic.wp_list_foldlM_nil, OracleComp.ProgramLogic.wp_list_foldlM_cons,
    OracleComp.Lower.wp_uniformSample_eq_tsum, OracleComp.ProgramLogic.wp_query,
    OracleComp.ProgramLogic.wp_HasQuery_query, OracleComp.ProgramLogic.wp_liftM_query,
    OracleComp.ProgramLogic.wp_monadLift_query, OracleComp.ProgramLogic.wp_simulateQ_eq,
    OracleComp.ProgramLogic.wp_simulateQ_run'_eq, OracleComp.ProgramLogic.wp_liftComp,
    Function.comp_def, OracleComp.ProgramLogic.propInd_and, OracleComp.ProgramLogic.wp_add,
    OracleComp.ProgramLogic.wp_mul_const, OracleComp.ProgramLogic.wp_const_mul,
    OracleComp.ProgramLogic.wp_const] at *))

/-- Whole runs of the standard handlers rewritten into the programs they run: the output of a
logged run is the program (`loggingOracle.map_fst_run_simulateQ`, and
`wp_run_simulateQ_loggingOracle` for expectations), and a lazy random oracle is a uniform table
sampled up front (`wp_simulateQ_randomOracle_run'_eq_tableExtending`). An event goes to an
expectation in the same pass, after the program equations have rewritten the program it observes.
The pass fails when it rewrites nothing. -/
def runs : TacticM (TSyntax `tactic) := `(tactic| (
  simp only [loggingOracle.map_fst_run_simulateQ, OracleComp.ProgramLogic.prEvent_eq_wp,
    ExactWPMonad.wp_pure, ExactWPMonad.wp_bind, ExactWPMonad.wp_map, Function.comp_def,
    OracleComp.ProgramLogic.wp_run_simulateQ_loggingOracle,
    OracleComp.ProgramLogic.wp_simulateQ_randomOracle_run'_eq_tableExtending,
    OracleComp.tableExtending_empty] at *))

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
def programs : TacticM (TSyntax `tactic) := `(tactic| (
  simp only [StateT.run'_eq, HasQuery.instOfMonadLift_query, simulateQ_query,
    OracleQuery.input_query, OracleQuery.cont_query, id_map] at *))

/-- The arithmetic left by any route: order notation, independent draws, indicators and finite
sums, first without the hypotheses and then with them, and last the quotients of a number by
itself. A sum is reindexed along a bijection in its body (`reindexSum`, `reindexTsum`), so that
the average of `post (m ^^^ x)` over a uniform `x` is the average of `post x`. -/
def finish : TacticM (TSyntax `tactic) := `(tactic| (
  all_goals try simp only [Lean.Order.rel_eq_le] at *
  all_goals try (rw [OracleComp.ProgramLogic.wp_bind_bind_swap]; done)
  all_goals try (classical
    simp [OracleComp.ProgramLogic.propInd_eq_ite, tsum_bool, Nat.card_eq_fintype_card,
      Finset.filter_eq', tsum_fintype, Finset.sum_ite_eq, Finset.sum_ite_eq', pow_succ,
      one_div, Fin.is_le, add_comm, ↓reindexSum, ↓reindexTsum]; done)
  all_goals try (classical
    simp_all [OracleComp.ProgramLogic.propInd_eq_ite, tsum_bool, Nat.card_eq_fintype_card,
      Finset.filter_eq', tsum_fintype, Finset.sum_ite_eq, Finset.sum_ite_eq', pow_succ,
      one_div, Fin.is_le, ↓reindexSum, ↓reindexTsum])
  all_goals try (simp_all [ENNReal.div_self, ENNReal.mul_inv_cancel]; done)))

/-- The tactic of a route that must close the goal, with the loop invariant `inv?`. -/
def routeTactic (r : Route) (inv? : Option Term) : TacticM (TSyntax `tactic) := do
  let fin ← finish
  let br ← bridge
  match r with
  | .triple => `(tactic| ($(← core false inv?):tactic; $fin:tactic; done))
  | .pointwise =>
      let ev ← eventTriple
      let vc ← core true inv?
      `(tactic| ((try $ev:tactic); $br:tactic; $vc:tactic; $fin:tactic; done))
  | .lower =>
      let ev ← lowerTriple
      let vc ← core false inv?
      `(tactic| ($ev:tactic; $br:tactic; $vc:tactic; $fin:tactic; done))
  | .compute =>
      let ev ← compute
      let cmp ← compare
      let cs ← cases
      let rn ← runs
      `(tactic| first
        | ($ev:tactic; $fin:tactic; done)
        | ($ev:tactic; $cmp:tactic; $cs:tactic; done)
        | ($rn:tactic; $ev:tactic; $fin:tactic; done))
  | .programs => `(tactic| ($(← programs):tactic; simp; done))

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
the hypotheses, and the `compute` route bounds the probability of `bad` by `ε`. -/
def upToBad (bad : Term) : TacticM (TSyntax `tactic) := do
  `(tactic| (
    refine (prEvent_le_prEvent_add_prEvent_of_imp _ (r := $bad) ?_).trans
      (add_le_add le_rfl ?_)
    · intro _ _ _; simp_all
    · $(← routeTactic .compute none):tactic))

/-- What `pvcgen` does when no route closes the goal: it evaluates the goal as far as the exact
equations take it, or, with a loop invariant, leaves the verification conditions of core
`vcgen`. -/
def fallback (inv? : Option Term) : TacticM (TSyntax `tactic) := do
  let fin ← finish
  match inv? with
  | none => `(tactic| ((try $(← compute):tactic); $fin:tactic))
  | some _ =>
      let br ← bridge
      let one ← oneTriple
      let low ← lowerTriple
      let vcPointwise ← core true inv?
      let vc ← core false inv?
      `(tactic| ((first
        | ($one:tactic; $br:tactic; $vcPointwise:tactic)
        | ($low:tactic; $br:tactic; $vc:tactic)
        | $vc:tactic); $fin:tactic))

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

/-- Run `tac` on the main goal and keep the result only if it closes the goal. A failure, or the
recursion limit, which `simp_all` reaches on hypotheses that rewrite into each other, counts as
not closing it. -/
def closes (tac : TSyntax `tactic) : TacticM Bool := do
  let s ← saveState
  tryCatchRuntimeEx
    (do
      evalTactic tac
      if (← getGoals).isEmpty then return true
      s.restore
      return false)
    fun ex => do
      if ex.isRuntime && !ex.isMaxRecDepth then throw ex
      s.restore
      return false

/-- Try one route on the main goal. Without an invariant, the `triple` route also tries the
candidate invariants of a `List.foldlM` loop, and the `compute` route the candidate bad events of
a bound up to bad. Returns the replay text of the route that closed the goal. -/
def tryRoute (r : Route) (inv? : Option Term) : TacticM (Option String) := do
  if inv?.isSome && !r.takesInvariant then return none
  if ← closes (← routeTactic r inv?) then
    return some s!"pvcgen {r.keyword}"
  if r == .triple && inv?.isNone then
    for (t, text) in ← foldlMInvariants do
      if ← closes (← routeTactic r (some t)) then
        return some s!"pvcgen triple inv {text}"
  if r == .compute && inv?.isNone then
    for bad in ← badEvents do
      if ← closes (← upToBad bad) then
        return some "pvcgen compute"
  return none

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

/-- The queries of a cache lookup that the main goal makes once evaluated as far as `fallback`
takes it, and that are not a pair in `done`. The goal itself is left as it was. -/
def nextLookup? (done : Array (Expr × Expr)) : TacticM (Option (Expr × Expr)) := do
  let s ← saveState
  let found ← tryCatchRuntimeEx
    (do
      evalTactic (← fallback none)
      let [g] ← getGoals | return none
      return findLookup? done (← instantiateMVars (← g.getType)))
    fun ex => do
      if ex.isRuntime && !ex.isMaxRecDepth then throw ex
      return none
  s.restore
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
The pairs in `done` have been split on already. Restores the state and returns `none` unless the
goal is closed. -/
partial def routesOrSplit (inv? : Option Term) (fuel : Nat) (done : Array (Expr × Expr)) :
    TacticM (Option String) := do
  for r in Route.all do
    if let some text ← tryRoute r inv? then
      return some text
  if fuel == 0 then return none
  let some (t, t') ← nextLookup? done | return none
  let s ← saveState
  try
    splitQueries t t'
    for g in ← getGoals do
      setGoals [g]
      if (← routesOrSplit inv? (fuel - 1) (done.push (t, t'))).isNone then failure
    setGoals []
    return some "pvcgen"
  catch _ =>
    s.restore
    return none

/-- `pvcgen` on the main goal. With a route, only that route is tried, and it must close the
goal. Returns the replay text of the route that closed the goal, if one did. -/
def runOnMain (route? : Option Route) (inv? : Option Term) : TacticM (Option String) := do
  evalTactic (← events)
  if (← getGoals).isEmpty then return some "pvcgen"
  match route? with
  | some r =>
      if inv?.isSome && !r.takesInvariant then
        throwError "pvcgen {r.keyword}: this route takes no loop invariant"
      let some text ← tryRoute r inv?
        | throwError "pvcgen {r.keyword}: this route does not close the goal"
      return some text
  | none =>
      if let some text ← routesOrSplit inv? 2 #[] then
        return some text
      let s ← saveState
      tryCatchRuntimeEx (evalTactic (← fallback inv?)) fun ex => do
        unless ex.isMaxRecDepth do throw ex
        s.restore
        evalTactic (← `(tactic| try $(← compute):tactic))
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
these routes that closes it:

* `triple`: core `vcgen` on the triple as stated. A `List.foldlM` loop without an invariant tries
  the postcondition of the goal, and that of each hypothesis about the loop body, as the
  invariant.
* `pointwise`: an event of probability one, or a lower bound on an event, as a core triple,
  stepped with the pointwise rules of the lower reading.
* `lower`: a lower bound on an event as a core triple, stepped with the exact rules.
* `compute`: events as expectations, evaluated by the exact `wp` equations; a comparison of two
  expectations of one program is compared pointwise on its support. A logged run, or a run of
  the lazy random oracle, is first rewritten into the program it runs. A bound
  `Pr{…}[p] ≤ Pr{…}[q] + ε` tries the complement of the premise of each hypothesis
  `∀ x, A x → …` as a bad event off which `p` implies `q`.
* `programs`: queries and simulations put in normal form for `simp`.

A finishing `simp` closes the arithmetic that each route leaves, and reindexes a sum along a
bijection that it finds in the body, such as `k ↦ m ^^^ k`. If no route closes the goal and the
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
