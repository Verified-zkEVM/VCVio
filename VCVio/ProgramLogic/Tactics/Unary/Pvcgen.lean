/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.NotationCore
public import VCVio.ProgramLogic.Unary.HandlerRuns
public import VCVio.ProgramLogic.Unary.WP.LowerSpecs
public import VCVio.ProgramLogic.Unary.WP.NecessarySpecs
public import VCVio.ProgramLogic.Unary.WP.Run
public import ToMathlib.Tactic.Simproc.ReindexSum
public import VCVio.ProgramLogic.Tactics.Unary.PvcgenAttr
public import VCVio.OracleComp.SimSemantics.Append.Core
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

* **`support`.** `∀ x ∈ support oa, p x`, or the same over `finSupport oa`, is `wp oa p ⊥` in the
  necessary reading (`OracleComp.Necessary.wp_iff_forall_support`), and so are
  `∀ x, CanReturn oa x → p x`, `AllOutputs p oa` and `support oa ⊆ s`, by definition. Core `vcgen`
  steps it with that reading's rules, and proves the code after a conditional once (`vcgen +jp`):
  its condition assumes the disjunction of the branches, so a program with `n` conditionals in
  sequence leaves `n` disjunctions, not `2ⁿ` conditions. A program that `vcgen` has no rule for is
  replaced by its support, as passing `OracleComp.Necessary.Spec.ofSupport` for it would, and an
  optional or exceptional result is split by its constructors. The finish closes the conditions it
  can, and `grind`, which splits a disjunction only as it needs to, those that remain. If some are
  still open, `pvcgen` tries no later route, since the finish has already simplified
  each condition. It also tries the finishing `simp` once on the goal as stated. For a bind
  starting with a call indexed by `simp`, it tries this first, while the call is visible.
  On failure it leaves the conditions, with bound variables named as in the program.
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

Before routing, the laws of the simp set `pvcgen_events` rewrite the goal and the hypotheses,
keeping the `have` that the `do` notation binds the code after a conditional with: an
equality in distribution becomes an equality of every expectation (`evalDistEq_iff_forall_wp_eq`),
and the mass `𝒟[p <$> oa] {True}` becomes `Pr{let x ← oa}[p x]` (`prEvent_eq_evalDist_map`). When
the goal or a hypothesis mentions `OptionT`, the laws of the simp set `pvcgen_optionT` then read
the event of an `OptionT` program as the expectation of its indicator in the lower reading, with an
absent result counted `0` (`prEvent_OptionT_eq_wp`), and step it through the transformer to the
`OracleComp` programs it runs (`wp_OptionT_bind`, `wp_OptionT_liftM`, `wp_OptionT_mk`, …). In the
event routes, the run of a `StateT` or `ReaderT` program is handed back to the transformer
(`StateT.wp_run_eq`, `ReaderT.wp_run_eq`), so that core `vcgen` steps the transformer program with
its own rules. Each route ends with a finish (*Finishing* below): `grind` for logic over support
statements whose programs are opaque, and otherwise a finishing `simp` that closes the arithmetic
that remains, uses `wp_bind_bind_swap` for independent draws, evaluates a filter of an explicit
finite set such as the outputs `{true, false}` of a `Bool` draw, and reindexes a sum along a
bijection in its body (`reindexSum`, `reindexTsum`), so that the average of `post (m ^^^ k)` over
a uniform `k` is the average of `post k`. A goal that the finishing `simp` leaves with a
conditional on a free condition, such as `(if b = true then n else 0) < 5` for a value that a
program returns, and that mentions no expectation, event, sum or extended nonnegative real, is
split on its conditions and closed by `simp_all` in each case.

When no route closes a goal that, once evaluated, looks up a cache at a query other than the one
stored there, `(c.cacheQuery t u) t'` or `Function.update f t v t'`, `pvcgen` splits on whether
`t' = t` and tries the routes on each case, as a reader does for a random oracle asked twice. The
cases split again, up to two nested splits.

The routes read `wp` in three ways. In the necessary reading `wp oa p ⊥` is a proposition, that `p`
holds on the support of `oa`. In the exact reading `wp oa f` is the expectation of `f`, and an event
`Pr{let x ← oa}[p x]` is the expectation `wp oa 𝟙⟦p ·⟧` (`prEvent_eq_wp_propInd`). In the lower
reading `Pr{…}[p] = 1` and `r ≤ Pr{…}[p]` are the triples `⦃1⦄ oa ⦃𝟙⟦p ·⟧⦄` and `⦃r⦄ oa ⦃𝟙⟦p ·⟧⦄`.
The readings meet at probability one: under uniform answers, an event has probability one exactly
when it holds on the support (`OracleComp.prEvent_eq_one_iff`), and the necessary `wp` of `p` holds
exactly when the expectation of its indicator is one
(`OracleComp.WP.Coherence.wp_qual_iff_wp_prob_indicator_eq_one`). No route uses PolyFun's angelic
reading (`MonadAttach.toWPMonadAngelic`), in which `wp oa p ⊥` says that `p` holds at some
possible output.

A route starts only when its first step applies to the goal (see *Goal shape* below), so a route
that cannot apply costs nothing. If neither a route nor a split closes the goal, `pvcgen` leaves
the conditions that the `support` route could not close, on a support goal, and otherwise the state
that the `compute` route reached, with the expectations and triples of indicators in the goal and
the hypotheses read back as events by the simp set `wp_to_prEvent` (`Pr{let x ← oa}[p x]` for
`wp oa 𝟙⟦p ·⟧`), so that lemmas about `Pr` apply to what it leaves.

`pvcgen [h, foo, ← bar]` takes arguments in the form of `simp [...]` and core `vcgen [...]`:
lemmas, hypotheses, definitions to unfold, `←` and `↓` lemmas, `*` and erasures `-foo`. Before
routing, the goal and the hypotheses are rewritten with them and the laws of events, as by
`simp only [pvcgen_events, ...] at *`, except that a hypothesis among them is not rewritten by
itself, which would make it `True`. Core `vcgen` receives them as written, so that a triple
among them is a specification for its program and an equation rewrites the program. Every `simp`
and `simp_all` that runs with the default simp set receives them too. While `pvcgen` runs, the
default simp set also holds the lemmas of the simp set `pvcgen_simp`: program equations that are
not global `@[simp]` lemmas, such as `QueryImpl.simulateQ_add_liftM_left`.

Each fixed list of lemmas that a step rewrites with is a simp set
(`VCVio.ProgramLogic.Tactics.Unary.PvcgenAttr`), registered below. A set is indexed once, when its
lemmas are registered, whereas a list of lemmas in a tactic is elaborated again by every call, and
`pvcgen` makes many calls on every route it tries.
-/

/-! ## Simp sets -/

/- `simulateQ (impl₁ + impl₂)` of a lifted program is a simulation by one summand. The lemmas are
not `@[simp]`, because they change a normal form that other proofs rely on. -/
attribute [pvcgen_simp] QueryImpl.simulateQ_add_liftM_left QueryImpl.simulateQ_add_liftM_right

/- The laws of events that `pvcgen` applies before routing. -/
attribute [pvcgen_events] OracleComp.prEvent_not_eq_one_sub
  SampleableType.prEvent_uniformSample_prod
  OracleComp.ProgramLogic.evalDistEq_iff_forall_wp_eq
attribute [pvcgen_events ←] prEvent_eq_evalDist_map

/- The event of an `OptionT` program as an expectation, stepped through the transformer down to
the `OracleComp` programs it runs, where an optional result contributes the indicator of
`o.elim False p`. -/
attribute [pvcgen_optionT] OracleComp.ProgramLogic.prEvent_OptionT_eq_wp
  OracleComp.Lower.wp_OptionT_bind OracleComp.Lower.wp_OptionT_pure
  OracleComp.Lower.wp_OptionT_failure OracleComp.Lower.wp_OptionT_map
  OracleComp.Lower.wp_OptionT_monadLift OracleComp.Lower.wp_OptionT_lift
  OracleComp.Lower.wp_OptionT_liftM OracleComp.Lower.wp_OptionT_mk
attribute [pvcgen_optionT ←] OracleComp.ProgramLogic.propInd_option_elim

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

/- The laws that read what `pvcgen` leaves as events. A bind is reassembled before its
continuation is read, so that nested expectations become the event of one program. -/
attribute [wp_to_prEvent] OracleComp.ProgramLogic.wp_punit_eq_wp
  OracleComp.ProgramLogic.wp_mul_const OracleComp.ProgramLogic.wp_const_mul
  OracleComp.ProgramLogic.triple_propInd_iff_le_prEvent
  OracleComp.ProgramLogic.triple_propInd_iff_prEvent_eq_one
  OracleComp.ProgramLogic.triple_propInd_self_iff_le_prEvent
  OracleComp.ProgramLogic.triple_propInd_self_iff_prEvent_eq_one
attribute [wp_to_prEvent ←] OracleComp.ProgramLogic.prEvent_eq_wp_propInd
  OracleComp.ProgramLogic.prEvent_eq_wp_indicator OracleComp.ProgramLogic.propInd_option_elim
attribute [wp_to_prEvent ↓ ←] ExactWPMonad.wp_bind

public meta section

open Lean Elab Tactic Meta

namespace OracleComp.ProgramLogic.Pvcgen

/-- The routes of `pvcgen`. Each goal tries them in the order of `routeOrder`. -/
inductive Route where
  | support
  | triple
  | pointwise
  | lower
  | compute
  | programs
  deriving BEq, Inhabited

/-- Every route, in the order in which `pvcgen` tries them on a goal that does not compare two
expectations (`routeOrder`). -/
def Route.all : List Route := [.support, .triple, .pointwise, .lower, .compute, .programs]

/-- The keyword that selects a route. -/
def Route.keyword : Route → String
  | .support => "support"
  | .triple => "triple"
  | .pointwise => "pointwise"
  | .lower => "lower"
  | .compute => "compute"
  | .programs => "programs"

/-- Whether a route passes a loop invariant to core `vcgen`. -/
def Route.takesInvariant : Route → Bool
  | .triple | .pointwise | .lower => true
  | .support | .compute | .programs => false

/-- The arguments of `pvcgen [...]`, as written: `simpLemma`, `simpErase` and `simpStar` syntax, in
the conventions of `simp [...]` and core `vcgen [...]`. -/
abbrev Args := Array Syntax

/-- The `simp` or `simp_all` call `stx` with the arguments `args` appended to its own. -/
def withArgs (args : Args) (stx : TSyntax `tactic) : TSyntax `tactic :=
  if args.isEmpty then stx else setSimpParams stx (getSimpParams stx ++ args)

/-- The environment with the default simp set changed by `f`, as a change local to the current
branch of the environment, the way core adds a local simp lemma (`attribute [local simp]`). The
body of a `theorem` is elaborated on a branch of its own, where the default set's extension takes
no other change: `simpExtension.modifyState` panics there and leaves the set as it was.
`withRuleSet` undoes the change before it returns, so the change never has to reach another
branch. It is set in `Core.State` directly: `modifyEnv` would also clear the caches of type
inference, reduction and instances, none of which depends on the simp set, and refilling them
costs every call of `pvcgen`. -/
def modifySimpSet (f : SimpTheorems → SimpTheorems) : TacticM Unit :=
  modifyThe Core.State fun s =>
    { s with env := simpExtension.ext.modifyState (asyncMode := .local) s.env fun st =>
        match st.stateStack with
        | top :: stack =>
          { st with stateStack :=
              { top with
                state := f top.state
                scopeChanged := top.scopeChanged || simpExtension.descr.tracksScopes } :: stack }
        | [] => st }

/-- Runs `x` with the entries of `pvcgen_simp` in the default simp set, as
`attribute [local simp]` would add them, and restores the default set afterwards. The entries keep
the keys computed when they were registered. Passed to each call as the set `[pvcgen_simp]`, they
would form a second set that `simp` consults at every subterm it visits; passed as lemma
arguments, they would be elaborated again by every call. -/
def withRuleSet {α : Type} (x : TacticM α) : TacticM α := do
  let some ext ← getSimpExtension? `pvcgen_simp | x
  let rules ← ext.getTheorems
  let add (d : SimpTheorems) (e : SimpTheorem) :=
    if rules.isLemma e.origin then d.addSimpTheorem e else d
  let saved := simpExtension.getState (← getEnv)
  modifySimpSet fun d =>
    let d := rules.post.foldValues add (rules.pre.foldValues add d)
    let d := rules.toUnfold.fold SimpTheorems.addDeclToUnfoldCore d
    rules.toUnfoldThms.foldl SimpTheorems.registerDeclToUnfoldThms d
  try x finally modifySimpSet fun _ => saved

/-- Whether the main goal or one of its hypotheses mentions `OptionT`. -/
def mentionsOptionT : TacticM Bool := do
  let some g := (← getGoals).head? | return false
  g.withContext do
    let has (e : Expr) : MetaM Bool := return (← instantiateMVars e).containsConst (· == ``OptionT)
    if ← has (← g.getType) then return true
    (← getLCtx).anyM fun d => if d.isImplementationDetail then pure false else has d.type

/-- The events of `OptionT` programs read as expectations and stepped through the transformer by
the simp set `pvcgen_optionT`, when the goal or a hypothesis mentions `OptionT`. Its laws match
every event, and every expectation of a bind, until unification rejects the monad. -/
def stepOptionT : TacticM Unit := do
  if ← mentionsOptionT then
    evalTactic (← `(tactic| try simp only [pvcgen_optionT] at *))

/-- Laws of events used before routing, registered in the simp sets `pvcgen_events` and
`pvcgen_optionT`: `1 = Pr{…}[…]` is `Pr{…}[…] = 1`, complements are differences, an equality in
distribution is an equality of every expectation, the event of an `OptionT` program is an
expectation over the programs it runs, and the mass `𝒟[p <$> oa] {True}` is the event
`Pr{let x ← oa}[p x]`. -/
def events : TacticM Unit := do
  evalTactic (← `(tactic| (
    try rw [@eq_comm ENNReal 1]
    try simp -zetaHave only [pvcgen_events] at *)))
  stepOptionT
  evalTactic (← `(tactic| try intro _))

/-- The hypotheses of the main goal that the arguments `args` name. -/
def argHyps (args : Args) : TacticM (Array FVarId) := withMainContext do
  let lctx ← getLCtx
  return args.filterMap fun a =>
    if a.getKind != ``Lean.Parser.Tactic.simpLemma || !a[2].isIdent then none
    else (lctx.findFromUserName? a[2].getId).map (·.fvarId)

/-- The goal and the hypotheses rewritten with the arguments `args` and the laws of events, as by
`simp only [pvcgen_events, ...] at *` followed by `stepOptionT`, so that an event an argument
exposes is lowered too; erasures only act in the other steps. A hypothesis among the arguments
rewrites the others but is not rewritten itself: `simp only [h] at *` would make it `True`, and a
triple `h` would no longer be a specification for core `vcgen`. An argument that does not
elaborate is an error here, before any route runs. -/
def normalize (args : Args) : TacticM Unit := do
  let lemmas := args.filter (·.getKind != ``Lean.Parser.Tactic.simpErase)
  if lemmas.isEmpty then return
  let stx := withArgs lemmas (← `(tactic| simp -failIfUnchanged -zetaHave only [pvcgen_events]))
  withoutRecover <| withMainContext do
    let { ctx, simprocs, dischargeWrapper, .. } ← mkSimpContext stx (eraseLocal := false)
    let own ← argHyps lemmas
    let g ← getMainGoal
    let hyps := (← g.getNondepPropHyps).filter (!own.contains ·)
    let (result?, _) ← dischargeWrapper.with fun discharge? =>
      simpGoal g ctx simprocs discharge? (fvarIdsToSimp := hyps)
    replaceMainGoal <| match result? with
      | none => []
      | some (_, g) => [g]
  stepOptionT

/-- Core `vcgen` under the lower reading, with the pointwise rules when `pointwise` holds, with
the loop invariant `inv?` when one is given, and with the arguments `args`. -/
def core (pointwise : Bool) (inv? : Option Term) (args : Args) : TacticM (TSyntax `tactic) := do
  let specs : Syntax.TSepArray [``Lean.Parser.Tactic.simpStar, ``Lean.Parser.Tactic.simpErase,
    ``Lean.Parser.Tactic.simpLemma] "," := .ofElems (args.map (⟨·⟩))
  let vc ← match inv?, args.isEmpty with
    | some t, true => `(tactic| vcgen (errorOnMissingSpec := false) invariants · $t)
    | none, true => `(tactic| vcgen (errorOnMissingSpec := false))
    | some t, false => `(tactic| vcgen (errorOnMissingSpec := false) [$specs,*] invariants · $t)
    | none, false => `(tactic| vcgen (errorOnMissingSpec := false) [$specs,*])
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

/-- Indicators compared pointwise, by cases on each event, with the arguments `args`. -/
def cases (args : Args) : TacticM (TSyntax `tactic) := do
  let simpAll := withArgs args (← `(tactic| simp_all))
  `(tactic| (
    classical
    simp only [OracleComp.ProgramLogic.propInd_eq_ite] at *
    first | (split_ifs <;> $simpAll:tactic) | $simpAll:tactic))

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
the hypotheses, keeping its progress, then with them. A goal that `simp` leaves with a conditional
on a free condition, and with no expectation, event, sum or extended nonnegative real, is split on
it last. -/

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

/-- The finishing `simp` on the goal alone: the default simp set with the indicators, finite sums,
filters of explicit finite sets and reindexings of `pvcgen_finish`, without the hypotheses, with
the arguments `args`. Unless `empty`, the default set's `IsEmpty.forall_iff` and
`IsEmpty.exists_iff` are left out: each try synthesizes `IsEmpty α`, and on a type with no such
instance the search fails slowly. `empty` is for a goal with a hypothesis that a type is empty
(`assumesEmpty`), where they remove its quantifiers. Unless `zetaHave`, each `have` in the goal
stays. -/
def finishSimpGoal (args : Args) (empty : Bool) (zetaHave : Bool := true) :
    TacticM (TSyntax `tactic) := do
  let simp ← match empty, zetaHave with
    | true, true => `(tactic| simp [pvcgen_finish, add_comm])
    | false, true =>
        `(tactic| simp [pvcgen_finish, add_comm, -IsEmpty.forall_iff, -IsEmpty.exists_iff])
    | true, false => `(tactic| simp -zetaHave [pvcgen_finish, add_comm])
    | false, false =>
        `(tactic| simp -zetaHave [pvcgen_finish, add_comm, -IsEmpty.forall_iff,
          -IsEmpty.exists_iff])
  return withArgs args simp

/-- The finishing `simp`: first on the goal alone, keeping its progress (`finishSimpGoal`), then
with the hypotheses, and last the quotients of a number by itself, each with the arguments
`args`. `empty` is as for `finishSimpGoal`. -/
def finishSimp (args : Args) (empty : Bool) : TacticM (TSyntax `tactic) := do
  let simp ← finishSimpGoal args empty
  let simpAll ← if empty then `(tactic| simp_all [pvcgen_finish])
    else `(tactic| simp_all [pvcgen_finish, -IsEmpty.forall_iff, -IsEmpty.exists_iff])
  let simpAll := withArgs args simpAll
  let simpDiv := withArgs args (← `(tactic| simp_all [ENNReal.div_self, ENNReal.mul_inv_cancel]))
  `(tactic| (
    all_goals try (classical $simp:tactic)
    all_goals try (classical $simpAll:tactic)
    all_goals try ($simpDiv:tactic; done)))

/-- Whether the main goal mentions no expectation, event, sum or extended nonnegative real, and has
a conditional that `split_ifs` splits: one whose condition mentions no bound variable. A
conditional on a free condition, such as `if b = true then n else 0` for a coin `b` whose value a
program returns, is no conditional of the program, so core `vcgen` leaves it in a verification
condition, and no `simp` lemma splits it. An indicator `𝟙⟦p⟧` is such a conditional too, but the
finishing `simp` has already decided it where the hypotheses decide `p`. -/
def splitsConditional : TacticM Bool := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  if (target.find? fun e => e.isConst && numericConsts.contains e.constName!).isSome then
    return false
  return (target.find? fun e =>
    (e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5) && !(e.getArg! 1).hasLooseBVars).isSome

/-- The goal split on its conditionals (`split_ifs`), each case closed by the finishing `simp_all`
with the arguments `args`, and with `IsEmpty.forall_iff` and `IsEmpty.exists_iff` unless
`empty`, as in `finishSimp`. -/
def finishSplit (args : Args) (empty : Bool) : TacticM (TSyntax `tactic) := do
  let simpAll ← if empty then `(tactic| simp_all [pvcgen_finish])
    else `(tactic| simp_all [pvcgen_finish, -IsEmpty.forall_iff, -IsEmpty.exists_iff])
  let simpAll := withArgs args simpAll
  `(tactic| (classical split_ifs <;> $simpAll:tactic))

/-- Finish every goal: `grind` on logic over support statements (`supportLogic`), and the finishing
`simp` (`finishSimp`) with the arguments `args` on the other goals and on those that `grind` does
not close; a goal that `simp` leaves with a conditional on a free condition (`splitsConditional`)
is split on it, and the split is kept when `simp_all` closes every case (`finishSplit`). A sum is
reindexed along a bijection in its body (`reindexSum`, `reindexTsum`), so that the average of
`post (m ^^^ x)` over a uniform `x` is the average of `post x`. A filter of an explicit finite set
is evaluated element by element (`Finset.filter_insert`), so that the count
`{x ∈ {true, false} | p x}.card` of a `Bool` draw, the default simp set's form of its average, is
a number once each `p x` is decided. -/
def finish (args : Args) : TacticM Unit := do
  evalTactic (← finishPrep)
  let mut remaining : Array MVarId := #[]
  for g in ← getGoals do
    if ← g.isAssigned then continue
    setGoals [g]
    if ← supportLogic then
      if ← closes (evalTactic (← `(tactic| grind))) then continue
    let empty ← assumesEmpty
    evalTactic (← finishSimp args empty)
    for g in ← getGoals do
      setGoals [g]
      if ← splitsConditional then
        if ← closes (evalTactic (← finishSplit args empty)) then continue
      remaining := remaining.push g
  setGoals remaining.toList

/-- The output that `h` is a support hypothesis about: `x` in `x ∈ support oa`,
`x ∈ finSupport oa` or `CanReturn oa x`. -/
def supportHypOutput? (h : Expr) : Option Expr :=
  if h.isAppOf ``MonadAttach.CanReturn then some h.appArg! else
    match_expr h with
    | Membership.mem _ _ _ s x =>
        if s.isAppOf ``MonadAttach.support || s.isAppOf ``HasEvalFinset.finSupport then some x
        else none
    | _ => none

/-- Whether the main goal is a support goal: `∀ x ∈ support oa, p x`, `∀ x ∈ finSupport oa, p x`,
`∀ x, CanReturn oa x → p x`, `AllOutputs p oa` or `support oa ⊆ s`. Each is the necessary
`wp oa p ⊥` by definition. Once the events step has introduced `x`, the goal is
`x ∈ support oa → p x` or `CanReturn oa x → p x`, and `x` is reverted. -/
def prepareSupport : TacticM Bool := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  if target.isAppOf ``MonadAttach.AllOutputs then return true
  if let some (_, _, s, _) := target.app4? ``HasSubset.Subset then
    return s.isAppOf ``MonadAttach.support
  let .forallE _ dom body _ := target | return false
  if let some x := supportHypOutput? dom then
    let .fvar x := x | return false
    let (_, g) ← (← getMainGoal).revert #[x] (preserveOrder := true)
    replaceMainGoal [g]
    return true
  let .forallE _ hyp _ _ := body | return false
  return (supportHypOutput? hyp).isSome

/-! ## Routes -/

/-- Core `vcgen` on the main goal, as `core pointwise inv?`; fails at once on a goal that `vcgen`
rejects. -/
def runCore (pointwise : Bool) (inv? : Option Term) (args : Args) : TacticM Unit := do
  unless ← vcgenApplies do throwError "pvcgen: core vcgen does not apply to this goal"
  evalTactic (← core pointwise inv? args)

/-- Fail unless every goal is closed. -/
def ensureClosed : TacticM Unit := do
  unless (← getUnsolvedGoals).isEmpty do throwError "pvcgen: goals remain"

/-- The run bridges, on a goal that runs a state or reader transformer. -/
def runBridge : TacticM Unit := do
  if ← targetMentions #[``StateT.run, ``ReaderT.run] then evalTactic (← bridge)

/-- The route `r`, other than `support` and `compute`, on the main goal with the loop invariant
`inv?`; fails unless it closes the goal. -/
def runRoute (r : Route) (inv? : Option Term) (args : Args) : TacticM Unit := do
  match r with
  | .triple =>
      runCore false inv? args
  | .pointwise =>
      if ← targetMentions #[``prEvent] then evalTactic (← `(tactic| try $(← eventTriple):tactic))
      runBridge
      runCore true inv? args
  | .lower =>
      unless ← targetMentions #[``prEvent] do throwError "pvcgen: no event to lower"
      evalTactic (← lowerTriple)
      runBridge
      runCore false inv? args
  | .support => throwError "pvcgen: the support route runs through `supportRoute`"
  | .compute => throwError "pvcgen: the compute route runs through `computeRoute`"
  | .programs =>
      evalTactic (← programs)
      evalTactic (withArgs args (← `(tactic| simp)))
      ensureClosed
      return
  finish args
  ensureClosed

/-- A `wp oa post ⊥` of the necessary reading that core `vcgen` left, because it has no rule for
`oa`, as `∀ a ∈ support oa, post a` with `a` and its support hypothesis introduced
(`OracleComp.Necessary.wp_iff_forall_support`). The `wp` of a transformer program is first the
`wp` of its run (`OptionT.wp_apply_eq` and its siblings). `a` takes the name of the program's bound
variable, which `vcgen` records with `binderNameHint`; the support hypothesis is inaccessible. The
result of an `OptionT` or `ExceptT` program is split by its constructors. -/
def openSupport : TacticM Unit := do
  evalTactic (← `(tactic| (
    open scoped OracleComp.Necessary in
    repeat first
      | refine (Std.WP.OptionT.wp_apply_eq _ _ _).mpr ?_
      | refine (Std.WP.ExceptT.wp_apply_eq _ _ _).mpr ?_
      | refine (Std.WP.StateT.wp_apply_eq _ _ _ _).mpr ?_
      | refine (Std.WP.ReaderT.wp_apply_eq _ _ _ _).mpr ?_
    refine (OracleComp.Necessary.wp_iff_forall_support _ _).mpr ?_)))
  let g ← getMainGoal
  let name ← g.withContext do
    let .forallE n _ (.forallE _ _ body _) _ ← instantiateMVars (← g.getType) | return `a
    let_expr binderNameHint _ _ _ _ binder _ := body | return n
    let .lam n _ _ _ := binder | return n
    return n
  let (x, g) ← g.intro name
  let (_, g) ← g.intro1
  let target ← instantiateMVars (← g.getType)
  let target := if target.isAppOfArity ``binderNameHint 6 then target.appArg! else target
  let g ← g.replaceTargetDefEq target
  setGoals [g]
  unless (target.isAppOf ``Lean.Order.pushOption || target.isAppOf ``Lean.Order.pushExcept) &&
      target.appArg!.isFVarOf x do
    return
  let gs ← g.cases x #[{}, { varNames := [name] }]
  setGoals (gs.map (·.mvarId)).toList
  evalTactic (← `(tactic| all_goals dsimp only [Lean.Order.pushOption_some,
    Lean.Order.pushOption_none, Lean.Order.pushExcept_ok,
    Lean.Order.pushExcept_error, binderNameHint]))

/-- Core `vcgen` under the necessary reading, with the code after a conditional proved once
(`+jp`) and with the arguments `args`, and again on each program that it has no rule for, once
that program is replaced by its support (`openSupport`), for at most `fuel` programs in
sequence. -/
partial def necessaryVCGen (args : Args) (fuel : Nat) : TacticM Unit := do
  if ← vcgenApplies then
    let specs : Syntax.TSepArray [``Lean.Parser.Tactic.simpStar, ``Lean.Parser.Tactic.simpErase,
      ``Lean.Parser.Tactic.simpLemma] "," := .ofElems (args.map (⟨·⟩))
    let vc ← if args.isEmpty then `(tactic| vcgen +jp (errorOnMissingSpec := false))
      else `(tactic| vcgen +jp (errorOnMissingSpec := false) [$specs,*])
    evalTactic (← `(tactic| (open scoped Std.WP OracleComp.Necessary in
      set_option experimental.vcgen true in $vc:tactic)))
  if fuel == 0 then return
  let mut goals := #[]
  for g in ← getGoals do
    setGoals [g]
    if (← instantiateMVars (← g.getType)).isAppOf ``Std.WP.wp then
      let s ← saveState
      try openSupport; necessaryVCGen args (fuel - 1)
      catch _ => s.restore (restoreInfo := true)
    goals := goals ++ (← getGoals)
  setGoals goals.toList

/-- The `compute` route on the main goal: the goal is evaluated once by the exact equations, and
then either finished by arithmetic or compared pointwise. When neither closes a goal that runs a
handler, its whole runs of standard handlers are rewritten (`runs`), and the result is evaluated
and finished. Returns whether the route closed the goal and, if not, the state that `pvcgen` leaves
when no route closes the goal: the goal evaluated and finished, or only evaluated when the finish
reaches the recursion limit. When the evaluation itself reaches it, there is no such state, and
`pvcgen` leaves the goal as it was. -/
def computeRoute (args : Args) : TacticM (Bool × Option Tactic.SavedState) := do
  let s₀ ← saveState
  let left? ← match ← attempt (do evalTactic (← compute)) with
    | .closed => return (true, none)
    | .recursionLimit => pure none
    | .left evaluated =>
        evaluated.restore
        match ← attempt (do finish args) with
        | .closed => return (true, none)
        | .recursionLimit => pure (some evaluated)
        | .left finished =>
            finished.restore
            let target ← instantiateMVars (← getMainTarget)
            if target.isAppOf ``Eq && target.appArg!.isAppOf ``HMul.hMul &&
                target.containsConst (· == ``ite) then
              if ← closes (evalTactic (← `(tactic| (
                  try simp only [wp_to_prEvent]
                  simp only [OracleComp.ProgramLogic.wp_ite_zero])))) then
                return (true, none)
            evaluated.restore
            if ← closes (do evalTactic (← compare); evalTactic (← cases args); ensureClosed) then
              return (true, none)
            pure (some finished)
  s₀.restore
  if ← targetMentions #[``simulateQ] then
    if ← closes (do
        evalTactic (← runs); evalTactic (← compute); finish args; ensureClosed) then
      return (true, none)
  return (false, left?)

/-- The `support` route on the main goal: a support goal as `wp oa p ⊥` in the necessary reading,
stepped by `necessaryVCGen`, and each verification condition finished with the arguments `args`,
or else by `grind`. `simp_all` does not split the disjunction of branches that the code after a
conditional assumes, and `grind` does.
Returns whether it closed the goal and, if not, the state with the conditions that the finish
could not close. Like `attempt`, it runs without error recovery and discards the info trees of a
run that does not close the goal. -/
def supportRoute (args : Args) : TacticM (Bool × Option Tactic.SavedState) := do
  let s₀ ← saveState
  try withoutRecover do
    unless ← prepareSupport do return (false, none)
    evalTactic (← `(tactic| (
      try simp -zetaHave only [mem_finSupport_iff_mem_support]
      refine (OracleComp.Necessary.wp_iff_forall_support _ _).mp ?_)))
    necessaryVCGen args 32
    let mut rest := #[]
    for g in ← getGoals do
      setGoals [g]
      let closed ← closes (do finish args; ensureClosed) <||>
        closes (evalTactic (← `(tactic| grind)))
      unless closed do
        evalTactic (← `(tactic| try dsimp only))
        rest := rest ++ (← getGoals)
    setGoals rest.toList
    if rest.isEmpty then return (true, none)
    let left ← saveState
    s₀.restore (restoreInfo := true)
    return (false, some left)
  catch _ =>
    s₀.restore (restoreInfo := true)
    return (false, none)

/-- The finishing `simp` on the goal alone (`finishSimpGoal`), with the arguments `args`, on a
support goal as stated, with its output reverted (`prepareSupport`), so that an output equal to a
value is substituted; fails unless it closes the goal. Here `simp` meets each program before core
`vcgen` unfolds its reducible definitions, so a lemma that evaluates the program applies even when
it needs the folded form, as one does that asks for an instance on a reducible protocol
specification. It keeps each `have`, since the `do` notation binds the code after a conditional
with one, and replacing it by its value copies that code into every branch. -/
def simpAsStated (args : Args) : TacticM Unit := do
  unless ← prepareSupport do throwError "pvcgen: not a support goal"
  evalTactic (← `(tactic|
    classical $(← finishSimpGoal args (← assumesEmpty) (zetaHave := false)):tactic))
  ensureClosed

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
def upToBad (bad : Term) (args : Args) : TacticM Unit := do
  evalTactic (← `(tactic|
    refine (prEvent_le_prEvent_add_prEvent_of_imp _ (r := $bad) ?_).trans
      (add_le_add le_rfl ?_)))
  let [imp, bound] ← getGoals | throwError "pvcgen: unexpected goals in a bound up to bad"
  setGoals [imp]
  let simpAll := withArgs args (← `(tactic| simp_all))
  evalTactic (← `(tactic| (intro _ _ _; $simpAll:tactic)))
  ensureClosed
  setGoals [bound]
  let (closed, _) ← computeRoute args
  unless closed do throwError "pvcgen: the bad event is not bounded"

/-- What `pvcgen` does with a loop invariant when no route closes the goal: it leaves the
verification conditions of core `vcgen`. -/
def fallbackInv (inv : Term) (args : Args) : TacticM Unit := do
  let br ← bridge
  let one ← oneTriple
  let low ← lowerTriple
  let vcPointwise ← core true (some inv) args
  let vc ← core false (some inv) args
  evalTactic (← `(tactic| first
    | ($one:tactic; $br:tactic; $vcPointwise:tactic)
    | ($low:tactic; $br:tactic; $vc:tactic)
    | $vc:tactic))
  finish args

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
the `support` or `compute` route leaves when it does not close the goal. -/
def tryRoute (r : Route) (inv? : Option Term) (args : Args) :
    TacticM (Option String × Option Tactic.SavedState) := do
  if inv?.isSome && !r.takesInvariant then return (none, none)
  let text := s!"pvcgen {r.keyword}"
  if r == .support then
    let (closed, left?) ← supportRoute args
    return (if closed then some text else none, left?)
  if r == .compute then
    let (closed, left?) ← computeRoute args
    if closed then return (some text, none)
    if inv?.isNone then
      for bad in ← badEvents do
        if ← closes (upToBad bad args) then
          return (some text, none)
    return (none, left?)
  if ← closes (runRoute r inv? args) then
    return (some text, none)
  if r == .triple && inv?.isNone then
    for (t, invText) in ← foldlMInvariants do
      if ← closes (runRoute r (some t) args) then
        return (some s!"pvcgen triple inv {invText}", none)
  return (none, none)

/-- The order in which `pvcgen` tries the routes on the main goal: a comparison of two
expectations goes to `compute` before the routes that lower an event to a triple; every other
goal takes the routes in the order of `Route.all`. -/
def routeOrder : TacticM (List Route) := do
  if ← comparesExpectations then
    return [.triple, .compute, .pointwise, .lower, .programs]
  return Route.all

/-- Check only the head and arity of the first call in a bind. A simp equation may need
its arguments simplified before it matches. Core can step primitive queries directly. -/
def startsWithSimpRule (target : Expr) : MetaM Bool := do
  let .forallE _ hyp _ _ := target | return false
  let_expr Membership.mem _ _ _ s _ := hyp | return false
  let some p := supportProgram? s | return false
  unless p.isAppOfArity ``Bind.bind 6 do return false
  let call := p.getArg! 4
  let .const name _ := call.getAppFn | return false
  if call.isAppOf ``HasQuery.query || call.isAppOf ``OracleSpec.query then return false
  let rules ← getSimpTheorems
  return rules.post.root.contains (.const name call.getAppNumArgs)

/-- The routes on the main goal, in the order of `routeOrder`. Returns the replay text of the route
that closed the goal, if one did, and otherwise the state of the first route that left one: the
conditions of the `support` route or the evaluation of the `compute` route. When the `support`
route leaves conditions, the later routes are not tried: the finishing `simp` on the goal as stated
(`simpAsStated`) either closes the goal, which `pvcgen compute` replays, or the conditions are
left. -/
def routes (inv? : Option Term) (args : Args) :
    TacticM (Option String × Option Tactic.SavedState) := do
  let early := inv?.isNone && (← startsWithSimpRule (← getMainTarget))
  if early then
    if ← closes (simpAsStated args) then return (some "pvcgen compute", none)
  let mut left? := none
  for r in ← routeOrder do
    let (text?, l?) ← tryRoute r inv? args
    if let some text := text? then
      return (some text, none)
    if left?.isNone then left? := l?
    if r == .support && l?.isSome then
      -- The finish has already simplified each condition the `support` route leaves; the later
      -- routes would only simplify the whole goal again, at two to three times the cost of the
      -- route. Only the finishing `simp` on the goal as stated sees each program before core
      -- `vcgen` unfolds its reducible definitions.
      unless early do
        if ← closes (simpAsStated args) then return (some "pvcgen compute", none)
      return (none, left?)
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
in `done`. The evaluated goal is `left?`, the state that `routes` left, or else the goal evaluated
and finished here. The goal itself is left as it was. -/
def nextLookup? (args : Args) (left? : Option Tactic.SavedState) (done : Array (Expr × Expr)) :
    TacticM (Option (Expr × Expr)) := do
  let s ← saveState
  let found ← tryCatchRuntimeEx
    (do
      match left? with
      | some left => left.restore
      | none => withoutRecover do evalTactic (← compute); finish args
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
Returns the replay text if the goal is closed, and otherwise the state that `routes` left on the
main goal. -/
partial def routesOrSplit (inv? : Option Term) (args : Args) (fuel : Nat)
    (done : Array (Expr × Expr)) : TacticM (Option String × Option Tactic.SavedState) := do
  let (text?, left?) ← routes inv? args
  if text?.isSome then return (text?, none)
  if fuel == 0 then return (none, left?)
  let some (t, t') ← nextLookup? args left? done | return (none, left?)
  let s ← saveState
  try
    withoutRecover <| splitQueries t t'
    for g in ← getGoals do
      setGoals [g]
      if (← routesOrSplit inv? args (fuel - 1) (done.push (t, t'))).1.isNone then failure
    setGoals []
    return (some "pvcgen", none)
  catch _ =>
    s.restore (restoreInfo := true)
    return (none, left?)

/-- The expectations and triples of indicators in the goals and hypotheses read as events, by the
simp set `wp_to_prEvent`. `pvcgen` applies it only to the goals it leaves: its routes lower events
by the reverse laws. -/
def toPrEvent : TacticM Unit := do
  evalTactic (← `(tactic| all_goals try simp only [wp_to_prEvent] at *))

/-- `pvcgen` on the main goal. With a route, only that route is tried, and it must close the
goal. Returns the replay text of the route that closed the goal, if one did. When no route closes
the goal, it leaves the state of the first route that left one, the verification conditions of
the `support` route or the evaluation of the `compute` route, read as events (`toPrEvent`). After
the `support` route leaves conditions, only the finishing `simp` on the goal as stated is tried. -/
def runOnMain (route? : Option Route) (inv? : Option Term) (args : Args) :
    TacticM (Option String) := do
  events
  normalize args
  if (← getGoals).isEmpty then return some "pvcgen"
  match route? with
  | some r =>
      if inv?.isSome && !r.takesInvariant then
        throwError "pvcgen {r.keyword}: this route takes no loop invariant"
      let (some text, _) ← tryRoute r inv? args
        | throwError "pvcgen {r.keyword}: this route does not close the goal"
      return some text
  | none =>
      let (text?, left?) ← routesOrSplit inv? args 2 #[]
      if let some text := text? then
        return some text
      match inv?, left? with
      | some inv, _ =>
          let s ← saveState
          tryCatchRuntimeEx (fallbackInv inv args) fun ex => do
            unless ex.isMaxRecDepth do throw ex
            s.restore
            evalTactic (← compute)
      | none, some left => left.restore
      | none, none => pure ()
      toPrEvent
      return none

/-- `pvcgen` on every goal, one at a time. Returns the replay text for each goal, if a route
closed it. -/
def run (route? : Option Route) (inv? : Option Term) (args : Args) :
    TacticM (Array (Option String)) := withRuleSet do
  let mut remaining : Array MVarId := #[]
  let mut texts := #[]
  for g in ← getGoals do
    if ← g.isAssigned then continue
    setGoals [g]
    texts := texts.push (← runOnMain route? inv? args)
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

/-- The arguments in the optional `[...]` node `stx` of `pvcgen`, and their text. -/
def argsOf (stx : Syntax) : Args × String :=
  if stx.getNumArgs == 0 then (#[], "") else
    (stx[0][1].getSepArgs, ((stx[0].unsetTrailing.reprint.getD "").trimAscii).toString)

/-- The replay text `text` of a route, `pvcgen r …`, with the arguments `argsText` after the
route. -/
def textWithArgs (argsText text : String) : String :=
  if argsText.isEmpty then text else
    match text.splitOn " " with
    | "pvcgen" :: r :: rest => " ".intercalate ("pvcgen" :: r :: argsText :: rest)
    | _ => text ++ " " ++ argsText

end OracleComp.ProgramLogic.Pvcgen

/-- A route of `pvcgen`; see `pvcgen`. -/
syntax pvcgenRoute := &"support" <|> &"triple" <|> &"pointwise" <|> &"lower" <|> &"compute" <|>
  &"programs"

/-- The arguments of `pvcgen`, in the form of `simp [...]` and core `vcgen [...]`; see `pvcgen`. -/
syntax pvcgenArgs := " [" withoutPosition((Lean.Parser.Tactic.simpStar <|>
  Lean.Parser.Tactic.simpErase <|> Lean.Parser.Tactic.simpLemma),*,?) "]"

/-- `pvcgen` closes a unary goal about an `OracleComp` computation: a triple `⦃pre⦄ oa ⦃post⦄`, a
bound `pre ≤ wp oa post`, a goal about event probabilities such as `Pr{let x ← oa}[p x] = 1`,
`r ≤ Pr{let x ← oa}[p x]`, an equality of two events or `oa =ᵈ ob`, or a support goal
`∀ x ∈ support oa, p x`. It hands the goal to core `vcgen`, as a triple or in the necessary reading,
or evaluates it with the exact `wp` equations. Each goal takes the first of these routes that closes
it, in this order, except that a comparison of two expectations tries `compute` before `pointwise`
and `lower`:

* `support`: `∀ x ∈ support oa, p x`, `∀ x ∈ finSupport oa, p x`, `∀ x, CanReturn oa x → p x`,
  `AllOutputs p oa` or `support oa ⊆ s`, as `wp oa p ⊥` in the necessary reading, stepped by core
  `vcgen`, with the support of each program that `vcgen` has no rule for, and with the code after
  a conditional proved once for all its branches. The finish and `grind` close the conditions. The
  finishing `simp` also tries the goal as stated, before stepping a bind whose first call is indexed
  by `simp` or after stepping other programs. If all of these fail, the conditions remain.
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
in the body, such as `k ↦ m ^^^ k`, and splitting a conditional that remains, such as
`if b = true then n else 0` in a returned value. While `pvcgen` runs, the lemmas of the simp set
`pvcgen_simp` are in the default simp set. If no route closes the goal and the evaluated goal
looks up a cache at a query other than the one stored there, `pvcgen` splits on
whether the two queries are equal and tries the routes on each case, up to two nested splits.
Otherwise it leaves the goal as far as evaluation takes it, with expectations and triples of
indicators read back as events by the simp set `wp_to_prEvent`, which `simp only [wp_to_prEvent]`
also applies. `pvcgen` acts on every goal.

Variants:
* `pvcgen [h, foo, ← bar]` takes arguments as `simp [...]` and core `vcgen [...]` do: lemmas,
  hypotheses, definitions to unfold, `←` and `↓` lemmas, `*` and erasures `-foo`. The goal and
  the hypotheses are first rewritten with them, as by `simp only [...] at *`, except that a
  hypothesis among them is not rewritten by itself; core `vcgen` uses
  a triple among them as the specification of its program and an equation to rewrite the
  program; and the finishing `simp` uses them all. The arguments come after a route and before
  an invariant: `pvcgen r [h] inv I`.
* `pvcgen r`, for a route `r` above, tries only that route, which must close the goal.
* `pvcgen inv I` passes the loop invariant `I` to core `vcgen`, in core's form: a function of
  the prefix and suffix of the list, the loop state and, under `StateT`, the program state, such
  as `fun pref suff s => I s` for `List.foldlM`. If no route closes the goal, it leaves the
  verification conditions that core `vcgen` cannot close. `pvcgen r inv I` combines the two for
  the routes `triple`, `pointwise` and `lower`.
* `pvcgen using cut` lowers an event to a triple, splits the bind of the triple with the
  intermediate postcondition `cut` (`triple_bind`), and runs `pvcgen` on both goals; with
  arguments, `pvcgen [h] using cut`.
* `pvcgen?` runs `pvcgen` and suggests the route that closed each goal, as `pvcgen r` or
  `pvcgen triple inv I`; with arguments, `pvcgen? [h]`, the suggestion keeps them. -/
syntax (name := pvcgen) "pvcgen" (ppSpace pvcgenRoute)? (pvcgenArgs)?
  (ppSpace &"inv" ppSpace term)? : tactic
@[inherit_doc pvcgen, tactic_alt pvcgen]
syntax (name := pvcgenUsing) "pvcgen" (pvcgenArgs)? " using " term : tactic
@[inherit_doc pvcgen, tactic_alt pvcgen]
syntax (name := pvcgenQuestion) "pvcgen?" (pvcgenArgs)? : tactic

namespace OracleComp.ProgramLogic.Pvcgen

/-- Elaborate `pvcgen`, `pvcgen r`, `pvcgen inv I` and `pvcgen r inv I`, each with optional
arguments. -/
@[tactic pvcgen] def evalPvcgen : Tactic := fun stx => do
  let route? ← if stx[1].getNumArgs == 0 then pure none else
    match (firstAtom stx[1]).bind Route.ofKeyword? with
    | some route => pure (some route)
    | none => throwErrorAt stx[1] "pvcgen: unknown route"
  let (args, _) := argsOf stx[2]
  let inv? : Option Term := if stx[3].getNumArgs < 2 then none else some ⟨stx[3][1]⟩
  discard <| run route? inv? args

/-- Elaborate `pvcgen using cut`, with optional arguments. -/
@[tactic pvcgenUsing] def evalPvcgenUsing : Tactic := fun stx => do
  let (args, _) := argsOf stx[1]
  let cut : Term := ⟨stx[3]⟩
  events
  normalize args
  let ev ← eventTriple
  evalTactic (← `(tactic|
    ((try $ev:tactic); refine OracleComp.ProgramLogic.triple_bind (cut := $cut) ?_ ?_)))
  discard <| run none none args

/-- Elaborate `pvcgen?`, with optional arguments. -/
@[tactic pvcgenQuestion] def evalPvcgenQuestion : Tactic := fun stx => do
  let (args, argsText) := argsOf stx[1]
  let texts ← run none none args
  if texts.isEmpty || texts.any Option.isNone then
    logInfo "pvcgen?: no route closes every goal"
    return
  let lines := texts.filterMap id |>.map (textWithArgs argsText)
  let suggestion := if lines.size == 1 then lines[0]!
    else String.intercalate "\n" (lines.toList.map ("· " ++ ·))
  addTryThisTextSuggestion (← getRef) suggestion

end OracleComp.ProgramLogic.Pvcgen

end
