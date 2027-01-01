/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import PolyFun.PFunctor.Free.Cursor.Calls
public import PolyFun.PFunctor.Free.Measure.Fork
public import PolyFun.PFunctor.Supply.Replay
public import ToMathlib.Data.ENNReal.SumSquares
public import VCVio.OracleComp.Constructions.Fork.Basic
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.Structures

import VCVio.OracleComp.EvalDist.Measure
import VCVio.ProgramLogic.Unary.HoareTriple

/-!
# Replay-Based Forking

This file proves a replay-style forking lemma using PolyFun's typed execution
paths and occurrence contexts. A first path selects an oracle occurrence; the
same context is then completed independently a second time. The shared prefix
and both suffixes are intrinsic in `PFunctor.FreeM.Cursor.ForkView`, leaving the
VCVio layer responsible for the selector and the application of the probability bound.
`contextFork_eq_forkBy` identifies this implementation with a stopping-rule fork even
when the selected call is absent. `sum_sq_prEvent_le_contextFork` uses the maximum mass
of a single answer at the selected query.

The accompanying `QueryLog` view is an erasure interface for applications such
as Fiat--Shamir that state postconditions over transcripts.

Dependent path and zipper APIs identify `QueryLog` entries with erased polynomial
trace events, so this file makes `PFunctor.Idx` locally reducible in order for
`simp` and `rw` to match through it. The attribute is scoped to this file because
`PFunctor.Idx` is a Mathlib definition.

## Main definitions

* `replayFirstRun`: the first run of the main computation, instrumented with a query log.
* `replayFirstPath`: the intrinsic execution path taken by that first run.
* `CfReachable` / `PathCfReachable`: reachability of a selected occurrence from an output.
* `contextFork`: two independent completions of the occurrence context chosen by the first path.
* `contextForkWitness`: the fork together with the transcript data witnessing success.
* `guardedContextFork`: `contextFork` restricted to forks whose focused answers differ.
* `contextForkCollision`: the event that both completions return the same focused answer.

## Main results

* `contextForkWitness_success`: a successful witness yields two accepting transcripts.
* `contextFork_success`: the analogous statement for `contextFork`.
* `contextFork_propertyTransfer`: postconditions of the main computation transfer to both branches.
* `contextFork_eq_bind_withPath`: `contextFork` as a first path followed by the classified fork
  of the selected occurrence.
* `sq_prEvent_main_le_contextForkPair`: the squaring step for two independent completions.
* `le_prEvent_isSome_contextFork`: the replay forking bound, stated with `Pr{…}` events of the
  output measures.

## References

* M. Bellare and G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General
  Forking Lemma*, CCS 2006. The seed-based presentation is mechanized in
  `VCVio.CryptoFoundations.SeededFork`.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal Function Finset

open scoped OracleSpec.PrimitiveQuery
open scoped PFunctor

attribute [local implicit_reducible] PFunctor.Idx

namespace OracleComp

variable {ι : Type} {spec : OracleSpec ι} {α : Type}

/-- Run `main` with query logging. This is the first-run object for replay forks. -/
@[reducible]
def replayFirstRun (main : OracleComp spec α) : OracleComp spec (α × QueryLog spec) :=
  main.withQueryLog

/-- The first run represented intrinsically: executing `main` returns the
typed root-to-leaf path selected by its oracle answers. -/
def replayFirstPath (main : OracleComp spec α) : OracleComp spec (PFunctor.FreeM.Path main) :=
  PFunctor.FreeM.withPath main

/-- Forget an intrinsic first-run path into the output/transcript pair used by
the probability-facing replay API. -/
def replayPathResult (main : OracleComp spec α) (path : PFunctor.FreeM.Path main) :
    α × QueryLog spec :=
  pathLogResult main path

/-- The intrinsic first-run path of a query-bind: query `t`, then for each answer `u`
prepend that answer to the path taken by the continuation `next u`. -/
@[simp] theorem replayFirstPath_query_bind (t : spec.Domain)
    (next : spec.Range t → OracleComp spec α) :
    replayFirstPath (liftM (query t) >>= next) =
      OracleComp.queryBind t fun u => PFunctor.FreeM.map
          (fun path : PFunctor.FreeM.Path (next u) =>
            (⟨u, path⟩ : PFunctor.FreeM.Path (OracleComp.queryBind t next)))
          (replayFirstPath (next u)) :=
  rfl

/-- Intrinsic path execution and writer-style query logging are the same first
run after erasing the path to its output and trace. This is the bridge that
lets replay proofs use typed paths without changing their probability API. -/
theorem map_replayPathResult_replayFirstPath (main : OracleComp spec α) :
    PFunctor.FreeM.map (replayPathResult main) (replayFirstPath main) = replayFirstRun main :=
  map_pathLogResult_withPath main

/-- A supported intrinsic path erases to a supported legacy first-run result. -/
lemma replayPathResult_mem_support_replayFirstRun
    (main : OracleComp spec α) (path : PFunctor.FreeM.Path main)
    (hpath : path ∈ support (replayFirstPath main)) :
    replayPathResult main path ∈ support (replayFirstRun main) := by
  rw [← map_replayPathResult_replayFirstPath, PFunctor.FreeM.support_map]
  exact Set.mem_image_of_mem _ hpath

/-- Every well-typed path through an oracle computation is supported. Oracle
queries have universal symbolic support, so a `Path` already contains all the
evidence needed to select its successive branches. -/
lemma mem_support_replayFirstPath (main : OracleComp spec α) (path : PFunctor.FreeM.Path main) :
    path ∈ support (replayFirstPath main) := by
  exact PFunctor.FreeM.mem_support_withPath main path

/-- Forgetting the path produced by the intrinsic first run recovers the
original oracle computation. -/
@[simp] theorem map_output_replayFirstPath (main : OracleComp spec α) :
    PFunctor.FreeM.output main <$> replayFirstPath main = main :=
  PFunctor.FreeM.map_output_withPath main

/-- The selected entry of an occurrence completion's erased trace is exactly
its focused answer. -/
lemma getQueryValue?_completion_path_eq_answer [DecidableEq ι] {main : OracleComp spec α} {i : ι}
    {n : Nat} (occurrence : PFunctor.FreeM.Cursor.Occurrence i main n)
    (completion : occurrence.Completion) :
    QueryLog.getQueryValue? (PFunctor.FreeM.Path.trace main completion.path).toList i n =
      some completion.answer := by
  rw [QueryLog.getQueryValue?_eq_getAt?]
  exact occurrence.getAt?_trace_completion_path completion

section quantitative

/-- Reachability hypothesis on the fork-index selector `cf`: whenever the first run
of `main` outputs `x` and the recorded log is `log`, every selected fork index
`s = cf x` actually corresponds to an `i`-query in `log` (i.e. the `s`-th
`i`-query exists in the log). In Fiat--Shamir applications `cf` extracts the
index of a recorded query, so this property holds by construction. -/
def CfReachable [DecidableEq ι] (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1))) :
    Prop :=
  ∀ {x : α} {log : QueryLog spec},
    (x, log) ∈ support (replayFirstRun main) →
    ∀ s : Fin (qb i + 1), cf x = some s →
      (QueryLog.getQueryValue? log i ↑s).isSome

/-- Intrinsic form of selector reachability: every selected ordinal is an
actual occurrence on the typed execution path. -/
def PathCfReachable [DecidableEq ι] (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1))) : Prop :=
  ∀ (path : PFunctor.FreeM.Path main) (s : Fin (qb i + 1)),
    cf (PFunctor.FreeM.output main path) = some s →
      (PFunctor.FreeM.Cursor.locateAt? (P := spec.toPFunctor) i main path s).isSome

/-- Transcript reachability implies the canonical path-level condition. -/
theorem CfReachable.toPathCfReachable [DecidableEq ι] {main : OracleComp spec α} {qb : ι → ℕ}
    {i : ι} {cf : α → Option (Fin (qb i + 1))} (hreach : CfReachable main qb i cf) :
    PathCfReachable main qb i cf := by
  intro path s hcf
  rw [PFunctor.FreeM.Cursor.locateAt?_isSome_iff_lt_occurrences,
    ← PFunctor.TraceList.getAt?_isSome_iff_lt_occurrences, ← QueryLog.getQueryValue?_eq_getAt?]
  exact hreach (replayPathResult_mem_support_replayFirstRun main path
    (mem_support_replayFirstPath main path)) s hcf

/-! ## Intrinsic quantitative games -/

/-- Two independent completions of occurrence `s`, represented entirely by
PolyFun's typed context machinery. -/
def contextForkView [DecidableEq ι] (main : OracleComp spec α) (i : ι) (s : Nat) :
    OracleComp spec (Option (PFunctor.FreeM.Cursor.ForkView i main s)) :=
  PFunctor.FreeM.Cursor.locateAndForkAt (P := spec.toPFunctor) i main s

/-- The success classifier shared by the fixed-index and dynamically selected context forks. On a
fork view at occurrence `s` it returns the outputs of the two completions when their focused
answers differ and both outputs select `s` under `cf`, and `none` otherwise. -/
def classifyForkView [∀ t, DecidableEq (spec.Range t)] (main : OracleComp spec α) (qb : ι → ℕ)
    (i : ι) (cf : α → Option (Fin (qb i + 1))) (s : Fin (qb i + 1))
    (view : PFunctor.FreeM.Cursor.ForkView i main s) : Option (α × α) :=
  let x₁ := PFunctor.FreeM.output main view.firstPath
  let x₂ := PFunctor.FreeM.output main view.secondPath
  if view.firstAnswer = view.secondAnswer then none
  else if cf x₁ = some s ∧ cf x₂ = some s then some (x₁, x₂)
  else none

@[simp] private theorem classifyForkView_isSome [∀ t, DecidableEq (spec.Range t)]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι) (cf : α → Option (Fin (qb i + 1)))
    (s : Fin (qb i + 1)) (view : PFunctor.FreeM.Cursor.ForkView i main s) :
    (classifyForkView main qb i cf s view).isSome ↔
      view.firstAnswer ≠ view.secondAnswer ∧
        cf (PFunctor.FreeM.output main view.firstPath) = some s ∧
        cf (PFunctor.FreeM.output main view.secondPath) = some s := by
  grind [classifyForkView]

/-- Semantic result of a dynamically selected fork.  The selecting ordinal,
shared occurrence context, and both completions remain available to
reduction-facing proofs. -/
abbrev ContextForkWitness (main : OracleComp spec α) (qb : ι → ℕ) (i : ι) :=
  PFunctor.FreeM.Cursor.SelectedForkView i main (Fin (qb i + 1)) Fin.val

/-- Package a fork view at the selected ordinal `s` as a `ContextForkWitness` when
`classifyForkView` accepts it, that is, when the two focused answers differ and both outputs
select `s` under `cf`; otherwise return `none`. -/
def acceptContextForkWitness [∀ t, DecidableEq (spec.Range t)] (main : OracleComp spec α)
    (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1))) (s : Fin (qb i + 1))
    (view : PFunctor.FreeM.Cursor.ForkView i main s) :
    Option (ContextForkWitness main qb i) :=
  if (classifyForkView main qb i cf s view).isSome then some ⟨s, view⟩ else none

@[simp] private theorem acceptContextForkWitness_eq_some [∀ t, DecidableEq (spec.Range t)]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι) (cf : α → Option (Fin (qb i + 1)))
    (s : Fin (qb i + 1)) (view : PFunctor.FreeM.Cursor.ForkView i main s) :
    acceptContextForkWitness main qb i cf s view = some ⟨s, view⟩ ↔
      view.firstAnswer ≠ view.secondAnswer ∧
        cf (PFunctor.FreeM.output main view.firstPath) = some s ∧
        cf (PFunctor.FreeM.output main view.secondPath) = some s := by
  simp [acceptContextForkWitness]

/-- Canonical rich forking experiment. Probability statements may project
its output pair, while Fiat--Shamir reductions can consume the typed
occurrence and the two completions directly. -/
def contextForkWitness [DecidableEq ι] [∀ t, DecidableEq (spec.Range t)]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1))) :
    OracleComp spec (Option (ContextForkWitness main qb i)) :=
  PFunctor.FreeM.Cursor.filterMapLocateAndForkSelected (P := spec.toPFunctor)
    i main cf Fin.val fun selected =>
      acceptContextForkWitness main qb i cf selected.label selected.view

/-- The `outputs` pair of a contextual-fork witness is the pair of oracle outputs read at its
first and second fork paths. -/
@[simp] theorem contextForkWitness_outputs (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    (witness : ContextForkWitness main qb i) :
    (PFunctor.FreeM.Cursor.SelectedForkView.outputs witness) =
      (PFunctor.FreeM.output main witness.view.firstPath,
        PFunctor.FreeM.output main witness.view.secondPath) := rfl

/-- The dynamically selected context fork computed directly by `classifyForkView`: the first
execution chooses an ordinal through `cf`, the selected occurrence is completed a second time,
and the classified pair of outputs is returned. It is the same experiment as `contextFork`. -/
def contextForkByClassify [DecidableEq ι] [∀ t, DecidableEq (spec.Range t)]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1))) : OracleComp spec (Option (α × α)) :=
  PFunctor.FreeM.Cursor.filterMapLocateAndForkBy (P := spec.toPFunctor)
    i main cf Fin.val (classifyForkView main qb i cf)

private theorem map_contextForkWitness_outputs_eq_contextForkByClassify [DecidableEq ι]
    [∀ t, DecidableEq (spec.Range t)]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1))) :
    PFunctor.FreeM.map
        (Option.map PFunctor.FreeM.Cursor.SelectedForkView.outputs)
        (contextForkWitness main qb i cf) = contextForkByClassify main qb i cf := by
  refine Eq.trans ?_
    (PFunctor.FreeM.Cursor.filterMapLocateAndForkSelected_eq_filterMapLocateAndForkBy
      (P := spec.toPFunctor) i main cf Fin.val
      (fun w => classifyForkView main qb i cf w.label w.view))
  unfold contextForkWitness PFunctor.FreeM.Cursor.filterMapLocateAndForkSelected
  rw [← PFunctor.FreeM.comp_map]
  refine congrArg (fun f => PFunctor.FreeM.map f _) (funext ?_)
  rintro (_ | ⟨s, view⟩)
  · rfl
  · simp only [Function.comp_apply, Option.bind_some, acceptContextForkWitness, classifyForkView]
    split_ifs <;> simp_all

/-- Canonical dynamically selected fork. The first execution chooses an
ordinal through `cf`; PolyFun locates that occurrence and independently
completes the same typed context a second time. -/
def contextFork [DecidableEq ι] [∀ t, DecidableEq (spec.Range t)] (main : OracleComp spec α)
    (qb : ι → ℕ) (i : ι) (cf : α → Option (Fin (qb i + 1))) :
    OracleComp spec (Option (α × α)) :=
  PFunctor.FreeM.map
    (Option.map PFunctor.FreeM.Cursor.SelectedForkView.outputs)
    (contextForkWitness main qb i cf)

private theorem contextFork_eq_contextForkByClassify [DecidableEq ι]
    [∀ t, DecidableEq (spec.Range t)] (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1))) :
    contextFork main qb i cf = contextForkByClassify main qb i cf :=
  map_contextForkWitness_outputs_eq_contextForkByClassify main qb i cf

/-- The context fork as a first path followed, when `cf` selects an ordinal `s` and the path
contains occurrence `s` of `i`, by the fork of that occurrence classified by `classifyForkView`.
The statement follows DeepMind's `contextFork_eq_bind_withPath` in
`Computational/Proofs/SignalPqxdh/XeddsaRom/ForkingReduction.lean`
(google-deepmind/code-verification at `808b4b7`); the proof is new. -/
theorem contextFork_eq_bind_withPath [DecidableEq ι] [∀ t, DecidableEq (spec.Range t)]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι) (cf : α → Option (Fin (qb i + 1))) :
    contextFork main qb i cf =
      PFunctor.FreeM.bind (PFunctor.FreeM.withPath main) fun path =>
        match cf (PFunctor.FreeM.output main path) with
        | none => pure none
        | some s =>
            match PFunctor.FreeM.Cursor.locateAt? (P := spec.toPFunctor) i main path s.val with
            | none => pure none
            | some located =>
                PFunctor.FreeM.map (classifyForkView main qb i cf s) located.fork := by
  rw [contextFork_eq_contextForkByClassify]
  refine (PFunctor.FreeM.Cursor.map_locateAndForkBy i main cf Fin.val _ Option.join).trans
    (congrArg _ (funext fun path => ?_))
  rcases cf (PFunctor.FreeM.output main path) with _ | s
  · rfl
  · dsimp only
    cases PFunctor.FreeM.Cursor.locateAt? (P := spec.toPFunctor) i main path s.val <;> rfl

/-- Run `main`, select the index `s` of a query with input `i` from the output, and run what is
left before that query once more. The result is the index and the two paths, or `none` when the
output selects no index. -/
def contextForkPaths [DecidableEq ι] (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1))) :
    OracleComp spec (Option (Fin (qb i + 1) × PFunctor.FreeM.Path.Forked main)) :=
  PFunctor.FreeM.bind (PFunctor.FreeM.withPath main) fun path =>
    match cf (PFunctor.FreeM.output main path) with
    | none => pure none
    | some s =>
      PFunctor.FreeM.map (fun r => some (s, r))
        (PFunctor.FreeM.Path.cutAtCallOf (P := spec.toPFunctor) (· = i) main s path).rerun

/-- The counter in the executable cut implements the numbered stopping rule. -/
theorem contextForkPaths_eq_forkBy [DecidableEq ι] (main : OracleComp spec α)
    (qb : ι → ℕ) (i : ι) (cf : α → Option (Fin (qb i + 1))) :
    contextForkPaths main qb i cf =
      PFunctor.FreeM.forkBy main cf fun s =>
        PFunctor.FreeM.Cursor.atCall (P := spec.toPFunctor) i s := by
  simp only [contextForkPaths, PFunctor.FreeM.Path.cutAtCallOf_eq_cut_atCall,
    PFunctor.FreeM.forkBy]
  apply congrArg (PFunctor.FreeM.bind (PFunctor.FreeM.withPath main))
  funext path
  cases cf (PFunctor.FreeM.output main path) <;> rfl

/-- The success classifier of the fork. It returns the two outputs when the two runs receive
different answers at the forked query and the second output selects the same index. -/
def classifyFork [∀ t, DecidableEq (spec.Range t)] (main : OracleComp spec α) (qb : ι → ℕ)
    (i : ι) (cf : α → Option (Fin (qb i + 1)))
    (r : Fin (qb i + 1) × PFunctor.FreeM.Path.Forked main) : Option (α × α) :=
  PFunctor.FreeM.selectedPair main cf r

@[simp, grind =]
theorem classifyFork_isSome [∀ t, DecidableEq (spec.Range t)] (main : OracleComp spec α)
    (qb : ι → ℕ) (i : ι) (cf : α → Option (Fin (qb i + 1)))
    (r : Fin (qb i + 1) × PFunctor.FreeM.Path.Forked main) :
    (classifyFork main qb i cf r).isSome ↔
      r.2.Diverges ∧ cf (PFunctor.FreeM.output main r.2.snd) = some r.1 := by
  simp [classifyFork, PFunctor.FreeM.selectedPair]

open PFunctor.FreeM in
/-- The indexed implementation computes the stopping-rule fork. If a selected call is
absent the cut reaches a leaf, so the two paths cannot diverge. -/
theorem contextFork_eq_forkBy [DecidableEq ι] [∀ t, DecidableEq (spec.Range t)]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1))) :
    contextFork main qb i cf =
      PFunctor.FreeM.map (fun result => result.bind (classifyFork main qb i cf))
        (contextForkPaths main qb i cf) := by
  rw [contextFork_eq_bind_withPath, contextForkPaths_eq_forkBy, forkBy, PFunctor.FreeM.map_bind]
  apply congrArg (PFunctor.FreeM.bind (PFunctor.FreeM.withPath main))
  funext path
  cases hc : cf (output main path) with
  | none => rfl
  | some s =>
    rw [← PFunctor.FreeM.comp_map, Cursor.map_rerun_cut_atCall _ _ _ _ _ none (by
      intro _ r _ h
      simp [classifyFork, PFunctor.FreeM.selectedPair, h])]
    dsimp only
    cases Cursor.locateAt? (P := spec.toPFunctor) i main path s with
    | none => rfl
    | some loc =>
      dsimp only
      rw [Cursor.Located.fork_eq_map_complete, ← PFunctor.FreeM.comp_map, ← PFunctor.FreeM.comp_map]
      apply congrArg (fun f => PFunctor.FreeM.map f loc.occurrence.complete)
      funext second
      simp [classifyFork, PFunctor.FreeM.selectedPair, classifyForkView, loc.path_eq, hc, ite_and]

/-- Every supported rich witness carries a supported second completion and
the pure success conditions checked by the contextual fork. -/
theorem contextForkWitness_success [DecidableEq ι] [∀ t, DecidableEq (spec.Range t)]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1)))
    {witness : ContextForkWitness main qb i}
    (h : some witness ∈ support (contextForkWitness main qb i cf)) :
    witness.view.second ∈ support (Cursor.completeOccurrence witness.view.occurrence) ∧
      witness.view.firstAnswer ≠ witness.view.secondAnswer ∧
      cf (PFunctor.FreeM.output main witness.view.firstPath) = some witness.label ∧
      cf (PFunctor.FreeM.output main witness.view.secondPath) = some witness.label := by
  rw [contextForkWitness,
    PFunctor.FreeM.Cursor.filterMapLocateAndForkSelected_eq_filterMapLocateAndForkBy,
    PFunctor.FreeM.Cursor.filterMapLocateAndForkBy_eq_bind_complete] at h
  obtain ⟨path, _, h⟩ := mem_support_bind_peel _ _ h
  split at h
  · cases eq_of_mem_support_pure _ h
  split at h
  · cases eq_of_mem_support_pure _ h
  obtain ⟨second, hsecond, hresult⟩ := mem_support_map_peel _ _ h
  unfold acceptContextForkWitness at hresult
  split at hresult <;> cases hresult
  exact ⟨hsecond, (classifyForkView_isSome main qb i cf _ _).mp ‹_›⟩

/-- Successful contextual forks expose the selected path, its certified
occurrence, and the independently sampled second completion. -/
theorem contextFork_success [DecidableEq ι] [∀ t, DecidableEq (spec.Range t)]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1))) {x₁ x₂ : α}
    (h : some (x₁, x₂) ∈ support (contextFork main qb i cf)) :
    ∃ (path : PFunctor.FreeM.Path main) (s : Fin (qb i + 1))
      (located : PFunctor.FreeM.Cursor.Located i main path s)
      (second : located.occurrence.Completion),
      path ∈ support (Cursor.withPath main) ∧
      cf (PFunctor.FreeM.output main path) = some s ∧
      second ∈ support (Cursor.completeOccurrence located.occurrence) ∧
      located.completion.answer ≠ second.answer ∧
      cf (PFunctor.FreeM.output main second.path) = some s ∧
      x₁ = PFunctor.FreeM.output main path ∧
      x₂ = PFunctor.FreeM.output main second.path := by
  rw [contextFork, PFunctor.FreeM.support_map] at h
  obtain ⟨result, hresult, houtputs⟩ := h
  rcases result with _ | witness
  · simp at houtputs
  · simp only [Option.map_some, contextForkWitness_outputs, Option.some.injEq,
      Prod.mk.injEq] at houtputs
    obtain ⟨rfl, rfl⟩ := houtputs
    obtain ⟨hsecond, hne, hcf₁, hcf₂⟩ := contextForkWitness_success main qb i cf hresult
    exact ⟨witness.view.firstPath, witness.label, .ofCompletion witness.view.first,
      witness.view.second, mem_support_replayFirstPath main _, hcf₁, hsecond, hne, hcf₂, rfl, rfl⟩

/-- A successful fork retains the shared cursor and both paths through its residual. -/
theorem contextFork_success_paths [DecidableEq ι] [∀ t, DecidableEq (spec.Range t)]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1))) {x₁ x₂ : α}
    (h : some (x₁, x₂) ∈ support (contextFork main qb i cf)) :
    ∃ (s : Fin (qb i + 1)) (f : PFunctor.FreeM.Path.Forked main),
      PFunctor.FreeM.Cursor.atCall (P := spec.toPFunctor) i s f.1 = true ∧
      f.Diverges ∧ cf x₁ = some s ∧ cf x₂ = some s ∧
      x₁ = PFunctor.FreeM.output main f.fst ∧ x₂ = PFunctor.FreeM.output main f.snd := by
  obtain ⟨path, s, loc, second, _, hcf, _, hne, hcf', rfl, rfl⟩ :=
    contextFork_success main qb i cf h
  let v : PFunctor.FreeM.Cursor.ForkView i main s := ⟨loc.occurrence, loc.completion, second⟩
  refine ⟨s, v.toForked, loc.occurrence.atCall_toCursor, hne, hcf, hcf', ?_, rfl⟩
  exact congrArg (PFunctor.FreeM.output main) loc.path_eq.symm

/-- Transfer first-run log invariants through a successful contextual fork.
The differing selected entries follow directly from the two completions of
the retained occurrence. -/
theorem contextFork_propertyTransfer [DecidableEq ι] [∀ t, DecidableEq (spec.Range t)]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1)))
    (P_out : α → QueryLog spec → Prop)
    (hP : ∀ {x log}, (x, log) ∈ support (replayFirstRun main) → P_out x log)
    {x₁ x₂ : α} (h : some (x₁, x₂) ∈ support (contextFork main qb i cf)) :
    ∃ (log₁ log₂ : QueryLog spec) (s : Fin (qb i + 1)),
      cf x₁ = some s ∧ cf x₂ = some s ∧
      P_out x₁ log₁ ∧ P_out x₂ log₂ ∧
      QueryLog.getQueryValue? log₁ i s ≠
        QueryLog.getQueryValue? log₂ i s := by
  obtain ⟨_, s, ⟨occurrence, first, rfl⟩, second, hpath, hcf₁, -, hne, hcf₂, rfl, rfl⟩ :=
    contextFork_success main qb i cf h
  refine ⟨_, _, s, hcf₁, hcf₂,
    hP (replayPathResult_mem_support_replayFirstRun main first.path hpath),
    hP (replayPathResult_mem_support_replayFirstRun main second.path
      (mem_support_replayFirstPath main _)), ?_⟩
  rw [getQueryValue?_completion_path_eq_answer, getQueryValue?_completion_path_eq_answer]
  exact fun heq => hne (Option.some.inj heq)

/-- The fixed-index guarded context experiment. It succeeds exactly when both
outputs select `s` and the two focused oracle answers differ. -/
def guardedContextFork [DecidableEq ι] [∀ t, DecidableEq (spec.Range t)]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1))) (s : Fin (qb i + 1)) :
    OracleComp spec (Option (α × α)) :=
  PFunctor.FreeM.Cursor.filterMapLocateAndForkAt i main s (classifyForkView main qb i cf s)

/-- The collision classifier on an optional fork view at occurrence `s`: it returns `some s` when
the two focused answers are equal and both outputs select `s` under `cf`, and `none` otherwise,
including when the occurrence is absent. -/
def collideForkView [∀ t, DecidableEq (spec.Range t)] (main : OracleComp spec α) (qb : ι → ℕ)
    (i : ι) (cf : α → Option (Fin (qb i + 1))) (s : Fin (qb i + 1)) :
    Option (PFunctor.FreeM.Cursor.ForkView i main s) → Option (Fin (qb i + 1))
  | none => none
  | some view => if view.firstAnswer = view.secondAnswer ∧
      cf (PFunctor.FreeM.output main view.firstPath) = some s ∧
      cf (PFunctor.FreeM.output main view.secondPath) = some s
      then some s else none

@[simp] private theorem collideForkView_eq_some [∀ t, DecidableEq (spec.Range t)]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι) (cf : α → Option (Fin (qb i + 1)))
    (s : Fin (qb i + 1)) (view : PFunctor.FreeM.Cursor.ForkView i main s) :
    collideForkView main qb i cf s (some view) = some s ↔
      view.firstAnswer = view.secondAnswer ∧
        cf (PFunctor.FreeM.output main view.firstPath) = some s ∧
        cf (PFunctor.FreeM.output main view.secondPath) = some s := by
  simp [collideForkView]

/-- The equal-answer collision experiment on the fixed-occurrence fork `contextForkView`: it
returns `some s` exactly when both completions of occurrence `s` select `s` under `cf` and their
focused answers coincide. Together with `guardedContextFork` it covers the success event of
`contextForkPair`. -/
def contextForkViewCollision [DecidableEq ι] [∀ t, DecidableEq (spec.Range t)]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1))) (s : Fin (qb i + 1)) :
    OracleComp spec (Option (Fin (qb i + 1))) :=
  PFunctor.FreeM.map (collideForkView main qb i cf s) (contextForkView main i s)

/-- Per-path continuation of `contextForkCollision`. Locate occurrence `s` on `path`; if it is
present, resample the focused answer and report `some s` exactly when the fresh answer collides
with the first completion's answer and the path already selected `s`. -/
def contextForkCollisionCont [DecidableEq ι] [∀ t, DecidableEq (spec.Range t)]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1))) (s : Fin (qb i + 1)) (path : PFunctor.FreeM.Path main) :
    OracleComp spec (Option (Fin (qb i + 1))) :=
  match PFunctor.FreeM.Cursor.locateAt? (P := spec.toPFunctor) i main path s with
  | none => pure none
  | some located => do
      let secondAnswer ← spec.query i
      if located.completion.answer = secondAnswer ∧ cf (PFunctor.FreeM.output main path) = some s
        then pure (some s) else pure none

/-- Equal focused answers form the sole collision branch removed by
`guardedContextFork`. -/
def contextForkCollision [DecidableEq ι] [∀ t, DecidableEq (spec.Range t)]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1))) (s : Fin (qb i + 1)) :
    OracleComp spec (Option (Fin (qb i + 1))) :=
  PFunctor.FreeM.withPath main >>= contextForkCollisionCont main qb i cf s

section eventBounds

/-- The pair of `cf`-classifications observed from the two completions of the fixed
occurrence at index `i` and position `s`: the `contextForkView`-family specialization of
`observedForkPair` over which the replay-forking squaring and partition bounds are stated. -/
def contextForkPair [DecidableEq ι] (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1))) (s : Fin (qb i + 1)) :
    OracleComp spec (Option (Option (Fin (qb i + 1)) × Option (Fin (qb i + 1)))) :=
  observedForkPair main i s cf

/-- Fixed-index success squares under two independent completions of the
PolyFun occurrence context. This is the analytic core of replay forking and
does not use query logs, replay cursors, or a bespoke oracle interpreter. -/
theorem sq_prEvent_main_le_contextForkPair [DecidableEq ι] [OracleSpec.AnswerMeasure spec]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1)))
    (hreach : PathCfReachable main qb i cf) (s : Fin (qb i + 1)) :
    Pr{let x ← main}[cf x = some s] ^ 2 ≤
      Pr{let r ← contextForkPair main qb i cf s}[r = some (some s, some s)] :=
  prEvent_sq_le_observedForkPair main i s cf s (fun path => hreach path s)

/-- Fixed-index pair success partitions into a genuine guarded fork or an
equal-answer collision, all as observations of the same `ForkView`. -/
theorem prEvent_contextForkPair_le_guarded_add_collision [DecidableEq ι]
    [∀ t, DecidableEq (spec.Range t)] [OracleSpec.AnswerMeasure spec]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1))) (s : Fin (qb i + 1)) :
    Pr{let r ← contextForkPair main qb i cf s}[r = some (some s, some s)] ≤
      Pr{let r ← guardedContextFork main qb i cf s}[r.isSome] +
        Pr{let r ← contextForkViewCollision main qb i cf s}[r = some s] := by
  let source := contextForkView main i s
  have hguard : Pr{let r ← guardedContextFork main qb i cf s}[r.isSome] =
      Pr{let v ← source}[(v.bind (classifyForkView main qb i cf s)).isSome] :=
    prEvent_map source _ _
  have hcollision : Pr{let r ← contextForkViewCollision main qb i cf s}[r = some s] =
      Pr{let v ← source}[collideForkView main qb i cf s v = some s] :=
    prEvent_map source _ _
  rw [contextForkPair, observedForkPair, prEvent_map, hguard, hcollision]
  refine (prEvent_mono source _ _ ?_).trans (prEvent_or_le source _ _)
  rintro (_ | view) <;> grind [classifyForkView, collideForkView]

/-- A cap on each answer mass bounds the collision probability, even when the
distribution depends on the query. -/
theorem prEvent_contextForkCollision_le_mul [DecidableEq ι]
    [∀ t, DecidableEq (spec.Range t)] [OracleSpec.AnswerMeasure spec]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι) {c : ℝ≥0∞}
    (hc : ∀ b, AnswerMeasure.toMeasure (spec := spec) i {b} ≤ c)
    (cf : α → Option (Fin (qb i + 1))) (s : Fin (qb i + 1)) :
    Pr{let r ← contextForkCollision main qb i cf s}[r = some s] ≤
      Pr{let x ← main}[cf x = some s] * c := by
  have hpaths : (PFunctor.FreeM.output main <$> PFunctor.FreeM.withPath main :
      OracleComp spec α) = main := PFunctor.FreeM.map_output_withPath main
  conv_rhs => rw [← hpaths, prEvent_map]
  refine prEvent_bind_le_prEvent_mul_of_forall_le _ _ _ _ (fun path hcf => ?_)
    (fun path hcf => ?_) <;> unfold contextForkCollisionCont
  case refine_2 => split <;> simp [hcf]
  split
  · simp
  rename_i loc _
  let : MeasurableSpace (spec.Range i) := ⊤
  refine (prEvent_bind_mono_of_forall_le _ _ (fun b => pure b) _
    (fun b => loc.completion.answer = b) fun b => ?_).trans ?_
  · by_cases he : loc.completion.answer = b <;> simp [he, hcf]
  · rw [bind_pure, prEvent_eq_evalDist_of_discrete, evalDist_liftM_query,
      MeasureTheory.trim_eq_self]
    simpa [Set.ofPred_eq_eq_singleton] using hc loc.completion.answer

/-- A fresh focused answer collides with the first completion's answer with
probability at most the inverse answer-space cardinality. -/
theorem prEvent_contextForkCollision_le_main_div [DecidableEq ι]
    [∀ t, DecidableEq (spec.Range t)] [OracleSpec.AnswerMeasure spec]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    [OracleSpec.AnswerMeasure.IsUniformAt spec i] [Fintype (spec.Range i)]
    (cf : α → Option (Fin (qb i + 1))) (s : Fin (qb i + 1)) :
    Pr{let r ← contextForkCollision main qb i cf s}[r = some s] ≤
      Pr{let x ← main}[cf x = some s] / Fintype.card (spec.Range i) := by
  rw [div_eq_mul_inv]
  exact prEvent_contextForkCollision_le_mul main qb i
    (fun b => (AnswerMeasure.IsUniformAt.toMeasure_singleton i b).le) cf s

/-- Requiring the colliding second completion to finish successfully can only
decrease the path-first equal-answer collision probability. -/
theorem prEvent_contextForkViewCollision_le_collision [DecidableEq ι]
    [∀ t, DecidableEq (spec.Range t)] [OracleSpec.AnswerMeasure spec]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1))) (s : Fin (qb i + 1)) :
    Pr{let r ← contextForkViewCollision main qb i cf s}[r = some s] ≤
      Pr{let r ← contextForkCollision main qb i cf s}[r = some s] := by
  unfold contextForkViewCollision contextForkView contextForkCollision
  rw [PFunctor.FreeM.Cursor.map_locateAndForkAt]
  change Pr{let r ← ofFreeM (PFunctor.FreeM.bind _ _)}[r = some s] ≤ _
  rw [ofFreeM_bind]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun path => ?_
  unfold contextForkCollisionCont
  cases hl : PFunctor.FreeM.Cursor.locateAt? (P := spec.toPFunctor) i main path s with
  | none => exact le_rfl
  | some loc =>
    rw [ofFreeM_map, prEvent_map, PFunctor.FreeM.Cursor.Located.fork_eq_map_complete,
      ofFreeM_map, prEvent_map]
    refine (prEvent_mono _ _ (fun c => loc.completion.answer = c.answer ∧
      cf (PFunctor.FreeM.output main path) = some s) ?_).trans_eq ?_
    · intro c
      simp only [Function.comp_apply, collideForkView, PFunctor.FreeM.Cursor.ForkView.firstPath,
        PFunctor.FreeM.Cursor.ForkView.firstAnswer, PFunctor.FreeM.Cursor.ForkView.secondAnswer,
        loc.path_eq]
      split <;> simp_all
    · refine (prEvent_answer_completeOccurrence loc.occurrence
        (fun b => loc.completion.answer = b ∧ cf (PFunctor.FreeM.output main path) = some s)).trans
          ?_
      dsimp only
      change Pr{let b ← (liftM (query i) : OracleComp spec (spec.Range i))}[
        loc.completion.answer = b ∧ cf (PFunctor.FreeM.output main path) = some s] = _
      conv_lhs => rw [← bind_pure (liftM (query i) : OracleComp spec (spec.Range i))]
      apply prEvent_bind_congr
      intro b
      split <;> simp_all

/-- The successful equal-answer branch of the intrinsic context experiment is
bounded by one uniform-answer collision against the original success event. -/
theorem prEvent_contextForkViewCollision_le_main_div [DecidableEq ι]
    [∀ t, DecidableEq (spec.Range t)] [OracleSpec.AnswerMeasure spec]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    [OracleSpec.AnswerMeasure.IsUniformAt spec i] [Fintype (spec.Range i)]
    (cf : α → Option (Fin (qb i + 1))) (s : Fin (qb i + 1)) :
    Pr{let r ← contextForkViewCollision main qb i cf s}[r = some s] ≤
      Pr{let x ← main}[cf x = some s] / Fintype.card (spec.Range i) :=
  (prEvent_contextForkViewCollision_le_collision main qb i cf s).trans
    (prEvent_contextForkCollision_le_main_div main qb i cf s)

/-- Fixed-occurrence forking succeeds with the usual square-minus-collision
lower bound, stated directly for the guarded PolyFun context experiment. -/
theorem sq_sub_div_le_prEvent_guardedContextFork [DecidableEq ι]
    [∀ t, DecidableEq (spec.Range t)] [OracleSpec.AnswerMeasure spec]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    [OracleSpec.AnswerMeasure.IsUniformAt spec i] [Fintype (spec.Range i)]
    (cf : α → Option (Fin (qb i + 1)))
    (hreach : PathCfReachable main qb i cf) (s : Fin (qb i + 1)) :
    let h : ℝ≥0∞ := ↑(Fintype.card (spec.Range i))
    Pr{let x ← main}[cf x = some s] ^ 2 - Pr{let x ← main}[cf x = some s] / h ≤
      Pr{let r ← guardedContextFork main qb i cf s}[r.isSome] :=
  tsub_le_iff_right.2 <|
    (sq_prEvent_main_le_contextForkPair main qb i cf hreach s).trans <|
    (prEvent_contextForkPair_le_guarded_add_collision main qb i cf s).trans <|
      add_le_add le_rfl (prEvent_contextForkViewCollision_le_main_div main qb i cf s)

/-- A fixed guarded fork is the corresponding component of the dynamic
semantic fork. -/
theorem prEvent_guardedContextFork_eq_contextFork_component [DecidableEq ι]
    [∀ t, DecidableEq (spec.Range t)] [OracleSpec.AnswerMeasure spec]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1))) (s : Fin (qb i + 1)) :
    Pr{let r ← guardedContextFork main qb i cf s}[r.isSome] =
      Pr{let r ← contextFork main qb i cf}[r.map (cf ∘ Prod.fst) = some (some s)] := by
  let : ∀ a, MeasurableSpace (spec.toPFunctor.B a) := fun _ => ⊤
  have : ∀ a, DiscreteMeasurableSpace (spec.toPFunctor.B a) := fun _ => ⟨fun _ => trivial⟩
  let stop := fun t : Fin (qb i + 1) => PFunctor.FreeM.Cursor.atCall (P := spec.toPFunctor)
    (program := main) i t
  let accept := fun r : PFunctor.FreeM.Path.Forked main =>
    r.Diverges ∧ cf (PFunctor.FreeM.output main r.snd) = some s
  let hit := fun r : PFunctor.FreeM.Path.Forked main =>
    cf (PFunctor.FreeM.output main r.fst) = some s ∧ accept r
  have hfixed : Pr{let r ← guardedContextFork main qb i cf s}[r.isSome] =
      Pr{let r ← ofFreeM (PFunctor.FreeM.forkUntil main (stop s))}[hit r] := by
    rw [← prEvent_locateAndForkAt main i s hit (fun _ _ _ _ hd h => hd h.2.1)]
    unfold guardedContextFork PFunctor.FreeM.Cursor.filterMapLocateAndForkAt
    change Pr{let r ← ofFreeM (PFunctor.FreeM.map (β := Option (α × α)) _ _)}[r.isSome] = _
    rw [ofFreeM_map, prEvent_map]
    apply prEvent_congr
    rintro (_ | v)
    · simp
    · simp only [Option.bind_some, classifyForkView_isSome, Option.elim, hit, accept]
      exact and_left_comm
  rw [hfixed, contextFork_eq_forkBy, contextForkPaths_eq_forkBy]
  change _ = Pr{let r ← ofFreeM (PFunctor.FreeM.map (β := Option (α × α)) _ _)}[
    r.map (cf ∘ Prod.fst) = some (some s)]
  rw [ofFreeM_map, prEvent_map]
  let chosen := fun result : Option (Fin (qb i + 1) × PFunctor.FreeM.Path.Forked main) =>
    result.elim False fun r => r.1 = s ∧ accept r.2
  rw [prEvent_congr_of_support _ _ chosen (by
    rintro (_ | ⟨t, r⟩) hr
    · simp [chosen]
    have ht := ((PFunctor.FreeM.some_mem_support_forkBy_iff main cf stop t r).mp hr).1
    simp only [chosen, Option.bind_some, Option.elim, classifyFork,
      PFunctor.FreeM.selectedPair, accept]
    split <;> simp [ht] <;> grind only)]
  classical
  rw [prEvent_eq_wpFold_lintegral, prEvent_eq_wpFold_lintegral]
  refine Eq.trans ?_ ((PFunctor.FreeM.wpFold_lintegral_forkBy_eq_forkUntil
    (P := spec.toPFunctor) (fun a => AnswerMeasure.toMeasure (spec := spec) a) main cf stop s
    (fun r => if accept r then 1 else 0)).symm.trans ?_)
  · refine congrArg _ (funext fun r => ?_)
    simp [hit, ite_and]
  · refine congrArg _ (funext fun r => ?_)
    rcases r with _ | ⟨t, r⟩
    · simp [chosen]
    · by_cases h : t = s <;> simp [chosen, h]

open PFunctor.FreeM in
/-- At a reachable selector the equal-answer event on the two completed paths has
exactly the weight assigned to the diagonal by the stopping rule. -/
theorem prEvent_contextForkViewCollision_eq_replyAgreement [DecidableEq ι]
    [∀ t, DecidableEq (spec.Range t)] [OracleSpec.AnswerMeasure spec]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1)))
    (hreach : PathCfReachable main qb i cf) (s : Fin (qb i + 1)) :
    Pr{let r ← contextForkViewCollision main qb i cf s}[r = some s] =
      @replyAgreement spec.toPFunctor α (fun _ => ⊤) OracleSpec.AnswerMeasure.toMeasure
        main (Cursor.atCall i s) (fun x => if cf x = some s then 1 else 0) := by
  classical
  let : ∀ a, MeasurableSpace (spec.toPFunctor.B a) := fun _ => ⊤
  have : ∀ a, DiscreteMeasurableSpace (spec.toPFunctor.B a) := fun _ => ⟨fun _ => trivial⟩
  let good := fun x => cf x = some s
  let agree := fun r : Path.Forked main => head? r.1.residual ≠ none ∧ ¬r.Diverges ∧
    good (output main r.fst) ∧ good (output main r.snd)
  have miss : ∀ path, Cursor.locateAt? (P := spec.toPFunctor) i main path s = none →
      ∀ r : Path.Forked main, r.fst = path → ¬r.Diverges → ¬agree r := by
    rintro path h r hr _ ⟨_, _, h₁, _⟩
    rw [hr] at h₁
    simpa [h] using hreach path s h₁
  have event : Pr{let r ← contextForkViewCollision main qb i cf s}[r = some s] =
      Pr{let v ← contextForkView main i s}[v.elim False fun w => agree w.toForked] := by
    refine (prEvent_map (contextForkView main i s) (collideForkView main qb i cf s)
      (· = some s)).trans ?_
    apply prEvent_congr
    rintro (_ | view)
    · simp [collideForkView]
    · have hh : head? view.toForked.1.residual ≠ none := Option.some_ne_none i
      simp [agree, good, hh, collideForkView]
  rw [event, contextForkView, prEvent_locateAndForkAt main i s agree miss,
    prEvent_eq_wpFold_lintegral, replyAgreement_eq_wpFold_forkUntil]
  refine congrArg _ (funext fun r => ?_)
  by_cases h₁ : cf (output main r.fst) = some s <;>
    by_cases h₂ : cf (output main r.snd) = some s <;> simp [agree, good, h₁, h₂, Set.indicator]

/-- The unequal-reply contribution at occurrence `n`, integrated over the shared prefix. -/
noncomputable def replayValue [DecidableEq ι] [OracleSpec.AnswerMeasure spec]
    (x : OracleComp spec α) (a : ι) (n : ℕ)
    (accept : α → ℝ≥0∞) : ℝ≥0∞ :=
  letI : ∀ i, MeasurableSpace (spec.toPFunctor.B i) := fun _ => ⊤
  let ν := fun i => OracleSpec.AnswerMeasure.toMeasure (spec := spec) i
  PFunctor.FreeM.replyDivergence (P := spec.toPFunctor) ν x
    (PFunctor.FreeM.Cursor.atCall a n) accept

/-- Exact success on the original program. Neither uniform replies nor a
separate reachability premise are needed. -/
theorem contextFork_fold [DecidableEq ι] [∀ t, DecidableEq (spec.Range t)]
    [OracleSpec.AnswerMeasure spec] (x : OracleComp spec α) (qb : ι → ℕ) (a : ι)
    (choose : α → Option (Fin (qb a + 1))) :
    Pr{let r ← contextFork x qb a choose}[r.isSome] =
      ∑ i : Fin (qb a + 1), replayValue x a i (fun y => if choose y = some i then 1 else 0) := by
  let : ∀ i, MeasurableSpace (spec.toPFunctor.B i) := fun _ => ⊤
  have : ∀ i, DiscreteMeasurableSpace (spec.toPFunctor.B i) := fun _ => ⟨fun _ => trivial⟩
  rw [contextFork_eq_forkBy x qb a choose]
  change Pr{let r ← (fun result => result.bind (classifyFork x qb a choose)) <$>
    contextForkPaths x qb a choose}[r.isSome] = _
  rw [prEvent_map, contextForkPaths_eq_forkBy, prEvent_eq_wpFold_lintegral]
  refine Eq.trans ?_ (PFunctor.FreeM.wpFold_lintegral_forkBy_diverges (P := spec.toPFunctor)
    (fun i => OracleSpec.AnswerMeasure.toMeasure (spec := spec) i) x choose
    (fun i => PFunctor.FreeM.Cursor.atCall a i))
  refine congrArg _ (funext fun result => ?_)
  cases result <;> simp [Set.indicator]

open PFunctor.FreeM in
private theorem PathCfReachable.head_ne_none [DecidableEq ι]
    {main : OracleComp spec α} {qb : ι → ℕ} {i : ι} {cf : α → Option (Fin (qb i + 1))}
    (hreach : PathCfReachable main qb i cf) (s : Fin (qb i + 1)) (path : Path main)
    (hs : cf (output main path) = some s) :
    head? (Path.cut main (Cursor.atCall i s) path).1.residual ≠ none :=
  (Path.head?_residual_cut_atCall_ne_none_iff i s main path).2
    ((Cursor.locateAt?_isSome_iff_lt_occurrences i main path s).1 (hreach path s hs))

/-- Retain exactly those equal-answer forks whose two outputs both select the
focused occurrence. No uniformity or upper bound on individual answer masses is needed. -/
theorem sum_sq_prEvent_le_contextFork_add_viewCollision [DecidableEq ι]
    [∀ t, DecidableEq (spec.Range t)] [OracleSpec.AnswerMeasure spec]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1)))
    (hreach : PathCfReachable main qb i cf) :
    ∑ s, Pr{let x ← main}[cf x = some s] ^ 2 ≤
      Pr{let r ← contextFork main qb i cf}[r.isSome] +
        ∑ s, Pr{let r ← contextForkViewCollision main qb i cf s}[r = some s] := by
  let : ∀ a, MeasurableSpace (spec.toPFunctor.B a) := fun _ => ⊤
  have : ∀ a, DiscreteMeasurableSpace (spec.toPFunctor.B a) := fun _ => ⟨fun _ => trivial⟩
  have key := PFunctor.FreeM.forking_bound_with_agreement (P := spec.toPFunctor)
    (fun a => OracleSpec.AnswerMeasure.toMeasure (spec := spec) a) main cf
    (fun s => PFunctor.FreeM.Cursor.atCall (P := spec.toPFunctor) i s)
    hreach.head_ne_none
  rw [PFunctor.FreeM.wpFold_lintegral_forkBy_diverges] at key
  rw [contextFork_fold]
  simp only [prEvent_contextForkViewCollision_eq_replyAgreement main qb i cf hreach,
    prEvent_eq_wpFold_lintegral]
  exact key

/-- **The additive forking bound.** If every run whose output selects `s` makes more than `s`
queries with input `i`, then the sum over `s` of the squared probability that the output selects
`s` is at most the probability that the fork succeeds plus the probability that the output
selects an index, multiplied by the largest allowed answer mass `c`. -/
theorem sum_sq_prEvent_le_contextFork [DecidableEq ι] [∀ t, DecidableEq (spec.Range t)]
    [OracleSpec.AnswerMeasure spec]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    {c : ℝ≥0∞} (hc : ∀ b, OracleSpec.AnswerMeasure.toMeasure (spec := spec) i {b} ≤ c)
    (cf : α → Option (Fin (qb i + 1)))
    (hreach : PathCfReachable main qb i cf) :
    ∑ s, Pr{let x ← main}[cf x = some s] ^ 2 ≤
      Pr{let r ← contextFork main qb i cf}[r.isSome] +
        c * ∑ s, Pr{let x ← main}[cf x = some s] := by
  let : ∀ a, MeasurableSpace (spec.toPFunctor.B a) := fun _ => ⊤
  have : ∀ a, DiscreteMeasurableSpace (spec.toPFunctor.B a) := fun _ => ⟨fun _ => trivial⟩
  have key := PFunctor.FreeM.forking_bound (P := spec.toPFunctor)
    (fun a => OracleSpec.AnswerMeasure.toMeasure (spec := spec) a) main cf
    (fun s => PFunctor.FreeM.Cursor.atCall (P := spec.toPFunctor) i s)
    (c := c)
    (fun s cursor hstop a ha b => by
      rw [PFunctor.FreeM.Cursor.head?_residual_of_atCall hstop] at ha
      cases ha
      exact hc b)
    hreach.head_ne_none
  rw [PFunctor.FreeM.wpFold_lintegral_forkBy_diverges] at key
  rw [contextFork_fold]
  simp only [prEvent_eq_wpFold_lintegral]
  exact key

/-- Direct probability bound for the canonical context fork. With `acc` the probability that the
output selects an index, `q` the number of indices and `h` the number of answers, the fork
succeeds with probability at least `acc * (acc / q - 1 / h)`. -/
theorem le_prEvent_isSome_contextFork [DecidableEq ι] [∀ t, DecidableEq (spec.Range t)]
    [OracleSpec.AnswerMeasure spec]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    [OracleSpec.AnswerMeasure.IsUniformAt spec i] [Fintype (spec.Range i)]
    (cf : α → Option (Fin (qb i + 1)))
    (hreach : PathCfReachable main qb i cf) :
    (let acc : ℝ≥0∞ := ∑ s, Pr{let x ← main}[cf x = some s]
     let h : ℝ≥0∞ := Fintype.card (spec.Range i)
     let q := qb i + 1
     acc * (acc / q - h⁻¹)) ≤ Pr{let r ← contextFork main qb i cf}[r.isSome] := by
  dsimp only
  set ps : Fin (qb i + 1) → ℝ≥0∞ := fun s => Pr{let x ← main}[cf x = some s]
  set h : ℝ≥0∞ := ↑(Fintype.card (spec.Range i))
  have hsum : (∑ s, ps s) ≠ ⊤ :=
    ne_top_of_le_ne_top one_ne_top (sum_prEvent_eq_some_le_one main cf)
  have hcs : (∑ s, ps s) * ((∑ s, ps s) / ((qb i + 1 : ℕ) : ℝ≥0∞)) ≤ ∑ s, ps s ^ 2 := by
    have := ENNReal.sq_sum_div_card_le_sum_sq Finset.univ ps
    rwa [Finset.card_univ, Fintype.card_fin, sq, mul_div_assoc] at this
  calc (∑ s, ps s) * ((∑ s, ps s) / ((qb i + 1 : ℕ) : ℝ≥0∞) - h⁻¹)
      = (∑ s, ps s) * ((∑ s, ps s) / ((qb i + 1 : ℕ) : ℝ≥0∞)) - (∑ s, ps s) * h⁻¹ :=
        ENNReal.mul_sub fun _ _ => hsum
    _ ≤ ∑ s, ps s ^ 2 - h⁻¹ * ∑ s, ps s := by
        rw [mul_comm (∑ s, ps s) h⁻¹]
        exact tsub_le_tsub_right hcs _
    _ ≤ _ := tsub_le_iff_right.2 (sum_sq_prEvent_le_contextFork main qb i
      (fun b => (OracleSpec.AnswerMeasure.IsUniformAt.toMeasure_singleton i b).le) cf hreach)

end eventBounds

end quantitative

end OracleComp
