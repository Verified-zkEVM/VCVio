/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.OracleComp.SimSemantics.StateT.StateSeparating
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.EvalDist.Monad.Disagreement.Measure
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.SimSemantics.Append.Core

/-! # Stateful oracles

A `StatefulOracle I E` answers queries to `E` using private state and queries to `I`. It bundles a
stateful handler `QueryImpl.Stateful I E σ` with its state type `σ` and a computation `init` that
chooses the starting state, so a game can quantify over oracles without fixing their state type.
`ofHandler h s₀` bundles a handler with a fixed start.

Examples: `ofStateless` wraps a stateless handler, `empty` answers the empty interface, `fresh`
draws independent uniform answers, `cached` is the lazy random oracle, `fixedTable` answers from a
function and caches the answers, and `prod` runs two oracles side by side. `route` rewrites
another interface into this one.

There are two runners.
* The logged runners `run`, `runFrom` and `resume` return a `StatefulOracle.RunResult`: the
  output, the final private state and the ordered log of the queries to `E`.
* `experiment` runs a program over `I + E` against `withImports`, which passes the `I` queries
  through. It draws the initial state once with `runGame`, so a game can run several stages as
  one `StateT` computation and share the oracle state between them.

The theorem `map_output_run_withImports` says the two runners return the same output.

When `I` and `E` are the same interface, instance resolution lifts into the right summand of
`I + I`, so `liftComp p (I + I)` and `(QueryImpl.id' I).addLift routing` send import queries to
the exposed oracle. Name the embedding instead, as in
`liftComp p (I + I) (h := ⟨OracleQuery.subSpec_add_left.monadLift⟩)`, and write a routing handler
as the sum of two such lifts, one into each summand.

## Main definitions

* `StatefulOracle I E`: a state type, a computation `init` in `OracleComp I` that produces the
  initial state, and a stateful handler `impl` for the queries of `E`.
* `StatefulOracle.RunResult Γ α`: the output, final state and log of queries to `E` of a run of `Γ`.
* `StatefulOracle.runFrom`, `StatefulOracle.run` and `StatefulOracle.resume`: run a program from a
  given state, from `init`, or from the final state of a previous result.
* `StatefulOracle.GeneratedBy program result`: `result` lies in the support of `run program`.
* `StatefulOracle.withImports`, `StatefulOracle.runGame` and `StatefulOracle.experiment`: the
  staged runner for programs over `I + E`.

## Main statements

* `StatefulOracle.run_bind`: running `program >>= next` is running `program` and then resuming
  with `next`. `init` runs once.
* `StatefulOracle.mem_support_logged_of_generatedBy`: the output and log of a generated result are
  a possible output of `program.withQueryLog`.
* `StatefulOracle.run_bind_success_le`: the success probability of a two-phase run is at most the
  probability of an exceptional result of the first phase plus the integral of an error bound for
  the second phase over the other results.
* `StatefulOracle.map_output_run_withImports`: the logged and staged runners return the same
  output.

## Implementation notes

The definition of `StatefulOracle.GeneratedBy` is not exposed to other modules;
`StatefulOracle.generatedBy_iff_mem_support` unfolds it. The success bounds use types in `Type`,
as do the probability lemmas they apply.
-/

public section

universe u v w

/-- An implementation of `E` with private state initialized by `init` and access to `I`.
The bundle packages the state type of `QueryImpl.Stateful` so a game can accept any such
implementation. Use `ofHandler h s₀` for a fixed start. `run` gives a logged run and `experiment`
runs a program over `I + E`; `map_output_run_withImports` says their outputs agree. -/
structure StatefulOracle {ι κ : Type*} (I : OracleSpec ι) (E : OracleSpec.{_, v} κ) where
  /-- Private state shared by successive queries. -/
  State : Type v
  /-- Initial state drawn once by `run` or `runGame`. -/
  init : OracleComp I State
  /-- Answer a query to `E` and update the private state using queries to `I`. -/
  impl : QueryImpl.Stateful I E State

namespace StatefulOracle

/-- The result of a run of `Γ`: the output, the final state, and the log of queries to `E`.
Its constructor is private: only the functions in this file build values. That a value is a
possible result of a run is the separate statement `StatefulOracle.GeneratedBy`. -/
structure RunResult {ι κ : Type*} {I : OracleSpec ι} {E : OracleSpec.{_, v} κ}
    (Γ : StatefulOracle I E) (α : Type w) where
  private mk ::
  /-- Returned value of the completed phase. -/
  output : α
  /-- Private state after the completed phase. -/
  state : Γ.State
  /-- Ordered queries to `E` and answers, accumulated across resumed phases. -/
  trace : OracleSpec.QueryLog E

/-- Two run results are equal when their outputs, states and logs are equal. -/
@[ext] theorem RunResult.ext {ι κ : Type*} {I : OracleSpec ι}
    {E : OracleSpec.{_, v} κ} {Γ : StatefulOracle I E} {α : Type w}
    {a b : RunResult Γ α} (output : a.output = b.output)
    (state : a.state = b.state) (trace : a.trace = b.trace) : a = b := by
  cases a
  cases b
  simp_all

section runners

variable {ι : Type*} {κ : Type u} {I : OracleSpec ι} {E : OracleSpec.{u, u} κ}
    (Γ : StatefulOracle I E) {α β : Type u}

/-- Run `program` from the state `s`, without `init`, logging its queries to `E` and their
answers. Queries that the handler makes to `I` are not logged. -/
def runFrom (s : Γ.State) (program : OracleComp E α) :
    OracleComp I (RunResult Γ α) :=
  (fun p => RunResult.mk p.1.1 p.2 p.1.2) <$>
    Γ.impl.runState s program.withQueryLog

/-- Run `init` once, then run `program` from the resulting state. The result keeps the output,
the final state and the log of queries to `E`. -/
def run (program : OracleComp E α) :
    OracleComp I (RunResult Γ α) :=
  Γ.init >>= fun s => Γ.runFrom s program

/-- Run the next phase `next previous.output` from the final state of `previous`, without `init`.
The log of the result is the log of `previous` followed by the queries of the new phase. -/
def resume (previous : RunResult Γ α) (next : α → OracleComp E β) :
    OracleComp I (RunResult Γ β) :=
  (fun result => RunResult.mk result.output result.state
    (previous.trace ++ result.trace)) <$> Γ.runFrom previous.state (next previous.output)

/-- `result` is a possible result of `Γ.run program`: it lies in the support of the run, in which
every answer of an `I` oracle counts as possible. If the answer distribution of `I` gives some
answers probability zero, a generated result need not have positive probability. -/
def GeneratedBy (program : OracleComp E α) (result : RunResult Γ α) : Prop :=
  result ∈ support (Γ.run program)

/-- A result is generated by `program` exactly when it lies in the support of `Γ.run program`.
Other modules use this lemma to unfold `StatefulOracle.GeneratedBy`, whose definition is not
exposed to them. -/
theorem generatedBy_iff_mem_support (program : OracleComp E α)
    (result : RunResult Γ α) :
    Γ.GeneratedBy program result ↔ result ∈ support (Γ.run program) :=
  Iff.rfl

/-- Initialization is performed before the first phase. -/
theorem run_eq (program : OracleComp E α) :
    Γ.run program = Γ.init >>= fun s => Γ.runFrom s program := by
  simp [run]

/-- The output, state and log of `runFrom` all come from one run of the handler on the logged
program `program.withQueryLog`. -/
theorem runFrom_observe (s : Γ.State) (program : OracleComp E α) :
    (fun a => (a.output, a.state, a.trace)) <$> Γ.runFrom s program =
      (fun p => (p.1.1, p.2, p.1.2)) <$>
        Γ.impl.runState s program.withQueryLog := by
  simp [runFrom, Functor.map_map]

/-- A pure phase returns its input without changing state or adding queries. -/
@[simp] theorem runFrom_pure (s : Γ.State) (x : α) :
    (fun a => (a.output, a.state, a.trace)) <$> Γ.runFrom s (pure x) =
      pure (x, s, []) := by
  simp [runFrom]

/-- Dropping the log from `runFrom` gives the plain stateful run of the handler. -/
theorem runFrom_eraseTrace (s : Γ.State) (program : OracleComp E α) :
    (fun a => (a.output, a.state)) <$> Γ.runFrom s program =
      Γ.impl.runState s program := by
  have erase : Prod.fst <$> program.withQueryLog = program := by
    exact loggingOracle.fst_map_run_simulateQ program
  have h := congrArg (Γ.impl.runState s) erase
  simpa [runFrom, QueryImpl.Stateful.runState, monad_norm] using h

/-- Sequential phases share state and concatenate their logs in execution order. -/
theorem runFrom_bind (s : Γ.State) (program : OracleComp E α)
    (next : α → OracleComp E β) :
    Γ.runFrom s (program >>= next) = Γ.runFrom s program >>= fun a => Γ.resume a next := by
  simp [runFrom, resume, OracleComp.withQueryLog_bind, QueryImpl.Stateful.runState,
    monad_norm]

/-- Resumption does not repeat init. -/
theorem run_bind (program : OracleComp E α)
    (next : α → OracleComp E β) :
    Γ.run (program >>= next) =
      Γ.run program >>= fun a => Γ.resume a next := by
  simp only [run, runFrom_bind, bind_assoc]

/-- The output and log of a generated result are a possible output of `program.withQueryLog`.
The stateful handler may restrict the possible answers, but it cannot produce an execution of
`program` that the program alone could not. The statement assumes no answer distribution. -/
theorem mem_support_logged_of_generatedBy (program : OracleComp E α)
    (result : RunResult Γ α) (generated : Γ.GeneratedBy program result) :
    (result.output, result.trace) ∈ support program.withQueryLog := by
  rw [GeneratedBy, run_eq, mem_support_bind_iff] at generated
  obtain ⟨s, _, reached⟩ := generated
  have observed : (result.output, result.state, result.trace) ∈ support
      ((fun a : RunResult Γ α => (a.output, a.state, a.trace)) <$> Γ.runFrom s program) := by
    rw [support_map]
    exact Set.mem_image_of_mem _ reached
  rw [runFrom_observe, support_map] at observed
  obtain ⟨⟨⟨out, trace⟩, finalState⟩, hrun, heq⟩ := observed
  have hlogged : (out, trace) ∈ support program.withQueryLog := by
    apply OracleComp.support_simulateQ_run'_subset Γ.impl program.withQueryLog s
    rw [StateT.run'_eq, support_map]
    exact Set.mem_image_of_mem Prod.fst hrun
  have same : (out, trace) = (result.output, result.trace) := by
    simpa only [Prod.mk.injEq] using congrArg (fun p => (p.1, p.2.2)) heq
  exact same ▸ hlogged

end runners

section successBounds

open MeasureTheory
open scoped ENNReal

variable {ι : Type*} {κ : Type} {I : OracleSpec ι} {E : OracleSpec.{0, 0} κ}
  (Γ : StatefulOracle I E) {α X : Type} [EvalDistSemantics (OracleComp I)]
  [LawfulEvalDistSemantics (OracleComp I)]

/-- **Success bound for a two-phase run.** Run `first`, then resume with `next`; the continuation
receives only the output of `first`, and the oracle keeps the state and log. Suppose that,
integrated over the results `b` of `first` outside the event `Exceptional`, the success
probability of the resumed phase is at most the integral of `error b`. Then the success
probability of `Γ.run (first >>= next)` is at most the probability of `Exceptional` plus that
integral. `Exceptional` and `error` may inspect the full result of `first`, including its state
and log. The bound assumes no independence and does not normalize by the mass of `first`. -/
theorem run_bind_success_le (first : OracleComp E α) (next : α → OracleComp E X)
    (Exceptional : RunResult Γ α → Prop) (Success : X → Prop)
    (error : RunResult Γ α → ENNReal)
    (hsuffix : letI : MeasurableSpace (RunResult Γ α) := ⊤
      (∫⁻ b in {b | ¬ Exceptional b},
        Pr{let result ← Γ.resume b next}[Success result.output] ∂𝒟[Γ.run first]) ≤
      ∫⁻ b in {b | ¬ Exceptional b}, error b ∂𝒟[Γ.run first]) :
    let : MeasurableSpace (RunResult Γ α) := ⊤
    Pr{let result ← Γ.run (first >>= next)}[Success result.output] ≤
      Pr{let b ← Γ.run first}[Exceptional b] +
        ∫⁻ b in {b | ¬ Exceptional b}, error b ∂𝒟[Γ.run first] := by
  let : MeasurableSpace (RunResult Γ α) := ⊤
  rw [Γ.run_bind]
  exact (prEvent_bind_le_prEvent_add_lintegral_ae (Γ.run first)
    (fun b => Γ.resume b next) Exceptional (fun result => Success result.output)
    (fun b => Pr{let result ← Γ.resume b next}[Success result.output])
    (Filter.Eventually.of_forall (fun _ _ => le_rfl))).trans (add_le_add le_rfl hsuffix)

/-- The bound of `StatefulOracle.run_bind_success_le`, from the stronger hypothesis that almost
every result `b` of `first` outside `Exceptional` resumes to success with probability at most
`error b`. -/
theorem run_bind_success_le_ae (first : OracleComp E α) (next : α → OracleComp E X)
    (Exceptional : RunResult Γ α → Prop) (Success : X → Prop)
    (error : RunResult Γ α → ENNReal)
    (hsuffix : letI : MeasurableSpace (RunResult Γ α) := ⊤
      ∀ᵐ b ∂𝒟[Γ.run first], ¬ Exceptional b →
        Pr{let result ← Γ.resume b next}[Success result.output] ≤ error b) :
    let : MeasurableSpace (RunResult Γ α) := ⊤
    Pr{let result ← Γ.run (first >>= next)}[Success result.output] ≤
      Pr{let b ← Γ.run first}[Exceptional b] +
        ∫⁻ b in {b | ¬ Exceptional b}, error b ∂𝒟[Γ.run first] := by
  let : MeasurableSpace (RunResult Γ α) := ⊤
  rw [Γ.run_bind]
  exact prEvent_bind_le_prEvent_add_lintegral_ae (Γ.run first)
    (fun b => Γ.resume b next) Exceptional (fun result => Success result.output) error hsuffix

/-- The bound of `StatefulOracle.run_bind_success_le_ae` with a constant error: if almost every
result of `first` outside `Exceptional` resumes to success with probability at most `error`, the
success probability is at most the probability of `Exceptional` plus `error`. It holds even when
`first` can fail. -/
theorem run_bind_success_le_uniform (first : OracleComp E α)
    (next : α → OracleComp E X)
    (Exceptional : RunResult Γ α → Prop) (Success : X → Prop) (error : ENNReal)
    (hsuffix : letI : MeasurableSpace (RunResult Γ α) := ⊤
      ∀ᵐ b ∂𝒟[Γ.run first], ¬ Exceptional b →
        Pr{let result ← Γ.resume b next}[Success result.output] ≤ error) :
    Pr{let result ← Γ.run (first >>= next)}[Success result.output] ≤
      Pr{let b ← Γ.run first}[Exceptional b] + error := by
  let : MeasurableSpace (RunResult Γ α) := ⊤
  apply (Γ.run_bind_success_le_ae first next Exceptional Success (fun _ => error)
    hsuffix).trans
  apply add_le_add le_rfl
  calc
    _ ≤ ∫⁻ _, error ∂𝒟[Γ.run first] := by
      simpa only [Measure.restrict_univ] using
        (lintegral_mono_set (f := fun _ => error)
          (μ := 𝒟[Γ.run first]) (Set.subset_univ {b | ¬ Exceptional b}))
    _ = error * 𝒟[Γ.run first] Set.univ := lintegral_const error
    _ ≤ error := mul_le_of_le_one_right' (evalDist_apply_univ_le_one (Γ.run first))

end successBounds

section constructors

open OracleComp OracleSpec

variable {ι κ δ : Type*} {I : OracleSpec ι} {spec : OracleSpec.{_, v} δ}

/-- Bundle a stateful handler with a fixed starting state. -/
@[expose, reducible] def ofHandler {σ : Type v} (h : QueryImpl.Stateful I spec σ) (s₀ : σ) :
    StatefulOracle I spec := ⟨σ, pure s₀, h⟩

/-- Lift a stateless query handler to an oracle with unit state. -/
@[expose, reducible] def ofStateless (impl : QueryImpl spec (OracleComp I)) :
    StatefulOracle I spec :=
  ofHandler (QueryImpl.Stateful.ofStateless impl) PUnit.unit

/-- The empty interface admits no queries. -/
@[expose, reducible] def empty : StatefulOracle I emptySpec.{w, v} := ofStateless QueryImpl.empty

/-- Sample an independent uniform answer to each query. -/
@[expose, reducible] def fresh (spec : OracleSpec.{_, 0} δ) [∀ i, SampleableType (spec.Range i)] :
    StatefulOracle unifSpec spec :=
  ofStateless uniformSampleImpl

/-- Sample a uniform answer on the first query to each key and cache it for later queries. -/
@[expose, reducible] def cached {δ : Type} (spec : OracleSpec.{0, 0} δ) [DecidableEq δ]
    [∀ i, SampleableType (spec.Range i)] : StatefulOracle unifSpec spec :=
  ofHandler spec.randomOracle ∅

/-- Answer each key from the fixed function `g`, recording the answers in a cache. -/
@[expose, reducible] def fixedTable {δ : Type u} (keyed : OracleSpec.{u, u} δ) [DecidableEq δ]
    (g : ∀ t, keyed t) : StatefulOracle I keyed :=
  ofHandler ((QueryImpl.ofFn g).liftTarget (OracleComp I)).withCaching ∅

/-- Route each query to its summand. The factors keep separate private states and share imports. -/
@[expose, reducible] def prod {other : OracleSpec.{_, v} κ} (a : StatefulOracle I spec)
    (b : StatefulOracle I other) : StatefulOracle I (spec + other) where
  State := a.State × b.State
  init := do return (← a.init, ← b.init)
  impl := a.impl.parallelStateT b.impl

/-- Interpret queries to another interface by routing them into this oracle, which keeps its
state. -/
@[expose, reducible] def route {other : OracleSpec.{_, v} κ} (oracle : StatefulOracle I spec)
    (routing : QueryImpl other (OracleComp spec)) : StatefulOracle I other where
  State := oracle.State
  init := oracle.init
  impl := oracle.impl ∘ₛ routing

end constructors

section experiment

open OracleComp OracleSpec

variable {ι δ : Type*} {I : OracleSpec.{_, v} ι} {spec : OracleSpec.{_, v} δ} {α : Type v}

/-- Pass import queries through and answer queries to the exposed interface in private state. -/
@[expose, reducible] def withImports (oracle : StatefulOracle I spec) :
    StatefulOracle I (I + spec) where
  State := oracle.State
  init := oracle.init
  impl := I.passthrough + oracle.impl

/-- Draw the initial state once and return the result of the game. -/
@[expose] def runGame (oracle : StatefulOracle I spec)
    (game : StateT oracle.State (OracleComp I) α) : OracleComp I α :=
  do game.run' (← oracle.init)

/-- Run a program over the import and exposed interfaces from a freshly initialized state. -/
@[expose] def experiment (oracle : StatefulOracle I spec) (program : OracleComp (I + spec) α) :
    OracleComp I α :=
  oracle.runGame (simulateQ oracle.withImports.impl program)

end experiment

section logged

variable {ι δ : Type u} {I : OracleSpec.{u, u} ι} {spec : OracleSpec.{u, u} δ} {α : Type u}

/-- Projecting the logged result gives the output of the experiment. -/
theorem map_output_run_withImports (oracle : StatefulOracle I spec)
    (program : OracleComp (I + spec) α) :
    RunResult.output <$> oracle.withImports.run program = oracle.experiment program := by
  rw [run_eq, _root_.map_bind]
  apply bind_congr
  intro s
  have h := congrArg (Prod.fst <$> ·) (oracle.withImports.runFrom_eraseTrace s program)
  simpa only [Functor.map_map, Function.comp_def, StateT.run'_eq, QueryImpl.Stateful.runState]
    using h

end logged

end StatefulOracle
