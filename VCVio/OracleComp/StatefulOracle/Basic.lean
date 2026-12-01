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

A `StatefulOracle I E` answers queries to `E` using private state and queries to `I`.
Its `init` computation chooses the starting state. Use `pure s₀` for a fixed start.
State-separating composition uses the explicit state index in `QueryImpl.Stateful I E σ`.
The bundle hides that index so games can quantify over oracles. `ofHandler h s₀` bundles a handler.

`fresh` draws independent uniform answers, `cached` samples each key on demand, and `prod`
runs two oracles side by side. The logged runners `run`, `runFrom` and `resume` return a
`StatefulOracle.RunResult`. Games can also compose stages with `runStage` and draw the initial
state once with `runGame`. The theorem `map_output_run_withImports` identifies their outputs.
-/

public section

namespace OracleComp

variable {ι κ α : Type} {L : OracleSpec ι} {R : OracleSpec κ}

/-- Send every query of a program to the left summand of a combined interface. -/
abbrev liftLeft (program : OracleComp L α) (R : OracleSpec κ) : OracleComp (L + R) α :=
  liftComp program (L + R) (h := ⟨OracleQuery.subSpec_add_left.monadLift⟩)

/-- Send every query of a program to the right summand of a combined interface. -/
abbrev liftRight (program : OracleComp R α) (L : OracleSpec ι) : OracleComp (L + R) α :=
  liftComp program (L + R) (h := ⟨OracleQuery.subSpec_add_right.monadLift⟩)

end OracleComp

/-- An implementation of `E` with private state initialized by `init` and access to `I`.
The bundle packages the state index of `QueryImpl.Stateful` so a game can accept any such
implementation. Use `ofHandler h s₀` for a fixed start. `fresh` samples independent answers,
`cached` samples once per key, and `prod` combines interfaces. The logged runners `run`,
`runFrom`, and `resume` return a `RunResult`. Games use `runStage` and `runGame` to share state
across stages. `map_output_run_withImports` identifies the two runners’ outputs. -/
structure StatefulOracle {ι κ : Type} (I : OracleSpec ι) (E : OracleSpec κ) where
  /-- Private state shared by successive queries. -/
  State : Type
  /-- Initial state drawn once by `run` or `runGame`. -/
  init : OracleComp I State
  /-- Answer a query to `E` and update the private state using queries to `I`. -/
  impl : QueryImpl.Stateful I E State

namespace StatefulOracle

/-- Output, final private state, and ordered query log of a run. -/
structure RunResult {ι κ : Type} {I : OracleSpec ι} {E : OracleSpec κ}
    (Γ : StatefulOracle I E) (α : Type) where
  private mk ::
  /-- Returned value of the completed phase. -/
  output : α
  /-- Private state after the completed phase. -/
  state : Γ.State
  /-- Ordered queries to `E` and answers, accumulated across resumed phases. -/
  trace : OracleSpec.QueryLog E

/-- Run results agree when all three paired observations agree. -/
@[ext] theorem RunResult.ext {ι κ : Type} {I : OracleSpec ι}
    {E : OracleSpec κ} {Γ : StatefulOracle I E} {α : Type}
    {a b : RunResult Γ α} (output : a.output = b.output)
    (state : a.state = b.state) (trace : a.trace = b.trace) : a = b := by
  cases a
  cases b
  simp_all

variable {ι κ : Type} {I : OracleSpec ι} {E : OracleSpec κ}
    (Γ : StatefulOracle I E) {α β : Type}

/-- Run from a supplied state, recording only queries to `E` and their answers. -/
def runFrom (s : Γ.State) (program : OracleComp E α) :
    OracleComp I (RunResult Γ α) :=
  (fun p => RunResult.mk p.1.1 p.2 p.1.2) <$>
    Γ.impl.runState s program.withQueryLog

/-- Initialize once and retain the paired output, final state, and query log. -/
def run (program : OracleComp E α) :
    OracleComp I (RunResult Γ α) :=
  Γ.init >>= fun s => Γ.runFrom s program

/-- Continue a completed phase from its final state, retaining the ordered accumulated log. -/
def resume (previous : RunResult Γ α) (next : α → OracleComp E β) :
    OracleComp I (RunResult Γ β) :=
  (fun result => RunResult.mk result.output result.state
    (previous.trace ++ result.trace)) <$> Γ.runFrom previous.state (next previous.output)

/-- Membership in structural runner support, not positive probability for arbitrary specs. -/
def GeneratedBy (program : OracleComp E α) (result : RunResult Γ α) : Prop :=
  result ∈ support (Γ.run program)

/-- Public introduction and elimination rule for the otherwise opaque provenance predicate. -/
theorem generatedBy_iff_mem_support (program : OracleComp E α)
    (result : RunResult Γ α) :
    Γ.GeneratedBy program result ↔ result ∈ support (Γ.run program) :=
  Iff.rfl

/-- Initialization is performed before the first phase. -/
theorem run_eq (program : OracleComp E α) :
    Γ.run program = Γ.init >>= fun s => Γ.runFrom s program := by
  simp [run]

/-- All observations are extracted together from one logged stateful execution. -/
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

/-- Erasing the query log retains the ordinary stateful execution. -/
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

/-- The program with query logging can return the output and log of every generated result. -/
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

section successBounds

open MeasureTheory
open scoped ENNReal

variable {X : Type} [EvalDistSemantics (OracleComp I)]
  [LawfulEvalDistSemantics (OracleComp I)]

/-- Average actual resumed success over the joint prefix result. The fixed continuation
receives the returned value. The oracle retains state and history. Analytic
exceptional and error predicates may inspect the full joint result. No independence or
normalization is assumed. -/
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

/-- A stronger pointwise almost-everywhere premise implies the joint average bound. -/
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

/-- A uniform actual-resume bound yields a uniform error term, even with missing mass. -/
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

variable {δ : Type} {spec : OracleSpec δ}

/-- Bundle a stateful handler with a fixed starting state. -/
@[expose] def ofHandler {σ : Type} (h : QueryImpl.Stateful I spec σ) (s₀ : σ) :
    StatefulOracle I spec := ⟨σ, pure s₀, h⟩

/-- Lift a stateless query handler to an oracle with unit state. -/
@[expose] def ofStateless (impl : QueryImpl spec (OracleComp I)) : StatefulOracle I spec where
  State := PUnit
  init := pure ⟨⟩
  impl := impl.liftTarget _

/-- The empty interface admits no queries. -/
@[expose] def empty : StatefulOracle I []ₒ := ofStateless ⟨fun q => nomatch q⟩

/-- Sample an independent uniform answer to each query. -/
@[expose] def fresh (spec : OracleSpec ι) [∀ i, SampleableType (spec.Range i)] :
    StatefulOracle unifSpec spec :=
  ofStateless uniformSampleImpl

/-- Sample a uniform answer on the first query to each key and cache it for later queries. -/
@[expose] def cached (spec : OracleSpec ι) [DecidableEq ι] [∀ i, SampleableType (spec.Range i)] :
    StatefulOracle unifSpec spec where
  State := spec.QueryCache
  init := pure ∅
  impl := spec.randomOracle

/-- Route each query to its summand. The factors keep separate private states and share imports. -/
@[expose] def prod {other : OracleSpec κ} (a : StatefulOracle I spec) (b : StatefulOracle I other) :
    StatefulOracle I (spec + other) where
  State := a.State × b.State
  init := do return (← a.init, ← b.init)
  impl := a.impl.parallelStateT b.impl

/-- Forward import queries and handle queries to the exposed interface in private state. -/
@[expose, reducible] def withImports (oracle : StatefulOracle I spec) :
    StatefulOracle I (I + spec) where
  State := oracle.State
  init := oracle.init
  impl := (QueryImpl.id' I).liftTarget (StateT oracle.State (OracleComp I)) + oracle.impl

/-- Interpret one stage while retaining the private state for the next stage. -/
@[expose] def runStage (oracle : StatefulOracle I spec) (program : OracleComp (I + spec) α) :
    StateT oracle.State (OracleComp I) α :=
  simulateQ oracle.withImports.impl program

/-- Running two programs in sequence carries the oracle state from the first to the second. -/
theorem runStage_bind (oracle : StatefulOracle I spec) (first : OracleComp (I + spec) α)
    (next : α → OracleComp (I + spec) β) :
    oracle.runStage (first >>= next) =
      (oracle.runStage first >>= fun x => oracle.runStage (next x)) :=
  simulateQ_bind _ _ _

/-- Sequential stages pass the first stage's result and oracle state to the second stage. -/
theorem runStage_bind_run {β : Type} (oracle : StatefulOracle I spec)
    (program : OracleComp (I + spec) α) (k : α → OracleComp (I + spec) β)
    (state : oracle.State) :
    (oracle.runStage (program >>= k)).run state =
      (oracle.runStage program).run state >>= fun result =>
        (oracle.runStage (k result.1)).run result.2 := by
  rw [runStage_bind, StateT.run_bind]

/-- A program in the right summand runs against the exposed handler. -/
@[simp] theorem runStage_liftComp (oracle : StatefulOracle I spec) (program : OracleComp spec α) :
    oracle.runStage (program.liftRight I) = simulateQ oracle.impl program := by
  exact QueryImpl.simulateQ_add_liftComp_right _ _ _

/-- A stage using only the import interface returns the imported result and preserves state. -/
theorem runStage_liftComp_import (oracle : StatefulOracle I spec) (program : OracleComp I α)
    (state : oracle.State) :
    (oracle.runStage (program.liftLeft spec)).run state =
      (fun x => (x, state)) <$> program := by
  unfold runStage withImports liftLeft
  rw [QueryImpl.simulateQ_add_liftComp_left, simulateQ_liftTarget, simulateQ_id']
  simp [map_eq_bind_pure_comp]

/-- Draw the initial state once and return the result of the game. -/
@[expose] def runGame (oracle : StatefulOracle I spec)
    (game : StateT oracle.State (OracleComp I) α) :
    OracleComp I α :=
  do game.run' (← oracle.init)

/-- Interpret a stage's queries in another interface and retain that oracle's state. -/
@[expose] def route {other : OracleSpec κ} (oracle : StatefulOracle I spec)
    (routing : QueryImpl other (OracleComp spec)) :
    StatefulOracle I other where
  State := oracle.State
  init := oracle.init
  impl := ⟨fun q => simulateQ oracle.impl (routing q)⟩

/-- Projecting the logged result gives the output of the staged game. -/
theorem map_output_run_withImports (oracle : StatefulOracle I spec)
    (program : OracleComp (I + spec) α) :
    RunResult.output <$> oracle.withImports.run program =
      oracle.runGame (oracle.runStage program) := by
  rw [run_eq, _root_.map_bind]
  unfold runGame
  apply bind_congr
  intro s
  have h := congrArg (Prod.fst <$> ·) (oracle.withImports.runFrom_eraseTrace s program)
  simpa only [Functor.map_map, Function.comp_def, StateT.run'_eq, QueryImpl.Stateful.runState,
    runStage, withImports] using h

end constructors

end StatefulOracle
