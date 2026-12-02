/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.OracleComp.SimSemantics.StateT.StateSeparating
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.EvalDist.Monad.Disagreement.Measure

/-! # Persistent Oracle Runtimes

An `OracleRuntime Import Surface` implements the oracles of `Surface` using the oracles of
`Import`, with a private state that persists across the phases of a run. `OracleRuntime.run`
initializes the state once with `setup`, then answers the queries of a program with a stateful
handler. `OracleRuntime.resume` runs a later phase from the state that the previous phase left.
Each run returns a `RunResult`: the output, the final state, and the ordered log of the program's
`Surface` queries and their answers. Queries that `setup` or the handler make to `Import` are not
`Surface` queries and are not logged.

The type `RunResult` does not record that a value came from a run of a given program.
`OracleRuntime.GeneratedBy program result` is that statement: `result` is a possible result of
`run program`.

## Main definitions

* `OracleRuntime Import Surface`: a state type, a computation `setup` in `OracleComp Import` that
  produces the initial state, and a stateful handler for the queries of `Surface`.
* `RunResult Γ α`: the output, final state and `Surface` query log of a run of `Γ`.
* `OracleRuntime.runFrom`: run a program from a given state, without `setup`.
* `OracleRuntime.run`: run `setup`, then the program.
* `OracleRuntime.resume`: run the next phase from the final state of a previous result, appending
  to its log.
* `OracleRuntime.GeneratedBy program result`: `result` lies in the support of `run program`.

## Main statements

* `OracleRuntime.run_bind`: running `program >>= next` is running `program` and then resuming
  with `next`. Setup runs once.
* `OracleRuntime.mem_support_logged_of_generatedBy`: the output and log of a generated result are
  a possible output of `program.withQueryLog`. The handler cannot produce a `Surface` execution
  that the program alone could not.
* `OracleRuntime.run_bind_success_le`: the success probability of a two-phase run is at most the
  probability of an exceptional result of the first phase plus the integral of an error bound for
  the second phase over the other results.

## Implementation notes

The definition of `OracleRuntime.GeneratedBy` is not exposed to other modules;
`OracleRuntime.generatedBy_iff_mem_support` unfolds it. The structure and its lemmas use types in
`Type`, as does `OracleComp.withQueryLog_bind`, the logging law for a sequential computation.
-/

public section

/-- A runtime that implements the oracles of `Surface` using the oracles of `Import`. It has a
private state type `State`, a computation `setup` that produces the initial state, and a handler
that answers each `Surface` query and updates the state. Run a program with `OracleRuntime.run`,
and continue it in a later phase with `OracleRuntime.resume`. -/
structure OracleRuntime {ι κ : Type} (Import : OracleSpec ι) (Surface : OracleSpec κ) where
  /-- The private state, kept between the phases of a run. -/
  State : Type
  /-- The computation that produces the initial state. `run` performs it once, before the
  program. -/
  setup : OracleComp Import State
  /-- The handler: it answers each `Surface` query with a computation in
  `StateT State (OracleComp Import)`. -/
  handler : QueryImpl.Stateful Import Surface State

/-- The result of a run of `Γ`: the output, the final state, and the log of `Surface` queries.
Its constructor is private: only the functions in this file build values. That a value is a
possible result of a run is the separate statement `OracleRuntime.GeneratedBy`. -/
structure RunResult {ι κ : Type} {Import : OracleSpec ι} {Surface : OracleSpec κ}
    (Γ : OracleRuntime Import Surface) (α : Type) where
  private mk ::
  /-- Returned value of the completed phase. -/
  output : α
  /-- World state after the completed phase. -/
  state : Γ.State
  /-- Ordered surface queries and answers, accumulated across resumed phases. -/
  trace : OracleSpec.QueryLog Surface

/-- Two run results are equal when their outputs, states and logs are equal. -/
@[ext] theorem RunResult.ext {ι κ : Type} {Import : OracleSpec ι}
    {Surface : OracleSpec κ} {Γ : OracleRuntime Import Surface} {α : Type}
    {a b : RunResult Γ α} (output : a.output = b.output)
    (state : a.state = b.state) (trace : a.trace = b.trace) : a = b := by
  cases a
  cases b
  simp_all

namespace OracleRuntime

variable {ι κ : Type} {Import : OracleSpec ι} {Surface : OracleSpec κ}
    (Γ : OracleRuntime Import Surface) {α β : Type}

/-- Run `program` from the state `s`, without `setup`, logging its `Surface` queries and their
answers. Queries that the handler makes to `Import` are not logged. -/
def runFrom (s : Γ.State) (program : OracleComp Surface α) :
    OracleComp Import (RunResult Γ α) :=
  (fun p => RunResult.mk p.1.1 p.2 p.1.2) <$>
    Γ.handler.runState s program.withQueryLog

/-- Run `setup` once, then run `program` from the resulting state. The result keeps the output,
the final state and the log of `Surface` queries. -/
def run (program : OracleComp Surface α) :
    OracleComp Import (RunResult Γ α) :=
  Γ.setup >>= fun s => Γ.runFrom s program

/-- Run the next phase `next previous.output` from the final state of `previous`, without `setup`.
The log of the result is the log of `previous` followed by the queries of the new phase. -/
def resume (previous : RunResult Γ α) (next : α → OracleComp Surface β) :
    OracleComp Import (RunResult Γ β) :=
  (fun result => RunResult.mk result.output result.state
    (previous.trace ++ result.trace)) <$> Γ.runFrom previous.state (next previous.output)

/-- `result` is a possible result of `Γ.run program`: it lies in the support of the run, in which
every answer of an `Import` oracle counts as possible. If the answer distribution of `Import` gives
some answers probability zero, a generated result need not have positive probability. -/
def GeneratedBy (program : OracleComp Surface α) (result : RunResult Γ α) : Prop :=
  result ∈ support (Γ.run program)

/-- A result is generated by `program` exactly when it lies in the support of `Γ.run program`.
Other modules use this lemma to unfold `OracleRuntime.GeneratedBy`, whose definition is not
exposed to them. -/
theorem generatedBy_iff_mem_support (program : OracleComp Surface α)
    (result : RunResult Γ α) :
    Γ.GeneratedBy program result ↔ result ∈ support (Γ.run program) :=
  Iff.rfl

/-- Initialization is performed before the first phase. -/
theorem run_eq (program : OracleComp Surface α) :
    Γ.run program = Γ.setup >>= fun s => Γ.runFrom s program := by
  simp [run]

/-- The output, state and log of `runFrom` all come from one run of the handler on the logged
program `program.withQueryLog`. -/
theorem runFrom_observe (s : Γ.State) (program : OracleComp Surface α) :
    (fun a => (a.output, a.state, a.trace)) <$> Γ.runFrom s program =
      (fun p => (p.1.1, p.2, p.1.2)) <$>
        Γ.handler.runState s program.withQueryLog := by
  simp [runFrom, Functor.map_map]

/-- A pure phase returns its input without changing state or adding queries. -/
@[simp] theorem runFrom_pure (s : Γ.State) (x : α) :
    (fun a => (a.output, a.state, a.trace)) <$> Γ.runFrom s (pure x) =
      pure (x, s, []) := by
  simp [runFrom]

/-- Dropping the log from `runFrom` gives the plain stateful run of the handler. -/
theorem runFrom_eraseTrace (s : Γ.State) (program : OracleComp Surface α) :
    (fun a => (a.output, a.state)) <$> Γ.runFrom s program =
      Γ.handler.runState s program := by
  have erase : Prod.fst <$> program.withQueryLog = program := by
    exact loggingOracle.fst_map_run_simulateQ program
  have h := congrArg (Γ.handler.runState s) erase
  simpa [runFrom, QueryImpl.Stateful.runState, monad_norm] using h

/-- Sequential phases share state and concatenate their logs in execution order. -/
theorem runFrom_bind (s : Γ.State) (program : OracleComp Surface α)
    (next : α → OracleComp Surface β) :
    Γ.runFrom s (program >>= next) = Γ.runFrom s program >>= fun a => Γ.resume a next := by
  simp [runFrom, resume, OracleComp.withQueryLog_bind, QueryImpl.Stateful.runState,
    monad_norm]

/-- Resumption does not repeat setup. -/
theorem run_bind (program : OracleComp Surface α)
    (next : α → OracleComp Surface β) :
    Γ.run (program >>= next) =
      Γ.run program >>= fun a => Γ.resume a next := by
  simp only [run, runFrom_bind, bind_assoc]

/-- The output and `Surface` log of a generated result are a possible output of
`program.withQueryLog`. The stateful handler may restrict the possible answers, but it cannot
produce a `Surface` execution that the program alone could not. The statement assumes no answer
distribution. -/
theorem mem_support_logged_of_generatedBy (program : OracleComp Surface α)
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
    apply OracleComp.support_simulateQ_run'_subset Γ.handler program.withQueryLog s
    rw [StateT.run'_eq, support_map]
    exact Set.mem_image_of_mem Prod.fst hrun
  have same : (out, trace) = (result.output, result.trace) := by
    simpa only [Prod.mk.injEq] using congrArg (fun p => (p.1, p.2.2)) heq
  exact same ▸ hlogged

section successBounds

open MeasureTheory
open scoped ENNReal

variable {X : Type} [EvalDistSemantics (OracleComp Import)]
  [LawfulEvalDistSemantics (OracleComp Import)]

/-- **Success bound for a two-phase run.** Run `first`, then resume with `next`; the continuation
receives only the output of `first`, and the runtime keeps the state and log. Suppose that,
integrated over the results `b` of `first` outside the event `Exceptional`, the success
probability of the resumed phase is at most the integral of `error b`. Then the success
probability of `Γ.run (first >>= next)` is at most the probability of `Exceptional` plus that
integral. `Exceptional` and `error` may inspect the full result of `first`, including its state
and log. The bound assumes no independence and does not normalize by the mass of `first`. -/
theorem run_bind_success_le (first : OracleComp Surface α) (next : α → OracleComp Surface X)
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

/-- The bound of `OracleRuntime.run_bind_success_le`, from the stronger hypothesis that almost
every result `b` of `first` outside `Exceptional` resumes to success with probability at most
`error b`. -/
theorem run_bind_success_le_ae (first : OracleComp Surface α) (next : α → OracleComp Surface X)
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

/-- The bound of `OracleRuntime.run_bind_success_le_ae` with a constant error: if almost every
result of `first` outside `Exceptional` resumes to success with probability at most `error`, the
success probability is at most the probability of `Exceptional` plus `error`. It holds even when
`first` can fail. -/
theorem run_bind_success_le_uniform (first : OracleComp Surface α)
    (next : α → OracleComp Surface X)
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

end OracleRuntime
