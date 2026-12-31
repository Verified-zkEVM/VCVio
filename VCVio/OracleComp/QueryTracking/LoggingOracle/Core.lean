/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao, Alexander Hicks
-/

module
public import VCVio.OracleComp.QueryTracking.QueryBound
public import VCVio.OracleComp.QueryTracking.Tracing.Core
public import VCVio.OracleComp.SimSemantics.Append.Core
public import PolyFun.PFunctor.Free.Path.Execution
public import ToMathlib.Control.WriterT
public import VCVio.OracleComp.SimSemantics.Subst

/-!
# Logging oracle queries

This file defines handlers that record each query and its answer in a `QueryLog spec`, the list of
query-answer pairs in execution order. Logging does not change the computation: discarding the log
of a logged run gives back the unlogged run.

The handler transformer `QueryImpl.withLogging so` answers each query like
`so : QueryImpl spec m` and appends the query and its answer to a log in
`WriterT (QueryLog spec) m`. The logging oracle `OracleSpec.loggingOracle` is `withLogging` applied
to `QueryImpl.id' spec`, which answers each query by making it: it runs a computation against its
own oracles and logs every query. `OracleComp.withQueryLog` is this logged run of a computation.
`OracleComp.runWithLoggedOracle` answers the queries to an added interface with a given handler
and logs only those queries; chosen-message games use it for their signing and tagging oracles.

The rest of the file proves that a logged run keeps the output and the query bounds of the
computation, and that the computation's query bounds limit the length and the entries of the log.
It also compares the log with the input-only state handler `QueryImpl.appendInputLog`, proves
invariants of a logged handler that runs inside an outer stateful simulation, and describes logs
under substitution with `simulateQ` and along the execution paths of `PFunctor.FreeM`.

## Main definitions

* `QueryImpl.withLogging`: answers each query like the given handler and appends the query and its
  answer to a `QueryLog` writer.
* `OracleSpec.loggingOracle`: `(QueryImpl.id' spec).withLogging`, which makes each query to `spec`
  and logs it.
* `OracleComp.withQueryLog`: runs a computation and returns its output with the log of its queries.
* `OracleComp.runWithLoggedOracle`: runs a computation over `spec + spec'`, passing `spec` queries
  through and answering `spec'` queries with a handler, and returns the log of the `spec'` queries.
* `QueryImpl.appendInputLog`: answers each query like the given handler and appends only the query
  input to a `List` state.
* `OracleComp.pathLogResult`: the output and query log of an execution path of a computation.

## Main statements

* `QueryImpl.fst_map_run_withLogging`: mapping `Prod.fst` over `(simulateQ so.withLogging mx).run`
  gives `simulateQ so mx`.
* `OracleComp.fst_map_runWithLoggedOracle`: dropping the log of `runWithLoggedOracle impl oa` gives
  `simulateQ (spec.passthrough + impl) oa`.
* `loggingOracle.fst_map_run_simulateQ`: `Prod.fst <$> (simulateQ spec.loggingOracle oa).run = oa`.
* `OracleComp.isTotalQueryBound_run_simulateQ_loggingOracle_iff`: a logged run satisfies exactly
  the total query bounds of the computation. Nearby lemmas give the `IsQueryBoundP` and
  `IsPerIndexQueryBound` forms and the forms for `withLogging` and `withQueryLog`.
* `OracleComp.log_length_le_of_mem_support_run_simulateQ`: if `oa` makes at most `n` queries, every
  log of `(simulateQ loggingOracle oa).run` has length at most `n`.
* `OracleComp.holds_of_mem_log_of_mem_support_run_simulateQ`: if every query of `oa` satisfies `P`,
  every entry of every log of the logged run records an input satisfying `P`.
* `QueryImpl.map_run_withLogging_inputs_eq_run_appendInputLog`: the inputs of the `withLogging` log
  are the list that `appendInputLog` builds.
* `QueryImpl.holds_of_mem_support_run_add_withLogging`: for a logged handler running inside an
  outer simulation, a predicate on the log and the outer state that the outer steps at the
  program's own queries preserve, and that every outer run of the logged handler preserves once
  its entry is appended, holds at the end of the run.
* `QueryImpl.exists_le_mem_support_run_of_mem_log_add_withLogging`: when the outer simulation is
  state-monotone, each log entry comes from an outer run of the logged handler between two
  intermediate outer states.
* `QueryImpl.length_log_le_cnt_of_mem_support_run_add_withLogging`: an outer counter charged at
  least one per run of the logged handler bounds the length of the log. The proof applies the
  invariant above to the counter's growth.
* `OracleComp.withQueryLog_simulateQ`: logging `simulateQ route program` is running `program` with
  each query answered by the logged run of `route`.
* `OracleComp.map_pathLogResult_withPath`: erasing each execution path of `mx` to its output and
  log gives `mx.withQueryLog`.

## Implementation notes

`withLogging` is `QueryImpl.withTraceAppend` with the trace `fun t u => [⟨t, u⟩]`. The handler
writes the entry after `so` returns its answer, and the writer joins logs by list append: the log of
`mx >>= f` is the log of `mx` followed by the log of `f` (`OracleComp.withQueryLog_bind`).

`OracleSpec.loggingOracle` and the added interface of `OracleComp.runWithLoggedOracle` need query
inputs and answers in one universe, since the log is returned as a value of the run.

`QueryImpl.writerTMapBase` moves an outer handler through the base monad of a writer handler; the
invariant results use it to run the outer simulation inside the logged handler.
-/

public section

universe u v w u' v'

open OracleSpec OracleComp

open scoped OracleSpec.PrimitiveQuery

variable {ι} {spec : OracleSpec ι} {α β γ : Type u}

namespace QueryImpl

variable {m : Type u → Type v} [Monad m]

section writerTMapBase

variable {ι₀ : Type*} {ι₁ : Type*} {spec₀ : OracleSpec ι₀} {spec₁ : OracleSpec ι₁}
variable {m₁ : Type u → Type v} [Monad m₁]
variable {ω : Type u}

/-- Push an outer oracle interpretation through the base monad of a
`WriterT`-valued query implementation. -/
@[expose] def writerTMapBase
    (outer : QueryImpl spec₁ m₁)
    (inner : QueryImpl spec₀ (WriterT ω (OracleComp spec₁))) :
    QueryImpl spec₀ (WriterT ω m₁) where
  toFun t :=
    WriterT.mk (simulateQ outer ((inner t).run))

@[simp]
theorem writerTMapBase_apply
    (outer : QueryImpl spec₁ m₁)
    (inner : QueryImpl spec₀ (WriterT ω (OracleComp spec₁)))
    (t : spec₀.Domain) :
    (outer.writerTMapBase inner t).run = simulateQ outer ((inner t).run) := rfl

variable [EmptyCollection ω] [Append ω]

/-- Running a `WriterT` handler and then interpreting its base oracle
computations is the same as first mapping the handler's base through the
outer interpreter. -/
theorem simulateQ_writerTMapBase_run [LawfulMonad m₁]
    (outer : QueryImpl spec₁ m₁)
    (inner : QueryImpl spec₀ (WriterT ω (OracleComp spec₁)))
    {α : Type u} (oa : OracleComp spec₀ α) :
    simulateQ outer ((simulateQ inner oa).run) =
      (simulateQ (outer.writerTMapBase inner) oa).run := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t k ih =>
      change simulateQ outer ((inner t >>= fun u => simulateQ inner (k u)).run) =
        (outer.writerTMapBase inner t >>= fun u =>
          simulateQ (outer.writerTMapBase inner) (k u)).run
      simp only [WriterT.run_bind, simulateQ_bind, simulateQ_map,
        writerTMapBase_apply, ih]

end writerTMapBase

/-- `so.withLogging` answers each query like `so` and records it in a log of type
`QueryLog spec`, the list of query-answer pairs in execution order, kept in the writer monad
`WriterT (QueryLog spec) m`. On a query `t`, it runs `so t` to get an answer `u`, appends the entry
`⟨t, u⟩` to the log and returns `u`. Run it with `(simulateQ so.withLogging mx).run`, which returns
the output and the log in `m`; mapping `Prod.fst` over it gives `simulateQ so mx`
(`fst_map_run_withLogging`). Proofs use it to record which queries an adversary made to an oracle,
for example to a signing oracle.

It is `QueryImpl.withTraceAppend` with the trace `fun t u => [⟨t, u⟩]`. -/
@[expose] def withLogging (so : QueryImpl spec m) : QueryImpl spec (WriterT (QueryLog spec) m) :=
  so.withTraceAppend (fun t u => [⟨t, u⟩])

lemma withLogging_eq_withTraceAppend (so : QueryImpl spec m) :
    so.withLogging = so.withTraceAppend (fun t u => [⟨t, u⟩]) := rfl

@[simp, grind =]
lemma withLogging_apply (so : QueryImpl spec m) (t : spec.Domain) :
    so.withLogging t = do let u ← so t; tell [⟨t, u⟩]; return u := by
  rw [withLogging_eq_withTraceAppend]
  exact withTraceAppend_apply so
    (fun (t : spec.Domain) u => ([⟨t, u⟩] : QueryLog spec)) t

/-- Logging does not change the run: discarding the log of `simulateQ so.withLogging mx` gives
`simulateQ so mx`. -/
lemma fst_map_run_withLogging [LawfulMonad m] (so : QueryImpl spec m) (mx : OracleComp spec α) :
    Prod.fst <$> (simulateQ (so.withLogging) mx).run =
    simulateQ so mx :=
  so.fst_map_run_withTraceAppend (fun (t : spec.Domain) u => ([⟨t, u⟩] : QueryLog spec)) mx

/-- Logging one side of a sum and passing the other side through does not change the run. -/
lemma fst_map_run_passthrough_add_withLogging {κ : Type w} {I : OracleSpec.{w, u} κ}
    [LawfulMonad m] [MonadLiftT (OracleComp I) m] (so : QueryImpl spec m)
    (mx : OracleComp (I + spec) α) :
    Prod.fst <$> (simulateQ (I.passthrough + so.withLogging) mx).run =
      simulateQ (I.passthrough + so) mx := by
  induction mx using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [simulateQ_bind, WriterT.run_bind', simulateQ_bind, simulateQ_spec_query,
      simulateQ_spec_query, map_bind]
    simp only [Functor.map_map, Prod.map_fst, id_eq, ih]
    cases t with
    | inl i => exact bind_map_left ..
    | inr i => simp [passthrough_add]

variable {κ : Type} {loggedSpec : OracleSpec κ}

section inputLog

variable {ι₀ : Type} {spec₀ : OracleSpec.{0, 0} ι₀}
variable {κ : Type} {loggedSpec : OracleSpec.{0, 0} κ}
variable {m₀ : Type → Type v} [Monad m₀]

/-- `appendInputLog so` answers each query like `so` and records only the query input, in a state
of type `List loggedSpec.Domain`. On a query `t`, it appends `t` to the state and then returns the
answer of `so t`. Use it instead of `withLogging` when a proof needs the sequence of inputs but not
the answers; `map_run_withLogging_inputs_eq_run_appendInputLog` shows that the two record the same
inputs.

It is `so.preInsert (fun t => modify (· ++ [t]))`. -/
@[expose] def appendInputLog (so : QueryImpl loggedSpec m₀) :
    QueryImpl loggedSpec (StateT (List loggedSpec.Domain) m₀) :=
  so.preInsert (fun t => modify (· ++ [t]))

lemma appendInputLog_eq_preInsert (so : QueryImpl loggedSpec m₀) :
    appendInputLog so = so.preInsert (fun t => modify (· ++ [t])) := rfl

@[simp, grind =]
lemma appendInputLog_apply [LawfulMonad m₀] (so : QueryImpl loggedSpec m₀)
    (t : loggedSpec.Domain) :
    appendInputLog so t = (do modify (· ++ [t]); liftM (so t)) := by
  exact preInsert_apply so (fun t => modify (· ++ [t])) t

lemma run_withLogging_apply [LawfulMonad m₀] (so : QueryImpl loggedSpec m₀)
    (t : loggedSpec.Domain) :
    (so.withLogging t).run =
      (so t >>= fun u =>
        (pure (u, [⟨t, u⟩]) : m₀ (loggedSpec.Range t × QueryLog loggedSpec))) := by
  simp

/-- Every entry emitted while simulating one primitive query records that query's input.
This response-independent provenance fact is stable even when the query was transported from
a component of a dependent sum specification. -/
lemma fst_eq_input_of_mem_support_run_simulateQ_withLogging_liftM
    [LawfulMonad m₀] [MonadAttach m₀] [ExactMonadAttach m₀]
    {α' : Type} (so : QueryImpl loggedSpec m₀) (q : OracleQuery loggedSpec α')
    {z : α' × QueryLog loggedSpec}
    (hz : z ∈ support ((simulateQ so.withLogging
      (liftM q : OracleComp loggedSpec α')).run))
    {e : (t : loggedSpec.Domain) × loggedSpec.Range t} (he : e ∈ z.2) :
    e.1 = q.input := by
  rw [simulateQ_query, WriterT.run_map', support_map] at hz
  obtain ⟨y, hy, hz⟩ := hz
  subst z
  rw [run_withLogging_apply, mem_support_bind_iff] at hy
  obtain ⟨u, _, hy⟩ := hy
  simp only [support_pure, Set.mem_singleton_iff] at hy
  subst hy
  simp only [Prod.map_apply, id_eq, List.mem_singleton] at he
  exact congrArg Sigma.fst he

/-- State-transformer form of
`fst_eq_input_of_mem_support_run_simulateQ_withLogging_liftM`. -/
lemma fst_eq_input_of_mem_support_run_simulateQ_withLogging_liftM_stateT
    {σ : Type} [LawfulMonad m₀] [MonadAttach m₀] [ExactMonadAttach m₀]
    {α' : Type} (so : QueryImpl loggedSpec (StateT σ m₀))
    (q : OracleQuery loggedSpec α') (s : σ)
    {z : (α' × QueryLog loggedSpec) × σ}
    (hz : z ∈ support (((simulateQ so.withLogging
      (liftM q : OracleComp loggedSpec α')).run).run s))
    {e : (t : loggedSpec.Domain) × loggedSpec.Range t} (he : e ∈ z.1.2) :
    e.1 = q.input := by
  rw [simulateQ_query, WriterT.run_map', StateT.run_map, support_map] at hz
  obtain ⟨y, hy, hz⟩ := hz
  subst z
  rw [run_withLogging_apply, StateT.run_bind, mem_support_bind_iff] at hy
  obtain ⟨us, _, hy⟩ := hy
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
  subst hy
  simp only [Prod.map_apply, id_eq, List.mem_singleton] at he
  exact congrArg Sigma.fst he

/-- A logged state-transformer run of one primitive query records exactly that query and its
answer, and the answer and final state come from one step of the underlying handler. -/
lemma mem_support_run_simulateQ_withLogging_query_stateT
    {σ : Type} [LawfulMonad m₀] [MonadAttach m₀] [ExactMonadAttach m₀]
    (so : QueryImpl loggedSpec (StateT σ m₀)) (t : loggedSpec.Domain) (s : σ)
    {z : (loggedSpec.Range t × QueryLog loggedSpec) × σ}
    (hz : z ∈ support (((simulateQ so.withLogging
      (liftM (loggedSpec.query t) : OracleComp loggedSpec (loggedSpec.Range t))).run).run s)) :
    z.1.2 = [⟨t, z.1.1⟩] ∧ (z.1.1, z.2) ∈ support ((so t).run s) := by
  rw [simulateQ_query, WriterT.run_map', StateT.run_map, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  rw [run_withLogging_apply, StateT.run_bind, mem_support_bind_iff] at hy
  obtain ⟨us, hus, hy⟩ := hy
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
  subst hy
  exact ⟨rfl, hus⟩

/-- Splitting a logged state-transformer run at a bind: the state and the transcript thread
forward, and the two transcripts concatenate. -/
lemma run_run_simulateQ_withLogging_bind {σ α β : Type} [LawfulMonad m₀]
    (so : QueryImpl loggedSpec (StateT σ m₀)) (mx : OracleComp loggedSpec α)
    (k : α → OracleComp loggedSpec β) (s : σ) :
    ((simulateQ so.withLogging (mx >>= k)).run).run s =
      ((simulateQ so.withLogging mx).run).run s >>= fun p =>
        ((simulateQ so.withLogging (k p.1.1)).run).run p.2 >>= fun q =>
          pure ((q.1.1, p.1.2 ++ q.1.2), q.2) := by
  rw [simulateQ_bind]
  simp only [WriterT.run_bind', StateT.run_bind, StateT.run_map, bind_pure_comp, Prod.map, id_eq]

/-- A logged state-transformer run whose transcript is discarded is the plain run. -/
lemma bind_run_run_simulateQ_withLogging {σ α β : Type} [LawfulMonad m₀]
    (so : QueryImpl loggedSpec (StateT σ m₀)) (mx : OracleComp loggedSpec α) (s : σ)
    (f : α → σ → m₀ β) :
    (((simulateQ so.withLogging mx).run).run s >>= fun x => f x.1.1 x.2) =
      (simulateQ so mx).run s >>= fun x => f x.1 x.2 := by
  have h := congrArg (fun g : StateT σ m₀ α => g.run s) (fst_map_run_withLogging so mx)
  simp only [StateT.run_map] at h
  rw [← h, bind_map_left]

/-- A logged state-transformer run of a computation lifted into the left summand of an oracle
sum records only left-summand queries. -/
lemma exists_inl_of_mem_support_run_simulateQ_withLogging_liftComp_stateT
    {ι₁ ι₂ : Type} {spec₁ : OracleSpec.{0, 0} ι₁} {spec₂ : OracleSpec.{0, 0} ι₂}
    {σ α : Type} [LawfulMonad m₀] [MonadAttach m₀] [ExactMonadAttach m₀]
    (so : QueryImpl (spec₁ + spec₂) (StateT σ m₀)) (oa : OracleComp spec₁ α) :
    ∀ s : σ, ∀ z ∈ support (((simulateQ so.withLogging
        (OracleComp.liftComp oa (spec₁ + spec₂))).run).run s),
      ∀ e ∈ z.1.2, ∃ t, e.1 = Sum.inl t := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro s z hz e he
    simp only [OracleComp.liftComp_pure, simulateQ_pure, WriterT.run_pure', StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact absurd he (by simp)
  | query_bind t k ih =>
    intro s z hz e he
    rw [OracleComp.liftComp_bind, run_run_simulateQ_withLogging_bind, mem_support_bind_iff] at hz
    obtain ⟨p, hp, hz⟩ := hz
    rw [mem_support_bind_iff] at hz
    obtain ⟨q, hq, hz⟩ := hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    rcases List.mem_append.1 he with he | he
    · rw [OracleComp.liftComp_query] at hp
      simp only [OracleQuery.input_query, OracleQuery.cont_query, Functor.map_id, id_eq] at hp
      exact ⟨t, fst_eq_input_of_mem_support_run_simulateQ_withLogging_liftM_stateT so _ s hp he⟩
    · exact ih p.1.1 p.2 q hq e he

lemma run_appendInputLog_apply [LawfulMonad m₀] (so : QueryImpl loggedSpec m₀)
    (t : loggedSpec.Domain) (inputs : List loggedSpec.Domain) :
    (appendInputLog so t).run inputs =
      (so t >>= fun u => pure (u, inputs ++ [t])) := by
  simp

/-- A `WriterT` query log can be replayed as a `StateT` input log.

For computations over a sum `spec + loggedSpec`, this theorem compares two
implementations:

* left queries in `spec` are forwarded unchanged;
* right queries in `loggedSpec` are either handled with `withLogging`, producing
  a `QueryLog loggedSpec`, or with `appendInputLog`, appending just the queried
  inputs to a state list.

Mapping the WriterT result to `(output, initialInputs ++ loggedInputs)` yields
exactly the same base-monad computation as running the StateT
implementation from `initialInputs`. -/
theorem map_run_withLogging_inputs_eq_run_appendInputLog
    [LawfulMonad m₀] [HasQuery spec₀ m₀]
    {α' : Type}
    (so : QueryImpl loggedSpec m₀)
    (oa : OracleComp (spec₀ + loggedSpec) α')
    (initialInputs : List loggedSpec.Domain) :
    let baseW : QueryImpl spec₀ (WriterT (QueryLog loggedSpec) m₀) :=
      (HasQuery.toQueryImpl (spec := spec₀) (m := m₀)).liftTarget _
    let implW : QueryImpl (spec₀ + loggedSpec)
        (WriterT (QueryLog loggedSpec) m₀) :=
      baseW + QueryImpl.withLogging so
    let baseS : QueryImpl spec₀ (StateT (List loggedSpec.Domain) m₀) :=
      (HasQuery.toQueryImpl (spec := spec₀) (m := m₀)).liftTarget _
    let implAppend : QueryImpl (spec₀ + loggedSpec)
        (StateT (List loggedSpec.Domain) m₀) :=
      baseS + appendInputLog so
    ((fun z : α' × QueryLog loggedSpec =>
        (z.1, initialInputs ++ z.2.map (fun e => e.1))) <$>
          ((simulateQ implW oa).run : m₀ (α' × QueryLog loggedSpec))) =
      ((simulateQ implAppend oa).run initialInputs : m₀ (α' × List loggedSpec.Domain)) := by
  induction oa using OracleComp.inductionOn generalizing initialInputs with
  | pure x => simp
  | query_bind t oa ih =>
      dsimp only
      cases t with
      | inl t' =>
          rw [simulateQ_add_query_bind_left, simulateQ_add_query_bind_left]
          simp only [QueryImpl.liftTarget_apply, WriterT.run_bind', WriterT.run_liftM,
            StateT.run_bind, StateT.run_monadLift, monadLift_self, map_bind,
            monad_norm, List.empty_eq]
          exact bind_congr fun u => by
            simpa [Function.comp_apply] using ih u initialInputs
      | inr t' =>
          rw [simulateQ_add_query_bind_right, simulateQ_add_query_bind_right]
          simp only [WriterT.run_bind', StateT.run_bind, map_bind]
          rw [run_withLogging_apply, run_appendInputLog_apply]
          simp only [bind_assoc, pure_bind, Functor.map_map]
          exact bind_congr fun u => by simpa [List.append_assoc] using ih u (initialInputs ++ [t'])

end inputLog

/-! ## Invariants of stateful logged services -/

/-- Local invariants on the actual service state and chronological log lift through a client.
Ambient queries retain the log; every service reply contributes its full query-response entry. -/
theorem holds_of_mem_support_run_add_stateful_withLogging
    {ι : Type*} {κ World α : Type} {spec : OracleSpec ι} {loggedSpec : OracleSpec κ}
    (ambient : QueryImpl spec (StateT World ProbComp))
    (service : QueryImpl loggedSpec (StateT World ProbComp))
    (Allowed : spec.Domain → Prop)
    (Inv : QueryLog loggedSpec → World → Prop)
    (ambient_step : ∀ (input : spec.Domain), Allowed input →
      ∀ (entries : QueryLog loggedSpec) (before : World), Inv entries before →
        ∀ (after : spec.Range input × World),
          after ∈ support ((ambient input).run before) → Inv entries after.2)
    (signing_step : ∀ (request : loggedSpec.Domain)
      (entries : QueryLog loggedSpec) (before : World), Inv entries before →
        ∀ (after : loggedSpec.Range request × World),
          after ∈ support ((service request).run before) →
            Inv (entries ++ [⟨request, after.1⟩]) after.2)
    (program : OracleComp (spec + loggedSpec) α)
    (allowed : AllQueriesSatisfy program (Sum.elim Allowed (fun _ => True)))
    (entries : QueryLog loggedSpec) (before : World) (hinitial : Inv entries before)
    (out : (α × QueryLog loggedSpec) × World)
    (hout : out ∈ support
      ((simulateQ (QueryImpl.add (ambient.liftTarget _) service.withLogging)
        program).run.run before)) :
    Inv (entries ++ out.1.2) out.2 := by
  let mixed : QueryImpl (spec + loggedSpec)
      (WriterT (QueryLog loggedSpec) (StateT World ProbComp)) :=
    QueryImpl.add (ambient.liftTarget _) service.withLogging
  let augmented := QueryImpl.mk fun input : (spec + loggedSpec).Domain =>
    WriterT.appendToState (mixed input)
  let JointInv : World × QueryLog loggedSpec → Prop :=
    fun current => Inv current.2 current.1
  have augmented_step (input : (spec + loggedSpec).Domain)
      (hi : Sum.elim Allowed (fun _ => True) input)
      (start : World × QueryLog loggedSpec) (hstart : JointInv start)
      (finish : (spec + loggedSpec).Range input × (World × QueryLog loggedSpec))
      (hfinish : finish ∈ support ((augmented input).run start)) : JointInv finish.2 := by
    rcases input with native | request
    · simp only [augmented, mixed, WriterT.appendToState, StateT.run_mk,
        QueryImpl.add_eq_hAdd, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
        WriterT.run_liftM, StateT.run_map, Functor.map_map, support_map] at hfinish
      obtain ⟨answer, hanswer, rfl⟩ := hfinish
      simpa only [JointInv, List.empty_eq, List.append_nil] using
        ambient_step native hi start.2 start.1 hstart answer hanswer
    · simp only [augmented, mixed, WriterT.appendToState, StateT.run_mk,
        QueryImpl.add_eq_hAdd, QueryImpl.add_apply_inr, QueryImpl.run_withLogging_apply,
        StateT.run_bind, StateT.run_pure, map_bind, map_pure,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hfinish
      obtain ⟨answer, hanswer, rfl⟩ := hfinish
      exact signing_step request start.2 start.1 hstart answer hanswer
  have accumulated : (out.1.1, (out.2, entries ++ out.1.2)) ∈ support
      ((simulateQ augmented program).run (before, entries)) := by
    rw [← writerToState_simulateQ]
    simp only [WriterT.appendToState, StateT.run_mk, support_map]
    exact ⟨out, hout, rfl⟩
  exact allowed.holds_of_mem_support_run_simulateQ JointInv augmented_step
    hinitial accumulated

section logEntries

variable {ι : Type u} {κ : Type} {spec : OracleSpec.{u, 0} ι} {sigSpec : OracleSpec.{0, 0} κ}
  {σ : Type}
  [Preorder σ]

/-- Every entry of the log left by a `withLogging` handler for the right summand records the
output of a run of that handler's program between two intermediate states of an outer
state-monotone simulation, and the state only grows afterwards. -/
theorem exists_le_mem_support_run_of_mem_log_add_withLogging
    (outer : QueryImpl spec (StateT σ ProbComp))
    (hmono : ∀ {β : Type} (ob : OracleComp spec β) (s : σ) (z : β × σ),
      z ∈ support ((simulateQ outer ob).run s) → s ≤ z.2)
    (sign : QueryImpl sigSpec (OracleComp spec)) {α : Type}
    (oa : OracleComp (spec + sigSpec) α) {s₀ : σ} {z : (α × QueryLog sigSpec) × σ}
    (hz : z ∈ support ((simulateQ outer ((simulateQ
      ((HasQuery.toQueryImpl (spec := spec) (m := OracleComp spec)).liftTarget
        (WriterT (QueryLog sigSpec) (OracleComp spec)) + sign.withLogging) oa).run)).run s₀))
    {e : (t : sigSpec.Domain) × sigSpec.Range t} (he : e ∈ z.1.2) :
    ∃ s₁ s₂, s₀ ≤ s₁ ∧ s₂ ≤ z.2 ∧ (e.2, s₂) ∈ support ((simulateQ outer (sign e.1)).run s₁) := by
  induction oa using OracleComp.inductionOn generalizing s₀ z with
  | pure x => simp_all
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind', simulateQ_bind, StateT.run_bind,
      mem_support_bind_iff] at hz
    obtain ⟨⟨⟨u, w₁⟩, s'⟩, h₁, h₂⟩ := hz
    simp only [simulateQ_map, StateT.run_map, support_map, Set.mem_image] at h₂
    obtain ⟨⟨⟨a, w₂⟩, s''⟩, h₂, rfl⟩ := h₂
    simp only [Prod.map_snd, List.mem_append] at he
    dsimp only
    cases t with
    | inl t =>
      simp only [QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, HasQuery.toQueryImpl_apply,
        HasQuery.instOfMonadLift_query, WriterT.run_monadLift', simulateQ_map, StateT.run_map,
        support_map, Set.mem_image, Prod.mk.injEq] at h₁
      obtain ⟨⟨v, s₁'⟩, hv, ⟨⟨rfl, rfl⟩, rfl⟩⟩ := h₁
      simp only [List.empty_eq, List.not_mem_nil, false_or] at he
      obtain ⟨s₁, s₂, hs₁, hs₂, hmem⟩ := ih _ h₂ he
      exact ⟨s₁, s₂, (hmono _ _ _ hv).trans hs₁, hs₂, hmem⟩
    | inr t =>
      rw [QueryImpl.add_apply_inr, QueryImpl.run_withLogging_apply, simulateQ_bind, StateT.run_bind,
        mem_support_bind_iff] at h₁
      obtain ⟨⟨v, s₁'⟩, hv, h₁⟩ := h₁
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at h₁
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h₁
      rcases he with he | he
      · rw [List.mem_singleton] at he
        subst he
        exact ⟨s₀, _, le_rfl, hmono _ _ _ h₂, hv⟩
      · obtain ⟨s₁, s₂, hs₁, hs₂, hmem⟩ := ih _ h₂ he
        exact ⟨s₁, s₂, (hmono _ _ _ hv).trans hs₁, hs₂, hmem⟩

omit [Preorder σ] in
/-- **Invariants of a logged run.**  Let `I` be a predicate on a log and an outer state that
every outer step at an `allowed` ambient query preserves, and that every outer run of the logged
inner handler's program preserves once the run's entry is appended to the log. Then a program
whose ambient queries are all `allowed`, run through the logged handler under the outer
simulation from a state satisfying `I` with some log `log₀`, ends in a state satisfying `I` with
`log₀` followed by the log of the run. -/
theorem holds_of_mem_support_run_add_withLogging
    (outer : QueryImpl spec (StateT σ ProbComp)) (sign : QueryImpl sigSpec (OracleComp spec))
    {allowed : ι → Prop} (I : QueryLog sigSpec → σ → Prop)
    (hamb : ∀ t, allowed t → ∀ log s, I log s → ∀ z ∈ support ((outer t).run s), I log z.2)
    (hsign : ∀ t log s, I log s → ∀ z ∈ support ((simulateQ outer (sign t)).run s),
      I (log ++ [⟨t, z.1⟩]) z.2)
    {α : Type} {oa : OracleComp (spec + sigSpec) α}
    (hoa : AllQueriesSatisfy oa (Sum.elim allowed fun _ ↦ True)) {log₀ : QueryLog sigSpec}
    {s₀ : σ} (h₀ : I log₀ s₀) {z : (α × QueryLog sigSpec) × σ}
    (hz : z ∈ support ((simulateQ outer ((simulateQ
      ((HasQuery.toQueryImpl (spec := spec) (m := OracleComp spec)).liftTarget
        (WriterT (QueryLog sigSpec) (OracleComp spec)) + sign.withLogging) oa).run)).run s₀)) :
    I (log₀ ++ z.1.2) z.2 := by
  have mapped :
      outer.writerTMapBase
        (QueryImpl.add
          ((HasQuery.toQueryImpl (spec := spec) (m := OracleComp spec)).liftTarget
            (WriterT (QueryLog sigSpec) (OracleComp spec))) sign.withLogging) =
        QueryImpl.add (outer.liftTarget _)
          (QueryImpl.withLogging ⟨fun request => simulateQ outer (sign request)⟩) := by
    ext input : 1
    apply WriterT.ext
    rcases input with native | request
    · simp only [writerTMapBase_apply, QueryImpl.add_eq_hAdd, QueryImpl.add_apply_inl,
        QueryImpl.liftTarget_apply, WriterT.run_monadLift', HasQuery.toQueryImpl_apply,
        HasQuery.instOfMonadLift_query, simulateQ_map, simulateQ_spec_query]
    · simp only [writerTMapBase_apply, QueryImpl.add_eq_hAdd, QueryImpl.add_apply_inr,
        QueryImpl.run_withLogging_apply, simulateQ_bind, simulateQ_pure]
  simp only [QueryImpl.add_eq_hAdd] at mapped
  rw [simulateQ_writerTMapBase_run, mapped] at hz
  exact holds_of_mem_support_run_add_stateful_withLogging outer
    ⟨fun request => simulateQ outer (sign request)⟩ allowed I hamb hsign oa hoa
    log₀ s₀ h₀ z hz

omit [Preorder σ] in
/-- **Logged queries are counted.**  For an outer state-monotone simulation carrying a counter
`cnt` that increases by at least one across every run of the logged inner handler's program, the
length of the log is at most the counter's increase.

This is not a corollary of `exists_le_mem_support_run_of_mem_log_add_withLogging`: that lemma
places each log entry in an interval of outer states but says nothing about the intervals of
distinct entries being disjoint, so its per-entry increments cannot be summed to a count. -/
theorem length_log_le_cnt_of_mem_support_run_add_withLogging
    (outer : QueryImpl spec (StateT σ ProbComp)) (cnt : σ → ℕ)
    (hmono : ∀ {β : Type} (ob : OracleComp spec β) (s : σ) (z : β × σ),
      z ∈ support ((simulateQ outer ob).run s) → cnt s ≤ cnt z.2)
    (sign : QueryImpl sigSpec (OracleComp spec))
    (hsign : ∀ (t : sigSpec.Domain) (s : σ) (z : sigSpec.Range t × σ),
      z ∈ support ((simulateQ outer (sign t)).run s) → cnt s + 1 ≤ cnt z.2)
    {α : Type} (oa : OracleComp (spec + sigSpec) α) {s₀ : σ}
    {z : (α × QueryLog sigSpec) × σ}
    (hz : z ∈ support ((simulateQ outer ((simulateQ
      ((HasQuery.toQueryImpl (spec := spec) (m := OracleComp spec)).liftTarget
        (WriterT (QueryLog sigSpec) (OracleComp spec)) + sign.withLogging) oa).run)).run s₀)) :
    cnt s₀ + z.1.2.length ≤ cnt z.2 := by
  simpa using holds_of_mem_support_run_add_withLogging outer sign (allowed := fun _ ↦ True)
    (fun log s ↦ cnt s₀ + log.length ≤ cnt s)
    (fun t _ log s h w hw ↦ h.trans (hmono (spec.query t) s w (by simpa using hw)))
    (fun t log s h w hw ↦ by
      have := hsign t s w hw
      simp only [List.length_append, List.length_singleton]
      omega)
    (allQueriesSatisfy_of_forall (by rintro (_ | _) <;> trivial) oa) (log₀ := []) (by simp) hz

end logEntries

end QueryImpl

/-- The logging oracle for `spec`: it answers each query by making the same query to `spec` and
appends the query and its answer to a log of type `QueryLog spec`. It is
`(QueryImpl.id' spec).withLogging`. Run `oa` with `(simulateQ spec.loggingOracle oa).run`, which
returns the output of `oa` and the log of every query it made, in order; the output part is `oa`
itself (`loggingOracle.fst_map_run_simulateQ`). -/
@[expose] def OracleSpec.loggingOracle {ι : Type u} {spec : OracleSpec.{u, u} ι} :
    QueryImpl spec (WriterT (QueryLog spec) (OracleComp spec)) :=
  (QueryImpl.id' spec).withLogging

namespace loggingOracle

/-- Discarding the log of a run under the logging oracle gives back the computation. -/
@[simp]
lemma fst_map_run_simulateQ {ι : Type u} {spec : OracleSpec.{u, u} ι} {α : Type u}
    (oa : OracleComp spec α) :
    Prod.fst <$> (simulateQ spec.loggingOracle oa).run = oa := by
  rw [loggingOracle, QueryImpl.fst_map_run_withLogging, simulateQ_id']

@[simp]
lemma run_simulateQ_bind_fst {spec : OracleSpec.{0, 0} ι} {α β : Type}
    (oa : OracleComp spec α) (ob : α → OracleComp spec β) :
    ((simulateQ spec.loggingOracle oa).run >>= fun x => ob x.1) = oa >>= ob := by
  rw [← bind_map_left Prod.fst, fst_map_run_simulateQ]

lemma support_fst_map_run_simulateQ {spec : OracleSpec.{0, 0} ι} {α : Type}
    (oa : OracleComp spec α) :
    support (Prod.fst <$> (simulateQ spec.loggingOracle oa).run) = support oa := by
  rw [fst_map_run_simulateQ]

/-- Mapping a function of the run result alone over a logged run is mapping it over the bare
computation: the log is discarded. -/
@[simp]
lemma map_fst_run_simulateQ {spec : OracleSpec.{0, 0} ι} {α β : Type}
    (oa : OracleComp spec α) (h : α → β) :
    (fun x ↦ h x.1) <$> (simulateQ spec.loggingOracle oa).run = h <$> oa := by
  conv_rhs => rw [← fst_map_run_simulateQ oa]
  rw [Functor.map_map]

/-- Logging a pure optional computation returns its value with an empty log. -/
lemma run_simulateQ_optionT_pure {spec : OracleSpec.{0, 0} ι} {α : Type} (a : α) :
    (simulateQ spec.loggingOracle
        ((pure a : OptionT (OracleComp spec) α) : OracleComp spec (Option α))).run =
      pure (some a, ∅) := by
  rw [show ((pure a : OptionT (OracleComp spec) α) : OracleComp spec (Option α)) =
      (pure (some a) : OracleComp spec (Option α)) from rfl, simulateQ_pure]
  rfl

end loggingOracle

namespace OracleComp

lemma run_simulateQ_loggingOracle_query_bind
    {ι : Type u} {spec : OracleSpec.{u, u} ι} {α : Type u}
    (t : spec.Domain) (mx : spec.Range t → OracleComp spec α) :
    (simulateQ loggingOracle (liftM (query t) >>= mx)).run =
      (query t : OracleComp spec _) >>= fun u =>
        (fun p : α × QueryLog spec => (p.1, (⟨t, u⟩ : (i : spec.Domain) × spec.Range i) :: p.2))
          <$> (simulateQ loggingOracle (mx u)).run := by
  simp [loggingOracle]

section isQueryBound

/-- A run under the logging oracle makes at most `n` queries exactly when the computation does. -/
theorem isTotalQueryBound_run_simulateQ_loggingOracle_iff
    {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (oa : OracleComp spec α) (n : ℕ) :
    IsTotalQueryBound ((simulateQ loggingOracle oa).run) n ↔
    IsTotalQueryBound oa n :=
  isTotalQueryBound_iff_of_map_eq (loggingOracle.fst_map_run_simulateQ oa)

theorem isQueryBoundP_run_simulateQ_loggingOracle_iff
    {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (oa : OracleComp spec α) (p : ι → Prop) [DecidablePred p] (n : ℕ) :
    IsQueryBoundP ((simulateQ loggingOracle oa).run) p n ↔
    IsQueryBoundP oa p n :=
  isQueryBoundP_iff_of_map_eq (p := p) (loggingOracle.fst_map_run_simulateQ oa)

theorem isTotalQueryBound_run_simulateQ_withLogging_iff
    {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {ι' : Type} {spec' : OracleSpec.{0, 0} ι'}
    (so : QueryImpl spec (OracleComp spec'))
    {α : Type} (mx : OracleComp spec α) (n : ℕ) :
    IsTotalQueryBound ((simulateQ (so.withLogging) mx).run) n ↔
    IsTotalQueryBound (simulateQ so mx) n :=
  isTotalQueryBound_iff_of_map_eq (QueryImpl.fst_map_run_withLogging so mx)

theorem isQueryBoundP_run_simulateQ_withLogging_iff
    {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {ι' : Type} {spec' : OracleSpec.{0, 0} ι'}
    (so : QueryImpl spec (OracleComp spec'))
    {α : Type} (mx : OracleComp spec α)
    (q : ι' → Prop) [DecidablePred q] (n : ℕ) :
    IsQueryBoundP ((simulateQ (so.withLogging) mx).run) q n ↔
    IsQueryBoundP (simulateQ so mx) q n :=
  isQueryBoundP_iff_of_map_eq (p := q) (QueryImpl.fst_map_run_withLogging so mx)

theorem isPerIndexQueryBound_run_simulateQ_loggingOracle_iff
    {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι} {α : Type}
    (oa : OracleComp spec α) (qb : ι → ℕ) :
    IsPerIndexQueryBound ((simulateQ loggingOracle oa).run) qb ↔
    IsPerIndexQueryBound oa qb :=
  isPerIndexQueryBound_iff_of_map_eq (loggingOracle.fst_map_run_simulateQ oa)

theorem isPerIndexQueryBound_run_simulateQ_withLogging_iff
    {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {ι' : Type} [DecidableEq ι'] {spec' : OracleSpec.{0, 0} ι'}
    (so : QueryImpl spec (OracleComp spec'))
    {α : Type} (mx : OracleComp spec α) (qb : ι' → ℕ) :
    IsPerIndexQueryBound ((simulateQ (so.withLogging) mx).run) qb ↔
    IsPerIndexQueryBound (simulateQ so mx) qb :=
  isPerIndexQueryBound_iff_of_map_eq (QueryImpl.fst_map_run_withLogging so mx)

/-- A total query bound controls the length of every `loggingOracle` trace in support:
if `oa` makes at most `n` queries, then every support point of
`(simulateQ loggingOracle oa).run` has log length at most `n`. -/
theorem log_length_le_of_mem_support_run_simulateQ
    {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    {oa : OracleComp spec α} {n : ℕ}
    (hbound : IsTotalQueryBound oa n)
    {z : α × QueryLog spec}
    (hz : z ∈ support ((simulateQ loggingOracle oa).run)) :
    z.2.length ≤ n := by
  induction oa using OracleComp.inductionOn generalizing n z with
  | pure x =>
      simp only [simulateQ_pure] at hz
      obtain rfl := (mem_support_pure_iff _ _).mp hz
      simp
  | query_bind t mx ih =>
      rw [isTotalQueryBound_query_bind_iff] at hbound
      obtain ⟨hpos, hrest⟩ := hbound
      rw [run_simulateQ_loggingOracle_query_bind, support_bind] at hz
      simp only [Set.mem_iUnion, support_map] at hz
      obtain ⟨u, _, z', hz', rfl⟩ := hz
      have := ih u (hrest u) hz'
      simp only [List.length_cons]
      omega

/-- A predicate-only query bound controls every entry of a deterministic logged execution: if
every query `oa` can make is to an index satisfying `P`, then under any handler
`so : QueryImpl spec Id` each entry of the resulting log records a `P`-index at its input.
The premise quantifies over all response paths, so it is independent of `so`, while the
conclusion is about the single execution `so` produces.
`holds_of_mem_log_of_mem_support_run_simulateQ` is the probabilistic analogue. -/
theorem holds_of_mem_run_simulateQ_withLogging
    {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} {P : ι → Prop}
    (so : QueryImpl spec Id) {oa : OracleComp spec α}
    (hbound : AllQueriesSatisfy oa P) :
    ∀ e ∈ (simulateQ so.withLogging oa).run.run.2, P e.1 := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      simp
  | query_bind t mx ih =>
      rw [allQueriesSatisfy_query_bind_iff] at hbound
      rw [simulateQ_query_bind]
      simp only [OracleQuery.input_query, monadLift_self, WriterT.run_bind',
        QueryImpl.run_withLogging_apply, Id.run_bind, Id.run_map, Prod.map_snd, List.mem_append,
        Id.run_pure, List.mem_singleton]
      intro e he
      rcases he with rfl | he
      · exact hbound.1
      · exact ih (so t).run (hbound.2 _) e he

/-- A predicate-only query bound controls every entry of every `loggingOracle` trace in support:
if every query `oa` can make is to an index satisfying `P`, then each entry of each support
point's log records a `P`-index at its input. Structural reachability bounds the possible traces
without choosing query measures. -/
theorem holds_of_mem_log_of_mem_support_run_simulateQ
    {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} {P : ι → Prop}
    {oa : OracleComp spec α}
    (hbound : AllQueriesSatisfy oa P)
    {z : α × QueryLog spec}
    (hz : z ∈ support ((simulateQ loggingOracle oa).run)) :
    ∀ e ∈ z.2, P e.1 := by
  induction oa using OracleComp.inductionOn generalizing z with
  | pure x =>
      simp only [simulateQ_pure] at hz
      obtain rfl := (mem_support_pure_iff _ _).mp hz
      simp
  | query_bind t mx ih =>
      rw [allQueriesSatisfy_query_bind_iff] at hbound
      rw [run_simulateQ_loggingOracle_query_bind, support_bind] at hz
      simp only [Set.mem_iUnion, support_map] at hz
      obtain ⟨u, _, z', hz', rfl⟩ := hz
      intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact hbound.1
      · exact ih u (hbound.2 u) hz' e he

end isQueryBound

/-- `mx.withQueryLog` runs `mx` against its own oracles and returns its output together with the
log of every query it made and the answer it received, in order. It is
`(simulateQ spec.loggingOracle mx).run`. The log of `mx >>= f` is the log of `mx` followed by the
log of `f` (`withQueryLog_bind`). -/
@[expose, reducible] def withQueryLog {α} (mx : OracleComp spec α) :
    OracleComp spec (α × QueryLog spec) :=
  WriterT.run (simulateQ (QueryImpl.id' spec).withLogging mx)

section runWithLoggedOracle

variable {κ : Type u} {spec' : OracleSpec.{u, u} κ} {m : Type u → Type v} [Monad m]
  [MonadLiftT (OracleComp spec) m]

/-- Run `oa`, whose oracles are the ambient oracles `spec` and an added interface `spec'`, in a
monad `m` that lifts `OracleComp spec`. Queries to `spec` pass through unchanged, `impl` answers
queries to `spec'`, and the result pairs the output of `oa` with the log of every `spec'` query and
its answer. Chosen-message games are instances: `impl` is the scheme's signing or tagging algorithm
under a fixed key (`SignatureAlg.runWithSigningOracle_eq_runWithLoggedOracle`,
`MacAlg.runWithTaggingOracle_eq_runWithLoggedOracle`). -/
@[expose] def runWithLoggedOracle (impl : QueryImpl spec' m) (oa : OracleComp (spec + spec') α) :
    m (α × QueryLog spec') :=
  (simulateQ (spec.passthrough + impl.withLogging) oa).run

lemma runWithLoggedOracle_def (impl : QueryImpl spec' m) (oa : OracleComp (spec + spec') α) :
    runWithLoggedOracle impl oa = (simulateQ (spec.passthrough + impl.withLogging) oa).run :=
  rfl

/-- Dropping the log of a logged run gives the run without logging. -/
theorem fst_map_runWithLoggedOracle [LawfulMonad m] (impl : QueryImpl spec' m)
    (oa : OracleComp (spec + spec') α) :
    Prod.fst.{u, u} <$> runWithLoggedOracle impl oa = simulateQ (spec.passthrough + impl) oa := by
  let trace (t : (spec + spec').Domain) (v : (spec + spec').Range t) : QueryLog spec' :=
    match t with
    | .inl _ => []
    | .inr q => [⟨q, v⟩]
  have h : spec.passthrough + impl.withLogging =
      (spec.passthrough + impl).withTraceAppend trace := by
    apply QueryImpl.ext
    rintro (n | q)
    · refine WriterT.ext _ _ ?_
      simp [trace, QueryImpl.withTraceAppend_apply, QueryImpl.liftTarget_apply]
      rfl
    · rw [QueryImpl.withTraceAppend_apply]
      exact QueryImpl.withLogging_apply impl q
  rw [runWithLoggedOracle_def, h]
  exact (spec.passthrough + impl).fst_map_run_withTraceAppend trace oa

end runWithLoggedOracle

/-- Logging the queries of a stateful handler beside passed-through imports and dropping the log
gives the unlogged run, with the same final state. -/
theorem map_run_simulateQ_passthrough_add_withLogging {ν : Type*} {ι σ α : Type u}
    {I : OracleSpec.{_, u} ν} {spec : OracleSpec.{u, u} ι}
    (impl : QueryImpl spec (StateT σ (OracleComp I)))
    (program : OracleComp (I + spec) α) (state : σ) :
    (fun z : (α × QueryLog spec) × σ => (z.1.1, z.2)) <$>
      ((simulateQ (I.passthrough + impl.withLogging) program).run).run state =
      (simulateQ (I.passthrough + impl) program).run state :=
  (StateT.run_map _ _ _).symm.trans
    (congrArg (·.run state) (fst_map_runWithLoggedOracle impl program))

/-- Query logging is resource-transparent: it preserves the exact total query-bound predicate. -/
theorem isTotalQueryBound_withQueryLog_iff {α : Type}
    (mx : OracleComp spec α) (n : ℕ) :
    IsTotalQueryBound mx.withQueryLog n ↔ IsTotalQueryBound mx n := by
  simpa [withQueryLog] using
    (isTotalQueryBound_run_simulateQ_withLogging_iff
      (QueryImpl.id' spec) mx n)

/-- Query logging preserves every predicate-targeted query bound. -/
theorem isQueryBoundP_withQueryLog_iff {α : Type} (mx : OracleComp spec α) (p : ι → Prop)
    [DecidablePred p] (n : ℕ) :
    IsQueryBoundP mx.withQueryLog p n ↔ IsQueryBoundP mx p n := by
  simpa [withQueryLog] using
    (isQueryBoundP_run_simulateQ_withLogging_iff
      (QueryImpl.id' spec) mx p n)

/-- A logged program makes the queries of the program. -/
theorem allQueriesSatisfy_withQueryLog_iff {α : Type} (mx : OracleComp spec α) (P : ι → Prop) :
    AllQueriesSatisfy mx.withQueryLog P ↔ AllQueriesSatisfy mx P := by
  rw [allQueriesSatisfy_def, allQueriesSatisfy_def]
  exact isQueryBound_iff_of_map_eq (loggingOracle.fst_map_run_simulateQ mx) _ _

/-- Logging after substitution records the target queries actually made by each handler program.
One source query may make zero, one, or many target queries, in the handler's execution order.
The right side interprets source queries with these logged programs rather than mapping entries
of a source-level log. -/
theorem withQueryLog_simulateQ {ι κ : Type} {source : OracleSpec ι}
    {target : OracleSpec κ} {A : Type}
    (route : QueryImpl source (OracleComp target)) (program : OracleComp source A) :
    (simulateQ route program).withQueryLog =
      (simulateQ (QueryImpl.compose target.loggingOracle route) program).run := by
  unfold OracleComp.withQueryLog OracleSpec.loggingOracle
  rw [QueryImpl.simulateQ_compose]

/-- `pathLogResult mx path` is the output of `mx` along the execution path `path`, paired with
the query log of that path. The query index, the answers and the output may lie in any universes.
`PFunctor.FreeM.map (pathLogResult mx) (PFunctor.FreeM.withPath mx)` therefore logs a program even
when its log lies in a larger universe than its answers. When the index, the answers and the output
all lie in `Type`, it is `mx.withQueryLog` (`map_pathLogResult_withPath`). -/
@[expose, reducible] def pathLogResult {i : Type u} {oSpec : OracleSpec.{u, v} i} {β : Type w}
    (mx : OracleComp oSpec β) (path : PFunctor.FreeM.Path mx) :
    β × QueryLog oSpec :=
  (PFunctor.FreeM.output mx path, (PFunctor.FreeM.Path.trace mx path).toList)

@[reducible] private def loggedPath
    {i : Type} {oSpec : OracleSpec.{0, 0} i} {β : Type}
    (mx : OracleComp oSpec β) : OracleComp oSpec (PFunctor.FreeM.Path mx) :=
  PFunctor.FreeM.withPath mx

@[simp] private theorem loggedPath_query_bind
    {i : Type} {oSpec : OracleSpec.{0, 0} i} {β : Type}
    (t : oSpec.Domain) (next : oSpec.Range t → OracleComp oSpec β) :
    loggedPath (liftM (query t) >>= next) =
      OracleComp.queryBind t fun u =>
        PFunctor.FreeM.map
          (fun path : PFunctor.FreeM.Path (next u) =>
            (⟨u, path⟩ : PFunctor.FreeM.Path (OracleComp.queryBind t next)))
          (loggedPath (next u)) :=
  rfl

@[reducible] private def loggedRun
    {i : Type} {oSpec : OracleSpec.{0, 0} i} {β : Type}
    (mx : OracleComp oSpec β) : OracleComp oSpec (β × QueryLog oSpec) :=
  (simulateQ oSpec.loggingOracle mx).run

private theorem map_pathLogResult_loggedPath
    {i : Type} {oSpec : OracleSpec.{0, 0} i} {β : Type}
    (mx : OracleComp oSpec β) :
    PFunctor.FreeM.map (pathLogResult mx) (loggedPath mx) = loggedRun mx := by
  induction mx using OracleComp.inductionOn with
  | pure x => rfl
  | query_bind t next ih =>
      rw [loggedRun, OracleComp.run_simulateQ_loggingOracle_query_bind,
        loggedPath_query_bind]
      simp only [PFunctor.FreeM.map]
      change
        OracleComp.queryBind t (fun u =>
          PFunctor.FreeM.map
            (pathLogResult (OracleComp.queryBind t next))
            (PFunctor.FreeM.map
              (fun path : PFunctor.FreeM.Path (next u) =>
                (⟨u, path⟩ : PFunctor.FreeM.Path (OracleComp.queryBind t next)))
              (loggedPath (next u)))) =
          OracleComp.queryBind t (fun u =>
            PFunctor.FreeM.map
              (fun p : β × QueryLog oSpec => (p.1, ⟨t, u⟩ :: p.2))
              (loggedRun (next u)))
      apply congrArg (OracleComp.queryBind t)
      funext u
      rw [← ih u, ← PFunctor.FreeM.comp_map, ← PFunctor.FreeM.comp_map]
      rfl

/-- Retaining a computation's intrinsic path and then erasing it to an
output/log pair is writer-style query logging. -/
theorem map_pathLogResult_withPath
    {i : Type} {oSpec : OracleSpec.{0, 0} i} {β : Type}
    (mx : OracleComp oSpec β) :
    PFunctor.FreeM.map (pathLogResult mx) (PFunctor.FreeM.withPath mx) =
      mx.withQueryLog := by
  exact map_pathLogResult_loggedPath mx

/-- `withQueryLog` distributes over `bind`: the combined log is the
concatenation of the prefix's log and the continuation's log. -/
lemma withQueryLog_bind {ι : Type u} {spec : OracleSpec.{u, u} ι} {α β : Type u}
    (mx : OracleComp spec α) (my : α → OracleComp spec β) :
    (mx >>= my).withQueryLog =
      mx.withQueryLog >>= fun p => Prod.map id (p.2 ++ ·) <$> (my p.1).withQueryLog := by
  simp only [withQueryLog, simulateQ_bind, WriterT.run_bind']

/-- `withQueryLog` of `pure x` produces `(x, [])` — no oracle queries,
empty log. -/
@[simp, grind =]
lemma withQueryLog_pure {ι : Type u} {spec : OracleSpec.{u, u} ι} {α : Type u} (x : α) :
    (pure x : OracleComp spec α).withQueryLog = pure (x, []) :=
  rfl

/-- `withQueryLog` of a single `query t` produces `(u, [⟨t, u⟩])` where
`u` is the oracle response: one query, one log entry. -/
lemma withQueryLog_query
    {ι : Type u} {spec : OracleSpec.{u, u} ι} (t : spec.Domain) :
    (liftM (OracleSpec.query t) : OracleComp spec _).withQueryLog =
      liftM (OracleSpec.query t) >>= fun u => pure (u, [⟨t, u⟩]) := by
  simp [withQueryLog]

/-- Substituting into the logged path run and then forgetting the log is substituting into the
program. The query index, the answers and the output may lie in any universes. -/
theorem map_fst_subst_map_pathLogResult_withPath {i : Type u} {oSpec : OracleSpec.{u, v} i}
    {κ : Type u'} {target : OracleSpec.{u', v'} κ} {β : Type w}
    (impl : QueryImpl oSpec (OracleComp target)) (mx : OracleComp oSpec β) :
    PFunctor.FreeM.map Prod.fst
        (subst impl (PFunctor.FreeM.map (pathLogResult mx) (PFunctor.FreeM.withPath mx))) =
      subst impl mx := by
  rw [← subst_freeM_map, ← PFunctor.FreeM.comp_map]
  exact congrArg (subst impl) (PFunctor.FreeM.map_output_withPath mx)

/-- When the log lies in the answer universe, substituting into the logged path run is running
the logging handler. -/
theorem subst_map_pathLogResult_withPath {i : Type} {oSpec : OracleSpec.{0, 0} i}
    {κ : Type u'} {target : OracleSpec.{u', 0} κ} {β : Type}
    (impl : QueryImpl oSpec (OracleComp target)) (mx : OracleComp oSpec β) :
    subst impl (PFunctor.FreeM.map (pathLogResult mx) (PFunctor.FreeM.withPath mx)) =
      (simulateQ impl.withLogging mx).run := by
  rw [subst_eq_simulateQ, map_pathLogResult_withPath]
  induction mx using OracleComp.inductionOn with
  | pure x => rfl
  | query_bind t k ih =>
    rw [withQueryLog_bind, withQueryLog_query]
    simp [ih]
    rfl

/-- **Self-log fixed point.** The two log layers produced by
`oa.withQueryLog.withQueryLog` agree on every support point: simulating the
logging oracle over `oa.withQueryLog` records exactly the queries that the
inner `withQueryLog` already recorded, since `withQueryLog` does not add new
queries to the underlying `OracleComp`. -/
theorem withQueryLog_self_log_eq
    {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (oa : OracleComp spec α) {v : α} {l₁ l₂ : spec.QueryLog}
    (hmem : ((v, l₁), l₂) ∈ support oa.withQueryLog.withQueryLog) :
    l₁ = l₂ := by
  induction oa using OracleComp.inductionOn generalizing v l₁ l₂ with
  | pure x =>
      rw [withQueryLog_pure, withQueryLog_pure, mem_support_pure_iff] at hmem
      grind
  | query_bind t mx ih =>
      -- `grind` is slow / crashes on the fully-unfolded support membership; the
      -- staged destructuring below keeps the search space small.
      rw [withQueryLog_bind, withQueryLog_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨⟨u₁, log_q1⟩, log_q2⟩, h₁, hmem⟩ := hmem
      rw [withQueryLog_query, withQueryLog_bind, mem_support_bind_iff] at h₁
      obtain ⟨⟨u₂, log_qa⟩, h₁a, h₁b⟩ := h₁
      simp only [withQueryLog_query, mem_support_bind_iff,
        mem_support_pure_iff, Prod.mk.injEq] at h₁a
      obtain ⟨u, _, rfl, rfl⟩ := h₁a
      rw [support_map, Set.mem_image] at h₁b
      obtain ⟨⟨⟨u', l_inner⟩, l_outer⟩, h_pure, h_eq_b⟩ := h₁b
      simp only [withQueryLog_pure, mem_support_pure_iff, Prod.mk.injEq] at h_pure
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h_pure
      simp only [Prod.map_apply, id_eq, Prod.mk.injEq, List.append_nil] at h_eq_b
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h_eq_b
      rw [support_map, Set.mem_image] at hmem
      obtain ⟨⟨⟨v', l₁'⟩, l₂'⟩, h_inner_outer, h_eq⟩ := hmem
      simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at h_eq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h_eq
      simp only [map_eq_pure_bind, withQueryLog_bind, mem_support_bind_iff] at h_inner_outer
      obtain ⟨⟨⟨v', l₁'⟩, l₂'⟩, h_inner, ⟨pX, lX⟩, h_pX, h_eq_X⟩ := h_inner_outer
      simp only [withQueryLog_pure, mem_support_pure_iff, Prod.map_apply, id_eq,
        Prod.mk.injEq] at h_pX h_eq_X
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h_pX
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h_eq_X
      simp [ih u' h_inner]

/-- Simulation preserves any append-preserving projections of the source and target logs
when each request preserves its projected log. A request may issue several target queries;
only the projected entries must agree. In particular, hidden sampling queries need not appear
in either projected log. The returned value and retained entries remain jointly distributed. -/
theorem withQueryLog_simulateQ_project {ι κ α β : Type}
    {spec : OracleSpec ι} {spec' : OracleSpec κ}
    (impl : QueryImpl spec (OracleComp spec'))
    (sourceLog : QueryLog spec → List β) (targetLog : QueryLog spec' → List β)
    (hsourceNil : sourceLog [] = []) (htargetNil : targetLog [] = [])
    (hsourceAppend : ∀ s t, sourceLog (s ++ t) = sourceLog s ++ sourceLog t)
    (htargetAppend : ∀ s t, targetLog (s ++ t) = targetLog s ++ targetLog t)
    (hquery : ∀ q, (fun z => (z.1, targetLog z.2)) <$> (impl q).withQueryLog =
      (fun r => (r, sourceLog [⟨q, r⟩])) <$> impl q)
    (p : OracleComp spec α) :
    (fun z => (z.1, targetLog z.2)) <$> (simulateQ impl p).withQueryLog =
      simulateQ impl ((fun z => (z.1, sourceLog z.2)) <$> p.withQueryLog) := by
  induction p using OracleComp.inductionOn with
  | pure x => simp [hsourceNil, htargetNil]
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, withQueryLog_bind, withQueryLog_query,
      simulateQ_map, map_bind, bind_assoc, pure_bind,
      Functor.map_map, Prod.map, id_eq, hsourceAppend, htargetAppend]
    have h := congrArg (fun z => z >>= fun r =>
      (fun a => (a.1, r.2 ++ targetLog a.2)) <$> (simulateQ impl (next r.1)).withQueryLog)
      (hquery q)
    simp only [bind_map_left] at h
    refine h.trans ?_
    refine bind_congr fun r => ?_
    have htail := congrArg (Functor.map (fun z => (z.1, sourceLog [⟨q, r⟩] ++ z.2))) (ih r)
    simpa only [simulateQ_map, Functor.map_map, Function.comp_def] using htail

/-- Reindexing every logged primitive query reindexes the complete chronological log. -/
theorem withQueryLog_simulateQ_of_query {ι ι' α : Type}
    {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    (impl : QueryImpl spec (OracleComp spec')) (entry : Sigma spec → Sigma spec')
    (hquery : ∀ q : spec.Domain,
      (simulateQ impl (liftM (OracleSpec.query q) : OracleComp spec _)).withQueryLog =
        (fun p => (p.1, p.2.map entry)) <$>
          simulateQ impl (liftM (OracleSpec.query q) : OracleComp spec _).withQueryLog)
    (X : OracleComp spec α) :
    (simulateQ impl X).withQueryLog =
      (fun p => (p.1, p.2.map entry)) <$> simulateQ impl X.withQueryLog := by
  induction X using OracleComp.inductionOn with
  | pure x => simp
  | query_bind q next ih =>
    rw [simulateQ_bind, withQueryLog_bind, hquery q, withQueryLog_bind]
    simp only [withQueryLog_query, simulateQ_bind, simulateQ_map, simulateQ_pure,
      map_bind, bind_map_left, pure_bind, bind_assoc]
    refine bind_congr fun answer => ?_
    rw [ih]
    simp [Prod.map]

/-- Logging a computation lifted from the left summand of a sum spec records the
`Sum.inl`-embedded log: the lifted computation's queries are exactly the base queries,
re-indexed.

The `MonadLiftT` instance is a *free* implicit argument (not instance-bound), so this applies
whatever (possibly non-canonical) instance route appears in the goal; the query-agreement
hypothesis `hq` is typically closed by `rfl`. -/
lemma withQueryLog_liftComp_left_of_query {ι₁ ι₂ : Type} {oSpec : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂}
    {α : Type} {i₁ : MonadLiftT (OracleQuery oSpec) (OracleQuery (oSpec + spec₂))}
    (hq : ∀ (t : oSpec.Domain),
      (liftComp ((oSpec.query t : OracleQuery oSpec _) : OracleComp oSpec _) (oSpec + spec₂)
          (h := i₁))
        = (show OracleComp (oSpec + spec₂) (oSpec.Range t) from
            HasQuery.query (spec := oSpec + spec₂) (Sum.inl t)))
    (X : OracleComp oSpec α) :
    (simulateQ loggingOracle (liftComp X (oSpec + spec₂) (h := i₁))).run
      = (liftComp ((simulateQ loggingOracle X).run) (oSpec + spec₂) (h := i₁)) >>= fun p =>
          pure (p.1, QueryLog.inl p.2) := by
  let : MonadLiftT (OracleQuery oSpec) (OracleQuery (oSpec + spec₂)) := i₁
  let impl : QueryImpl oSpec (OracleComp (oSpec + spec₂)) := ⟨fun t => liftM (oSpec.query t)⟩
  have hi (t : oSpec.Domain) : impl t = HasQuery.query (spec := oSpec + spec₂) (.inl t) := by
    simpa only [liftComp_liftM_query, impl, QueryImpl.mk_apply] using hq t
  have hquery (t : oSpec.Domain) :
      (simulateQ impl (liftM (oSpec.query t) : OracleComp oSpec _)).withQueryLog =
        (fun p => (p.1, p.2.map (fun e => ⟨.inl e.1, e.2⟩))) <$>
          simulateQ impl (liftM (oSpec.query t) : OracleComp oSpec _).withQueryLog := by
    simp only [simulateQ_spec_query, hi, withQueryLog_query, simulateQ_bind, simulateQ_pure,
      map_bind, map_pure]
    simp [withQueryLog]
  simpa only [liftComp_def, map_eq_bind_pure_comp, Function.comp_apply, Function.comp_def,
    QueryLog.inl, impl, withQueryLog, OracleSpec.loggingOracle] using
    withQueryLog_simulateQ_of_query impl (fun e => ⟨.inl e.1, e.2⟩) hquery X

end OracleComp
