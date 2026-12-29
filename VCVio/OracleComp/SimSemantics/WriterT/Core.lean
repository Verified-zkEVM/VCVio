/-
Copyright (c) 2025 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.OracleComp.Support
public import VCVio.OracleComp.SimSemantics.SimulateQ
public import VCVio.OracleComp.SimSemantics.SimulateQ.Support
public import ToMathlib.Control.WriterT
public import ToMathlib.Control.StateT
public import ToMathlib.Control.WriterT.State

/-!
# Writer-monad oracle handlers

A handler `so : QueryImpl spec (WriterT ω m)` answers each query and writes an entry to a log of
type `ω`. `(simulateQ so oa).run : m (α × ω)` runs the computation `oa` and returns its output
with the log of the whole run. Mathlib gives `WriterT ω m` two monad structures: with `[Monoid ω]`
the entries are combined with `*` starting from `1`, and with `[EmptyCollection ω] [Append ω]`
(for example `List`) they are combined with `++` starting from `∅`. The hypotheses of each
statement below say which structure it uses.

This file defines combinators that merge or restack writer handlers, in parallel with the state
and reader versions in `VCVio/OracleComp/SimSemantics/StateT/Basic.lean` and
`VCVio/OracleComp/SimSemantics/ReaderT/Basic.lean`, and proves how runs of writer handlers
compose.

## Main definitions

* `QueryImpl.parallelWriterT impl₁ impl₂`: answers queries to `spec₁ + spec₂` with log
  `ω₁ × ω₂`; each query writes its entry in its own component and `1` in the other.
* `QueryImpl.sigmaWriterT impl`: the indexed version for `OracleSpec.sigma spec`, with log
  `(t : τ) → ω t`.
* `QueryImpl.flattenWriterT impl`: a handler in `WriterT ω₁ (WriterT ω₂ m)` as a handler in
  `WriterT (ω₁ × ω₂) m`.
* `QueryImpl.flattenStateTWriterT impl`: a handler in `StateT σ (WriterT ω m)` as a handler in
  `StateT (σ × ω) m` that keeps the log in the second component of the state.

## Main statements

* `OracleComp.mem_support_of_mem_support_simulateQ_writerT_run` (monoid logs),
  `OracleComp.mem_support_of_mem_support_simulateQ_writerT_run_append` (append logs): the output of
  a writer run is in the support of the original computation.
* `OracleComp.fst_map_writerT_run_simulateQ`: if, once its log is dropped, each query of a
  handler in `WriterT ω (OracleComp spec)` is the query itself, then dropping the log of a run
  gives back the original computation.
* `OracleComp.simulateQ_WriterT_compose` (append logs), `OracleComp.simulateQ_writerT_run_compose`
  (monoid logs): if a writer handler `red` into `OracleComp spec₂`, followed by `impl`, agrees
  with `game` on every query, they agree on every computation, log included.
* `OracleComp.simulateQ_writerT_stateT_run_compose`: the same for a writer over a state.
* `OracleComp.writerToState_simulateQ`: moving the log into the state with
  `WriterT.appendToState` after the run is the same as moving it at each query.
* `OracleComp.simulateQ_flattenStateTWriterT_run`: the handler from
  `QueryImpl.flattenStateTWriterT`, run from `(s, w₀)`, returns the run of the original handler
  from `s` with its log appended to `w₀`.
-/

public section

open OracleSpec Function Prod

universe u v w x idx

open scoped OracleSpec.PrimitiveQuery

namespace QueryImpl

/-- Combine a handler for `spec₁` with log monoid `ω₁` and a handler for `spec₂` with log monoid
`ω₂` into a handler for `spec₁ + spec₂` with log `ω₁ × ω₂`. A query to `spec₁` writes the entry of
`impl₁` in the first component and `1` in the second, and symmetrically for `spec₂`. -/
@[expose, simps] def parallelWriterT {ι₁ : Type u} {ι₂ : Type v}
    {spec₁ : OracleSpec.{u, w} ι₁} {spec₂ : OracleSpec.{v, w} ι₂}
    {m : Type w → Type x} [Functor m] {ω₁ ω₂ : Type w} [Monoid ω₁] [Monoid ω₂]
    (impl₁ : QueryImpl spec₁ (WriterT ω₁ m))
    (impl₂ : QueryImpl spec₂ (WriterT ω₂ m)) :
    QueryImpl (spec₁ + spec₂) (WriterT (ω₁ × ω₂) m) where
  toFun
  | .inl t => WriterT.mk <| Prod.map id (·, (1 : ω₂)) <$> (impl₁ t).run
  | .inr t => WriterT.mk <| Prod.map id ((1 : ω₁), ·) <$> (impl₂ t).run

/-- Indexed version of `QueryImpl.parallelWriterT`. A query `⟨t, q⟩` writes the entry of
`impl t q` in the `t`-th component of the log `(t : τ) → ω t` and `1` in every other component.
All the handlers share the base monad `m`, which cannot depend on `t`. -/
@[expose, simps] def sigmaWriterT {τ : Type} [DecidableEq τ] {ι : τ → Type v}
    {spec : (t : τ) → OracleSpec.{v, w} (ι t)}
    {m : Type w → Type x} [Functor m] {ω : τ → Type w} [(t : τ) → Monoid (ω t)]
    (impl : (t : τ) → QueryImpl (spec t) (WriterT (ω t) m)) :
    QueryImpl (OracleSpec.sigma spec) (WriterT ((t : τ) → ω t) m) where
  toFun
  | ⟨t, q⟩ => WriterT.mk <| Prod.map id (Function.update (fun _ => 1) t) <$> (impl t q).run

/-- Read a handler in `WriterT ω₁ (WriterT ω₂ m)` as a handler in `WriterT (ω₁ × ω₂) m`. Each query
writes the pair of the outer entry and the inner entry that the original handler writes. This is
the writer version of `QueryImpl.flattenStateT`. -/
@[expose, simps] def flattenWriterT {ι : Type _} {spec : OracleSpec ι}
    {m : Type u → Type v} [Monad m] {ω₁ ω₂ : Type u}
    (impl : QueryImpl spec (WriterT ω₁ (WriterT ω₂ m))) :
    QueryImpl spec (WriterT (ω₁ × ω₂) m) where
  toFun t :=
    WriterT.mk <| do
      let ((a, w₁), w₂) ← (impl t).run.run
      pure (a, (w₁, w₂))

/-- Read a handler in `StateT σ (WriterT ω m)` as a handler in `StateT (σ × ω) m`. A query from
state `(s, w)` runs the original handler from `s`, and if it writes the entry `w'`, the new state
is the new `σ` state paired with `w ++ w'`. This is the state-over-writer version of
`QueryImpl.flattenStateT`. -/
@[expose, simps -isSimp] def flattenStateTWriterT {ι : Type _} {spec : OracleSpec ι}
    {m : Type u → Type v} [Functor m] {σ ω : Type u} [Append ω]
    (impl : QueryImpl spec (StateT σ (WriterT ω m))) :
    QueryImpl spec (StateT (σ × ω) m) where
  toFun t :=
    StateT.mk fun p => (fun z => (z.1.1, (z.1.2, p.2 ++ z.2))) <$> ((impl t).run p.1).run

end QueryImpl

namespace OracleComp

variable {ι : Type*} {spec : OracleSpec ι} {α ω : Type w}

/-- If `z` is in the support of a writer run of `oa` with a monoid log, its output `z.1` is in the
support of `oa`. The statement forgets the log and does not bound it. For a log that is appended,
such as a `QueryLog`, use `mem_support_of_mem_support_simulateQ_writerT_run_append`. -/
theorem mem_support_of_mem_support_simulateQ_writerT_run
    {n : Type w → Type _} [Monad n] [LawfulMonad n] [MonadAttach n] [LawfulMonadAttach n]
    [Monoid ω] (impl : QueryImpl spec (WriterT ω n)) (oa : OracleComp spec α)
    {z : α × ω} (hz : z ∈ support (simulateQ impl oa).run) : z.1 ∈ support oa :=
  support_simulateQ_subset impl oa (MonadAttach.mem_support_of_run_writerT hz)

/-- If `z` is in the support of a writer run of `oa` with an appended log, such as a list or a
`QueryLog`, its output `z.1` is in the support of `oa`. For a monoid log use
`mem_support_of_mem_support_simulateQ_writerT_run`. -/
theorem mem_support_of_mem_support_simulateQ_writerT_run_append
    {n : Type w → Type _} [Monad n] [LawfulMonad n] [MonadAttach n] [LawfulMonadAttach n]
    [EmptyCollection ω] [Append ω] [LawfulAppend ω]
    (impl : QueryImpl spec (WriterT ω n)) (oa : OracleComp spec α)
    {z : α × ω} (hz : z ∈ support (simulateQ impl oa).run) : z.1 ∈ support oa := by
  induction oa using OracleComp.inductionOn generalizing z with
  | pure x =>
    rw [simulateQ_pure, WriterT.run_pure'] at hz
    simp [← LawfulMonadAttach.eq_of_canReturn_pure hz]
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind'] at hz
    obtain ⟨y, -, hy⟩ := LawfulMonadAttach.canReturn_bind_imp' hz
    obtain ⟨y', hy', rfl⟩ := LawfulMonadAttach.canReturn_map_imp' hy
    exact (mem_support_bind_iff _ _ _).2 ⟨y.1, mem_support_query t y.1, (ih y.1 (z := y') hy' :)⟩

end OracleComp

namespace OracleComp

variable {ι : Type u} {spec : OracleSpec ι} {α : Type u} {ω : Type u} [Monoid ω]

/-- Let `so` be a writer handler whose answer to each query `t`, once the log is dropped, is the
query `t` itself. Then dropping the log of the run of `oa` with `so` gives back `oa`. -/
lemma fst_map_writerT_run_simulateQ
    {so : QueryImpl spec (WriterT ω (OracleComp spec))}
    (hso : ∀ t, fst <$> (so t).run = liftM (query t))
    (oa : OracleComp spec α) : fst <$> (simulateQ so oa).run = oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp [WriterT.run_pure]
  | query_bind t oa ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, id_map,
      OracleQuery.input_query, WriterT.run_bind, map_bind]
    refine (bind_congr fun ⟨a, w₁⟩ => ?_).trans (by rw [← bind_map_left, hso t])
    simpa [← LawfulFunctor.comp_map] using ih a

end OracleComp

/-! ## Append-logged simulations -/

namespace OracleComp

variable {ι : Type idx} {spec : OracleSpec.{idx, u} ι} {ω : Type u}
  [EmptyCollection ω] [Append ω] [LawfulAppend ω]

/-- Simulating through a handler lifted into an append-logged `WriterT` logs nothing: the run is
the simulation through the handler, paired with the empty log. -/
lemma writerT_run_simulateQ_liftTarget {m : Type u → Type v} [Monad m] [LawfulMonad m]
    (impl : QueryImpl spec m) {α : Type u} (oa : OracleComp spec α) :
    (simulateQ (impl.liftTarget (WriterT ω m)) oa).run = (·, (∅ : ω)) <$> simulateQ impl oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t f ih =>
    simp only [simulateQ_bind, WriterT.run_bind', simulateQ_spec_query,
      QueryImpl.liftTarget_apply, WriterT.run_monadLift', ih, map_bind, bind_map_left]
    simp

/-- Two-stage simulation with an append log: if a handler
`red : QueryImpl spec₁ (WriterT ω (OracleComp spec₂))` followed by `impl` agrees on every query
with a handler `game : QueryImpl spec₁ (WriterT ω n)`, answer and log included, then the
agreement extends to every computation. This is the append-log version of
`simulateQ_StateT_compose`; `OracleComp.simulateQ_writerT_run_compose` is the monoid version. -/
theorem simulateQ_WriterT_compose {ι₁ ι₂ : Type*} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} {n : Type u → Type v} [Monad n] [LawfulMonad n]
    (red : QueryImpl spec₁ (WriterT ω (OracleComp spec₂))) (impl : QueryImpl spec₂ n)
    (game : QueryImpl spec₁ (WriterT ω n))
    (bridge : ∀ q : spec₁.Domain, simulateQ impl (red q).run = (game q).run)
    {α : Type u} (oa : OracleComp spec₁ α) :
    simulateQ impl (simulateQ red oa).run = (simulateQ game oa).run := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t f ih =>
    simp only [simulateQ_bind, WriterT.run_bind', simulateQ_spec_query, bridge t, simulateQ_map]
    exact bind_congr fun p => by rw [ih p.1]

end OracleComp

namespace OracleComp

/-- Two-stage simulation with a monoid log: if a writer handler `red` into `OracleComp spec₂`
followed by `impl` agrees on every query with `game`, answer and log included, then it agrees on
every computation. `OracleComp.simulateQ_WriterT_compose` is the append-log version. -/
theorem simulateQ_writerT_run_compose {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} {ω : Type} [Monoid ω] {n : Type → Type} [Monad n] [LawfulMonad n]
    (red : QueryImpl spec₁ (WriterT ω (OracleComp spec₂))) (impl : QueryImpl spec₂ n)
    (game : QueryImpl spec₁ (WriterT ω n))
    (bridge : ∀ q, simulateQ impl (red q).run = (game q).run) {α : Type}
    (oa : OracleComp spec₁ α) :
    simulateQ impl (simulateQ red oa).run = (simulateQ game oa).run := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t f ih =>
    simp only [simulateQ_bind, WriterT.run_bind, simulateQ_spec_query, bridge t, simulateQ_map]
    exact bind_congr fun p => by rw [ih p.1]

/-- Two-stage simulation with a monoid log over a state: if a handler `red` into
`WriterT ω (StateT σ (OracleComp spec₂))` followed by `impl` agrees with `game` on every query
from every state, then it agrees on every computation from every state. -/
theorem simulateQ_writerT_stateT_run_compose {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} {ω σ : Type} [Monoid ω] {n : Type → Type} [Monad n] [LawfulMonad n]
    (red : QueryImpl spec₁ (WriterT ω (StateT σ (OracleComp spec₂)))) (impl : QueryImpl spec₂ n)
    (game : QueryImpl spec₁ (WriterT ω (StateT σ n)))
    (bridge : ∀ q s, simulateQ impl ((red q).run.run s) = (game q).run.run s) {α : Type}
    (oa : OracleComp spec₁ α) (s : σ) :
    simulateQ impl ((simulateQ red oa).run.run s) = (simulateQ game oa).run.run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t f ih =>
    simp only [simulateQ_bind, WriterT.run_bind, simulateQ_spec_query, StateT.run_bind,
      StateT.run_map, bridge t, simulateQ_map]
    exact bind_congr fun p => by rw [ih p.1.1 p.2]


/-- Moving the log into the state commutes with simulation: applying `WriterT.appendToState`
to the run of `program` with a handler in `WriterT ω (StateT σ m)` is the same as running
`program` with the handler whose answer to each query is `WriterT.appendToState` of the original
answer. -/
theorem writerToState_simulateQ
    {m : Type u → Type v} [Monad m] [LawfulMonad m] {σ ω α : Type u} {ι : Type idx}
    {spec : OracleSpec.{idx, u} ι} [EmptyCollection ω] [Append ω] [LawfulAppend ω]
    (impl : QueryImpl spec (WriterT ω (StateT σ m))) (program : OracleComp spec α) :
    WriterT.appendToState (simulateQ impl program) =
      simulateQ ⟨fun input => WriterT.appendToState (impl input)⟩ program := by
  simpa only [simulateQ, WriterT.appendToStateHom] using
    (PFunctor.FreeM.liftM_natural impl
      (WriterT.appendToStateHom (m := m) (σ := σ) (ω := ω)) program)

end OracleComp

namespace OracleComp

variable {ι : Type*} {spec : OracleSpec ι} {m : Type u → Type v} [Monad m] [LawfulMonad m]
  {σ ω : Type u} [EmptyCollection ω] [Append ω] [LawfulAppend ω]

/-- Running a handler over `StateT σ (WriterT ω m)` under its flattened handler from `(s, w₀)` is
running it from `s` and appending its log to `w₀`. -/
theorem simulateQ_flattenStateTWriterT_run (impl : QueryImpl spec (StateT σ (WriterT ω m)))
    {α : Type u} (oa : OracleComp spec α) (s : σ) (w₀ : ω) :
    (simulateQ impl.flattenStateTWriterT oa).run (s, w₀) =
      (fun z : (α × σ) × ω => (z.1.1, (z.1.2, w₀ ++ z.2))) <$> ((simulateQ impl oa).run s).run := by
  induction oa using OracleComp.inductionOn generalizing s w₀ with
  | pure x => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, WriterT.run_bind',
      map_bind, QueryImpl.flattenStateTWriterT_apply, StateT.run_mk, bind_map_left]
    refine bind_congr fun z => ?_
    rw [ih z.1.1 z.1.2 (w₀ ++ z.2)]
    simp [Functor.map_map, LawfulAppend.append_assoc]

/-- The run of a handler over `StateT σ (WriterT ω m)` from the empty log, read off the run of its
flattened handler. -/
theorem run_simulateQ_eq_map_flattenStateTWriterT
    (impl : QueryImpl spec (StateT σ (WriterT ω m))) {α : Type u} (oa : OracleComp spec α)
    (s : σ) :
    ((simulateQ impl oa).run s).run =
      (fun w => ((w.1, w.2.1), w.2.2)) <$> (simulateQ impl.flattenStateTWriterT oa).run (s, ∅) := by
  rw [simulateQ_flattenStateTWriterT_run, Functor.map_map]
  simp

end OracleComp
