/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.Support
public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.OracleComp.SimSemantics.SimulateQ
public import VCVio.OracleComp.SimSemantics.Append.Core
public import ToMathlib.Control.StateT

/-!
# Stateful oracle handlers

A handler `so : QueryImpl spec (StateT σ m)` answers each query from a state `s : σ` and returns
the answer together with a new state. `(simulateQ so oa).run s` runs the computation `oa` from
initial state `s` and returns its output with the final state; `(simulateQ so oa).run' s` returns
the output alone. This file defines combinators that build, combine and restack such handlers,
and proves how a run unfolds under each of them.

The support lemmas need no probability semantics. `OracleComp.support_simulateQ_subset` and its
stateful versions hold for a handler into any lawful monad with `ExactMonadAttach`, and say that
a simulation never returns an output that the original computation cannot return.

## Main definitions

* `QueryImpl.parallelStateT impl₁ impl₂`: answers queries to `spec₁ + spec₂` with state
  `σ₁ × σ₂`; each side reads and updates only its own component.
* `QueryImpl.piStateT impl`: the indexed version for `OracleSpec.sigma spec`, with state
  `(t : τ) → σ t`.
* `QueryImpl.flattenStateT impl`: a handler in `StateT σ (StateT τ m)` as a handler in
  `StateT (σ × τ) m`.
* `QueryImpl.liftBase impl`: a handler in `StateT σ m` as a handler in `StateT σ (StateT τ m)`
  that leaves the inner state unchanged.
* `QueryImpl.mapStateTBase outer inner`: the handler `inner`, whose base monad is
  `OracleComp spec₁`, with the queries of its base computations answered by `outer`.
* `QueryImpl.withBadFlag`, `QueryImpl.withBadUpdate`: add a Boolean "bad" flag to the state. The
  first leaves the flag unchanged; the second sets it when a predicate of the query, the state
  before it and the answer holds.

## Main statements

* `QueryImpl.simulateQ_mapStateTBase_run`: running `inner` and then answering its base queries
  with `outer` is running `outer.mapStateTBase inner`.
* `OracleComp.run_simulateQ_query_bind`: a stateful run of `query t >>= oa` runs the handler at
  `t` and continues with `oa` from the new state.
* `OracleComp.simulateQ_flattenStateT_run`: the flattened handler from `(s, q)` returns what the
  nested handler returns from `s` and `q`, with the two final states paired.
* `OracleComp.support_simulateQ_subset`, `OracleComp.support_simulateQ_run'_subset`: every output
  of a simulation, stateless or stateful, is in the support of the original computation.
* `OracleComp.simulateQ_run_support_refinement`: if every step of one stateful handler can be
  matched by another with the same answer and related states, every outcome of the first
  simulation is matched by an outcome of the second.
-/

public section

universe u v w x

open OracleSpec

namespace QueryImpl

/-- Answer the base queries of a stateful handler with another handler. Here `inner` answers each
query to `spec₀` with a computation in `StateT σ (OracleComp spec₁)`, and the result answers the
same query in `StateT σ m` by running that computation from the current state and answering its
queries to `spec₁` with `outer`. -/
@[expose, simps]
def mapStateTBase {ι₀ ι₁ : Type _}
    {spec₀ : OracleSpec ι₀} {spec₁ : OracleSpec ι₁}
    {m : Type u → Type v} [Monad m] {σ : Type u}
    (outer : QueryImpl spec₁ m)
    (inner : QueryImpl spec₀ (StateT σ (OracleComp spec₁))) :
    QueryImpl spec₀ (StateT σ m) where
  toFun t :=
    StateT.mk fun s => simulateQ outer ((inner t).run s)

/-- Running a computation with the stateful handler `inner` and then answering the resulting base
queries with `outer` is the same as running it with `outer.mapStateTBase inner`. -/
theorem simulateQ_mapStateTBase_run {ι₀ ι₁ : Type _}
    {spec₀ : OracleSpec ι₀} {spec₁ : OracleSpec ι₁}
    {m : Type u → Type v} [Monad m] [LawfulMonad m] {σ : Type u}
    (outer : QueryImpl spec₁ m)
    (inner : QueryImpl spec₀ (StateT σ (OracleComp spec₁)))
    {α : Type u} (oa : OracleComp spec₀ α) (s : σ) :
    simulateQ outer ((simulateQ inner oa).run s) =
      (simulateQ (outer.mapStateTBase inner) oa).run s :=
  simulateQ_StateT_compose inner outer (outer.mapStateTBase inner) (fun _ _ => rfl) oa s

/-- Output-only corollary of `simulateQ_mapStateTBase_run`. -/
theorem simulateQ_mapStateTBase_run' {ι₀ ι₁ : Type _}
    {spec₀ : OracleSpec ι₀} {spec₁ : OracleSpec ι₁}
    {m : Type u → Type v} [Monad m] [LawfulMonad m] {σ : Type u}
    (outer : QueryImpl spec₁ m)
    (inner : QueryImpl spec₀ (StateT σ (OracleComp spec₁)))
    {α : Type u} (oa : OracleComp spec₀ α) (s : σ) :
    simulateQ outer ((simulateQ inner oa).run' s) =
      (simulateQ (outer.mapStateTBase inner) oa).run' s := by
  simp [simulateQ_mapStateTBase_run]

/-- Interpreting the base oracle of a stateful query implementation preserves every
state invariant already preserved by the inner implementation, provided the outer
interpreter preserves support. -/
theorem mapStateTBase_preserves_inv {ι₀ ι₁ ι₂ : Type u}
    {spec₀ : OracleSpec ι₀} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} {σ : Type u}
    (outer : QueryImpl spec₁ (OracleComp spec₂))
    (inner : QueryImpl spec₀ (StateT σ (OracleComp spec₁)))
    (inv : σ → Prop)
    (houter : ∀ {α : Type u} (oa : OracleComp spec₁ α),
      support (simulateQ outer oa) = support oa)
    (hinner : ∀ t s, inv s →
      ∀ y ∈ support ((inner t).run s), inv y.2) :
    ∀ t s, inv s →
      ∀ y ∈ support ((outer.mapStateTBase inner t).run s), inv y.2 := by
  intro t s hs y hy
  rw [mapStateTBase, StateT.run_mk, houter] at hy
  exact hinner t s hs y hy

/-- Combine a handler for `spec₁` with state `σ₁` and a handler for `spec₂` with state `σ₂` into a
handler for `spec₁ + spec₂` with state `σ₁ × σ₂`. A query to `spec₁` runs `impl₁` on the first
component and leaves the second unchanged, and symmetrically for `spec₂`. -/
@[expose, simps]
def parallelStateT {ι₁ : Type u} {ι₂ : Type v}
    {spec₁ : OracleSpec.{u, w} ι₁} {spec₂ : OracleSpec.{v, w} ι₂}
    {m : Type w → Type x} [Functor m] {σ₁ σ₂ : Type w}
    (impl₁ : QueryImpl spec₁ (StateT σ₁ m))
    (impl₂ : QueryImpl spec₂ (StateT σ₂ m)) :
    QueryImpl (spec₁ + spec₂) (StateT (σ₁ × σ₂) m) where
  toFun
  | .inl t => StateT.mk fun | (s₁, s₂) => Prod.map id (·, s₂) <$> (impl₁ t).run s₁
  | .inr t => StateT.mk fun | (s₁, s₂) => Prod.map id (s₁, ·) <$> (impl₂ t).run s₂

/-- Read a handler in `StateT σ (StateT τ m)` as a handler in `StateT (σ × τ) m`. A query from
state `(s, q)` runs the original handler from outer state `s` and inner state `q`, and returns the
two new states as a pair. Lemmas about projections of a product state then apply to a stack of
two state transformers. -/
@[expose, simps -isSimp]
def flattenStateT {ι : Type _} {spec : OracleSpec ι}
    {m : Type u → Type v} [Monad m] {σ τ : Type u}
    (impl : QueryImpl spec (StateT σ (StateT τ m))) :
    QueryImpl spec (StateT (σ × τ) m) where
  toFun t :=
    StateT.mk fun (s, q) =>
      (fun ((u, s'), q') => (u, (s', q'))) <$> ((impl t).run s |>.run q)

@[simp, grind =] theorem flattenStateT_liftTarget_apply_run {ι : Type _} {spec : OracleSpec ι}
    {m : Type u → Type v} [Monad m] [LawfulMonad m] {σ τ : Type u}
    (impl : QueryImpl spec (StateT τ m)) (t : spec.Domain) (s : σ) (q : τ) :
    ((impl.liftTarget (StateT σ (StateT τ m))).flattenStateT t).run (s, q) =
      (fun y : spec.Range t × τ => (y.1, (s, y.2))) <$> (impl t).run q := by
  simp [flattenStateT_apply]

/-- Read a handler in `StateT σ m` as a handler in `StateT σ (StateT τ m)`: each query runs the
original handler on the outer state and leaves the inner state `τ` unchanged. -/
@[expose, simps]
def liftBase {ι : Type _} {spec : OracleSpec ι}
    {m : Type u → Type v} [Monad m] {σ τ : Type u}
    (impl : QueryImpl spec (StateT σ m)) :
    QueryImpl spec (StateT σ (StateT τ m)) where
  toFun t :=
    StateT.mk fun s => liftM ((impl t).run s)

/-- Flattening a base-lifted handler leaves the new inner state untouched: the query runs in the
original stack and the inner state is reattached unchanged. -/
theorem flattenStateT_liftBase_apply_run {ι : Type _} {spec : OracleSpec ι}
    {m : Type u → Type v} [Monad m] [LawfulMonad m] {σ τ : Type u}
    (impl : QueryImpl spec (StateT σ m)) (t : spec.Domain) (s : σ) (q : τ) :
    ((liftBase (τ := τ) impl).flattenStateT t).run (s, q) =
      (fun z : spec.Range t × σ => (z.1, (z.2, q))) <$> (impl t).run s := by
  simp [flattenStateT_apply, liftBase_apply, StateT.run_monadLift, Functor.map_map]

/-- Flattening a stateless handler lifted into a two-level `StateT` stack gives the same handler
lifted into the flattened stack. -/
theorem flattenStateT_liftTarget_base {ι : Type _} {spec : OracleSpec ι}
    {m : Type u → Type v} [Monad m] [LawfulMonad m] {σ τ : Type u}
    (impl : QueryImpl spec m) :
    (impl.liftTarget (StateT σ (StateT τ m))).flattenStateT =
      impl.liftTarget (StateT (σ × τ) m) := by
  ext t : 1
  refine StateT.ext fun p => ?_
  obtain ⟨s, q⟩ := p
  simp [flattenStateT_apply, StateT.run_monadLift, Functor.map_map]

/-- A stateless handler lifted into `StateT` runs the handler and keeps the state. -/
theorem liftTarget_apply_run {ι : Type _} {spec : OracleSpec ι}
    {m : Type u → Type v} [Monad m] [LawfulMonad m] {σ : Type u}
    (impl : QueryImpl spec m) (t : spec.Domain) (s : σ) :
    ((impl.liftTarget (StateT σ m)) t).run s = (fun u ↦ (u, s)) <$> impl t := by
  simp

/-- A stateless forwarding handler commutes with any change of the state it carries. -/
theorem run_liftTarget_map_eq {ι : Type _} {spec : OracleSpec ι}
    {m : Type u → Type v} [Monad m] [LawfulMonad m] {σ₁ σ₂ : Type u}
    (impl : QueryImpl spec m) (f : σ₁ → σ₂) (t : spec.Domain) (s : σ₁) :
    Prod.map id f <$> ((impl.liftTarget (StateT σ₁ m)) t).run s =
      ((impl.liftTarget (StateT σ₂ m)) t).run (f s) := by
  simp [Functor.map_map]

/-- Running `(outer.mapStateTBase inner).flattenStateT t` from `(s, q)` simulates
`(inner t).run s` with `outer` from state `q`, then maps
`((u, s'), q')` to `(u, (s', q'))`. -/
@[simp, grind =] theorem flattenStateT_mapStateTBase_apply_run {ι₀ ι₁ : Type _}
    {spec₀ : OracleSpec ι₀} {spec₁ : OracleSpec ι₁}
    {m : Type u → Type v} [Monad m] {σ τ : Type u}
    (outer : QueryImpl spec₁ (StateT τ m))
    (inner : QueryImpl spec₀ (StateT σ (OracleComp spec₁)))
    (t : spec₀.Domain) (s : σ) (q : τ) :
    ((outer.mapStateTBase inner).flattenStateT t).run (s, q) =
      (fun y : (spec₀.Range t × σ) × τ => (y.1.1, (y.1.2, y.2))) <$>
        (simulateQ outer ((inner t).run s)).run q :=
  rfl

/-- Indexed version of `QueryImpl.parallelStateT`. A query `⟨t, q⟩` runs `impl t q` on the `t`-th
component of the state `(t : τ) → σ t` and writes the new component back with `Function.update`,
which needs `DecidableEq τ`. All the handlers share the base monad `m`, which cannot depend on
`t`. -/
@[expose, simps]
def piStateT {τ : Type} [DecidableEq τ] {ι : τ → Type v}
    {spec : (t : τ) → OracleSpec.{v, w} (ι t)}
    {m : Type w → Type x} [Monad m] {σ : τ → Type w}
    (impl : (t : τ) → QueryImpl (spec t) (StateT (σ t) m)) :
    QueryImpl (OracleSpec.sigma spec) (StateT ((t : τ) → σ t) m) where
  toFun
  | ⟨t, q⟩ => StateT.mk fun s => Prod.map id (Function.update s t) <$> (impl t q).run (s t)

/-- Add a Boolean "bad" flag to the state of `impl` and leave it unchanged. A query from state
`(s, b)` runs `impl` from `s` and returns its answer with state `(s', b)`, where `s'` is the new
state of `impl`. -/
@[expose, simps -isSimp]
def withBadFlag {ι : Type u} {spec : OracleSpec.{u, v} ι}
    {m : Type v → Type w} [Functor m] {σ : Type v}
    (impl : QueryImpl spec (StateT σ m)) :
    QueryImpl spec (StateT (σ × Bool) m) where
  toFun t :=
    StateT.mk fun | (s, b) => Prod.map id (·, b) <$> (impl t).run s

/-- Add a Boolean "bad" flag to the state of `impl` and set it when `f` holds. A query `t` from
state `(s, b)` runs `impl` from `s`, and if it returns the answer `v` with new state `s'`, the new
state is `(s', b || f t s v)`. Once the flag is `true` it stays `true`. -/
@[expose, simps -isSimp]
def withBadUpdate {ι : Type u} {spec : OracleSpec.{u, v} ι}
    {m : Type v → Type w} [Functor m] {σ : Type v}
    (impl : QueryImpl spec (StateT σ m))
    (f : (t : spec.Domain) → σ → spec.Range t → Bool) :
    QueryImpl spec (StateT (σ × Bool) m) where
  toFun t :=
    StateT.mk fun | (s, b) => (fun (v, s') => (v, s', b || f t s v)) <$> (impl t).run s

/-- Run-shape of `withBadFlag`: the lifted implementation maps the underlying run by tagging
each `(value, state)` pair with the unchanged bad flag `b`. -/
@[simp, grind =] lemma withBadFlag_apply_run {ι : Type u} {spec : OracleSpec.{u, v} ι}
    {m : Type v → Type w} [Functor m] {σ : Type v}
    (impl : QueryImpl spec (StateT σ m)) (t : spec.Domain) (s : σ) (b : Bool) :
    (impl.withBadFlag t).run (s, b) =
      (fun (vs : spec.Range t × σ) => (vs.1, vs.2, b)) <$> (impl t).run s := rfl

/-- Run-shape of `withBadUpdate`: the lifted implementation maps the underlying run by
appending the OR-updated bad flag `b || f t s vs.1`. -/
@[simp, grind =] lemma withBadUpdate_apply_run {ι : Type u} {spec : OracleSpec.{u, v} ι}
    {m : Type v → Type w} [Functor m] {σ : Type v}
    (impl : QueryImpl spec (StateT σ m))
    (f : (t : spec.Domain) → σ → spec.Range t → Bool)
    (t : spec.Domain) (s : σ) (b : Bool) :
    (impl.withBadUpdate f t).run (s, b) =
      (fun (vs : spec.Range t × σ) =>
        (vs.1, vs.2, b || f t s vs.1)) <$> (impl t).run s := rfl

end QueryImpl

namespace OracleComp

variable {ι : Type*} {spec : OracleSpec ι} {m : Type u → Type v} [Monad m] {σ : Type u}

/-- Running a base-monad action lifted into `StateT σ m` threads the state `s` through
unchanged, pairing it with the produced value. -/
lemma liftM_run_StateT {α : Type u} (x : m α) (s : σ) :
    (liftM x : StateT σ m α).run s = x >>= fun a => pure (a, s) :=
  StateT.run_lift x s

variable [LawfulMonad m] (so : QueryImpl spec (StateT σ m))

/-- Simulating a query followed by a continuation, under a stateful handler, runs the handler
at that query and threads its output state into the simulation of the continuation.

This is the `StateT`-run form of `simulateQ_query_bind`: it is the step lemma that drives an
`OracleComp.inductionOn` over a computation simulated by a stateful oracle, which would
otherwise be re-derived per handler at the call site. -/
lemma run_simulateQ_query_bind {α : Type u} (t : spec.Domain)
    (oa : spec.Range t → OracleComp spec α) (s : σ) :
    (simulateQ so ((liftM (spec.query t) : OracleComp spec _) >>= oa)).run s =
      (so t).run s >>= fun us => (simulateQ so (oa us.1)).run us.2 := by
  simp [simulateQ_query, StateT.run_bind, monad_norm,
    OracleQuery.cont_query, OracleQuery.input_query]

/-- If the state type is `Subsingleton`, then a stateful run is determined by its output alone:
it is the `run'` of the simulation paired with any state `s'`. -/
lemma StateT_run_simulateQ_eq_map_run'_simulateQ {α} [Subsingleton σ]
    (oa : OracleComp spec α) (s s' : σ) :
    (simulateQ so oa).run s = (·, s') <$> (simulateQ so oa).run' s := by
  simp [show (fun x : α × σ => (x.1, s')) = id from
    funext fun x => Prod.ext rfl (Subsingleton.elim _ _)]

/-- If a `StateT` implementation passes every query through unchanged after discarding state
(`(so t).run' s = query t`), then simulating a computation and projecting out the final state
recovers the original computation. -/
lemma StateT_run'_simulateQ_eq_self {α} (so : QueryImpl spec (StateT σ (OracleComp spec)))
    (h : ∀ t s, (so t).run' s = query t)
    (oa : OracleComp spec α) (s : σ) : (simulateQ so oa).run' s = oa := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t oa ih =>
    simp only [StateT.run'_eq] at ih
    simpa [ih] using congr_arg (· >>= oa) (h t s)

variable {τ : Type u}

/-- Running a computation under a flattened nested-state implementation is the
same as running the original nested computation and reassociating the final
states into a product. -/
theorem simulateQ_flattenStateT_run
    (impl : QueryImpl spec (StateT σ (StateT τ m)))
    {α : Type u} (oa : OracleComp spec α) (s : σ) (q : τ) :
    (simulateQ impl.flattenStateT oa).run (s, q) =
      (do
        let ((a, s'), q') ← (simulateQ impl oa).run s |>.run q
        pure (a, (s', q')) : m (α × (σ × τ))) := by
  induction oa using OracleComp.inductionOn generalizing s q <;>
    simp_all [QueryImpl.flattenStateT_apply]

/-- Output-only corollary of `simulateQ_flattenStateT_run`. -/
theorem simulateQ_flattenStateT_run'
    (impl : QueryImpl spec (StateT σ (StateT τ m)))
    {α : Type u} (oa : OracleComp spec α) (s : σ) (q : τ) :
    (simulateQ impl.flattenStateT oa).run' (s, q) =
      (Prod.fst <$> (simulateQ impl oa).run s).run' q := by
  simp [simulateQ_flattenStateT_run]

/-- Running a computation with the stateful handler `inner` and then answering its base queries
with the stateful handler `outer` from state `q` is the same computation as running it with
`(outer.mapStateTBase inner).flattenStateT` from `(s, q)`, up to reassociating
`((output, innerState), outerState)` as `(output, (innerState, outerState))`. -/
theorem simulateQ_mapStateTBase_run_eq_map_flattenStateT
    {ι₀ ι₁ : Type _} {spec₀ : OracleSpec ι₀} {spec₁ : OracleSpec ι₁}
    {m : Type u → Type v} [Monad m] [LawfulMonad m] {σ τ : Type u}
    (outer : QueryImpl spec₁ (StateT τ m))
    (inner : QueryImpl spec₀ (StateT σ (OracleComp spec₁)))
    {α : Type u} (oa : OracleComp spec₀ α) (s : σ) (q : τ) :
    (simulateQ outer ((simulateQ inner oa).run s)).run q =
      (fun z : α × (σ × τ) => ((z.1, z.2.1), z.2.2)) <$>
        (simulateQ (outer.mapStateTBase inner).flattenStateT oa).run (s, q) := by
  simp [QueryImpl.simulateQ_mapStateTBase_run, simulateQ_flattenStateT_run]

end OracleComp

namespace OracleComp

variable {ι : Type*} {spec : OracleSpec ι}

section support_simulateQ_StateT

variable {α : Type w}

/-- Simulating an `OracleComp` through an implementation in a monad `n` can only shrink the
support: any output reachable after simulation was already reachable in the original computation
(where oracle queries may return any value). -/
theorem support_simulateQ_subset
    {n : Type w → Type _} [Monad n] [LawfulMonad n] [MonadAttach n] [ExactMonadAttach n]
    (impl : QueryImpl spec n) (oa : OracleComp spec α) :
    support (simulateQ impl oa) ⊆ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t k ih =>
    intro x hx
    simp only [simulateQ_bind, simulateQ_spec_query, MonadAttach.support_bind, Set.mem_iUnion,
      exists_prop] at hx
    obtain ⟨u, -, hx⟩ := hx
    exact (mem_support_bind_iff _ _ _).2 ⟨u, mem_support_query t u, ih u hx⟩

/-- Simulating an `OracleComp` through an implementation that can give every answer to every
query keeps the support. `uniformSampleImpl.support_simulateQ` is the case of uniform sampling. -/
theorem support_simulateQ_of_support_eq_univ
    {n : Type w → Type _} [Monad n] [LawfulMonad n] [MonadAttach n] [ExactMonadAttach n]
    (impl : QueryImpl spec n) (himpl : ∀ t, support (impl t) = Set.univ) (oa : OracleComp spec α) :
    support (simulateQ impl oa) = support oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t k ih => simp [himpl, ih]

/-- If `z` is in the support of a writer run of `oa`, its output `z.1` is in the support
of `oa`. This forgets the monoid log and imposes no bound on it. -/
theorem mem_support_of_mem_support_simulateQ_writerT_run
    {n : Type w → Type _} [Monad n] [LawfulMonad n] [MonadAttach n] [ExactMonadAttach n]
    {ω : Type w} [Monoid ω] (impl : QueryImpl spec (WriterT ω n)) (oa : OracleComp spec α)
    {z : α × ω} (hz : z ∈ support (simulateQ impl oa).run) : z.1 ∈ support oa :=
  support_simulateQ_subset impl oa (MonadAttach.mem_support_of_run_writerT hz)

/-- Simulating an `OracleComp` through a stateful implementation in monad `m` can only shrink the
support: any output reachable after simulation was already reachable in the original computation
(where oracle queries may return any value). The statement needs no probability interpretation. -/
theorem support_simulateQ_run'_subset
    {n : Type w → Type _} [Monad n] [LawfulMonad n] [MonadAttach n] [ExactMonadAttach n]
    {σ : Type w}
    (impl : QueryImpl spec (StateT σ n))
    (oa : OracleComp spec α) (s : σ) :
    support ((simulateQ impl oa).run' s) ⊆ support oa := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t k ih =>
    intro x hx
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind,
      MonadAttach.support_map,
      MonadAttach.support_bind, Set.mem_image, Set.mem_iUnion, exists_prop] at hx ⊢
    obtain ⟨⟨a, s'⟩, ⟨⟨u, s''⟩, -, hsupp⟩, rfl⟩ := hx
    refine ⟨u, mem_support_query t u, ih u s'' ?_⟩
    rw [StateT.run'_eq, MonadAttach.support_map]
    exact Set.mem_image_of_mem _ hsupp

/-- If `z` is in the support of a stateful run of `oa`, its output `z.1` is in the support of
`oa`. -/
theorem mem_support_of_mem_support_simulateQ_run
    {n : Type w → Type _} [Monad n] [LawfulMonad n] [MonadAttach n] [ExactMonadAttach n]
    {σ : Type w} (impl : QueryImpl spec (StateT σ n)) (oa : OracleComp spec α) (s : σ)
    {z : α × σ} (hz : z ∈ support ((simulateQ impl oa).run s)) : z.1 ∈ support oa := by
  apply support_simulateQ_run'_subset impl oa s
  rw [StateT.run'_eq, MonadAttach.support_map]
  exact Set.mem_image_of_mem _ hz

end support_simulateQ_StateT

/-- Compare the runs of one computation `body` under two stateful handlers `cheap` and `full`,
whose states are related by `R`. Assume that whenever the states are related and `cheap` can
return an answer with a new state, `full` can return the same answer with a related new state.
Then every outcome `(outcome, sCheap')` of the run with `cheap` is matched by an outcome
`(outcome, sFull')` of the run with `full` with `R sCheap' sFull'`.

The two handlers may use different oracles and state types. The statement is about supports and
needs no probability semantics. -/
theorem simulateQ_run_support_refinement
    {ι ιCheap ιFull σCheap σFull α : Type}
    {front : OracleSpec.{0, 0} ι}
    {cheapSpec : OracleSpec.{0, 0} ιCheap} {fullSpec : OracleSpec.{0, 0} ιFull}
    (cheap : QueryImpl front (StateT σCheap (OracleComp cheapSpec)))
    (full : QueryImpl front (StateT σFull (OracleComp fullSpec)))
    (R : σCheap → σFull → Prop)
    (hstep : ∀ (t : front.Domain) (sCheap : σCheap) (sFull : σFull),
      R sCheap sFull → ∀ (reply : front.Range t) (sCheap' : σCheap),
        (reply, sCheap') ∈ support ((cheap t).run sCheap) →
        ∃ sFull', (reply, sFull') ∈ support ((full t).run sFull) ∧ R sCheap' sFull')
    (body : OracleComp front α) (sCheap : σCheap) (sFull : σFull) (hR : R sCheap sFull)
    (outcome : α) (sCheap' : σCheap)
    (hcheap : (outcome, sCheap') ∈ support ((simulateQ cheap body).run sCheap)) :
    ∃ sFull', (outcome, sFull') ∈ support ((simulateQ full body).run sFull) ∧ R sCheap' sFull' := by
  induction body using OracleComp.inductionOn generalizing sCheap sFull with
  | pure value =>
    have same : (outcome, sCheap') = (value, sCheap) :=
      OracleComp.eq_of_mem_support_pure _
        (by simpa only [simulateQ_pure, StateT.run_pure] using hcheap)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact ⟨sFull, by simp, hR⟩
  | query_bind t next ih =>
    rw [OracleComp.run_simulateQ_query_bind] at hcheap
    obtain ⟨⟨reply, middleCheap⟩, hcheapStep, hcheapTail⟩ :=
      OracleComp.mem_support_bind_peel _ _ hcheap
    obtain ⟨middleFull, hfullStep, hmiddle⟩ :=
      hstep t sCheap sFull hR reply middleCheap hcheapStep
    obtain ⟨finalFull, hfullTail, hfinal⟩ := ih reply middleCheap middleFull hmiddle hcheapTail
    refine ⟨finalFull, ?_, hfinal⟩
    rw [OracleComp.run_simulateQ_query_bind]
    exact (mem_support_bind_iff _ _ _).2 ⟨(reply, middleFull), hfullStep, hfullTail⟩

/-- If a stateful handler never changes its state and answers each query from state `s` as the
stateless handler `fixed s` does, then a run from `s` is the simulation with `fixed s`, paired
with the unchanged state `s`. -/
theorem simulateQ_readOnly_run {ι : Type} {spec : OracleSpec ι} {σ α : Type}
    {n : Type → Type v} [Monad n] [LawfulMonad n]
    (impl : QueryImpl spec (StateT σ n)) (fixed : σ → QueryImpl spec n)
    (h : ∀ q s, (impl q).run s = (fun x => (x, s)) <$> fixed s q)
    (oa : OracleComp spec α) (s : σ) :
    (simulateQ impl oa).run s = (fun x => (x, s)) <$> simulateQ (fixed s) oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, StateT.run_bind,
      h, bind_map_left, map_bind, ih]

end OracleComp

open OracleComp

/-- `run'`-level corollary of `simulateQ_bind_map_eq_of_body`: if the two bodies of a bind agree
under `simulateQ` up to a pure post-map `f`, then so do the `run'`s of the simulated binds from
any initial state. -/
lemma StateT.run'_simulateQ_bind_map_eq_of_body
    {ι : Type} {σ α β γ : Type} {spec : OracleSpec ι}
    {n : Type → Type} [Monad n] [LawfulMonad n]
    (impl : QueryImpl spec (StateT σ n))
    (oa : OracleComp spec α) (body₁ : α → OracleComp spec β)
    (body₂ : α → OracleComp spec γ) (f : γ → β) (s : σ)
    (hBody : ∀ a, simulateQ impl (body₁ a) = f <$> simulateQ impl (body₂ a)) :
    (simulateQ impl (oa >>= body₁)).run' s =
      f <$> (simulateQ impl (oa >>= body₂)).run' s := by
  rw [← StateT.run'_map']
  exact congrArg (fun mx : StateT σ n β ↦ mx.run' s)
    (simulateQ_bind_map_eq_of_body impl oa body₁ body₂ f hBody)

/-- If every `some a` in the support of `oa : OracleComp spec (Option α)` satisfies `P`, then so
does every value in the support of the `OptionT` computation that runs `oa` with a stateful
handler from `s₀` and drops the final state. -/
lemma OptionT.aux_mem_support_simulateQ_run'
    {ι σ α : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT σ ProbComp))
    (oa : OracleComp spec (Option α)) (s₀ : σ) (P : α → Prop)
    (h : ∀ x ∈ support oa, ∀ a, x = some a → P a)
    {x : α} (hx : x ∈ support (OptionT.mk ((simulateQ impl oa).run' s₀))) : P x := by
  rw [MonadAttach.mem_support, MonadAttach.OptionT.canReturn_iff] at hx
  exact h (some x) (support_simulateQ_run'_subset impl oa s₀ hx) x rfl

/-! ### Binds through a stateful handler -/

namespace OracleComp

/-- Running a bind through a stateful handler runs the continuation from the reached state. -/
lemma run_simulateQ_bind {ι σ α β : Type} {spec : OracleSpec.{0, 0} ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (oa : OracleComp spec α)
    (f : α → OracleComp spec β) (s : σ) :
    (simulateQ impl (oa >>= f)).run s =
      (simulateQ impl oa).run s >>= fun p => (simulateQ impl (f p.1)).run p.2 := by
  rw [simulateQ_bind, StateT.run_bind]

/-- `run_simulateQ_bind` for the output alone. -/
lemma run'_simulateQ_bind {ι σ α β : Type} {spec : OracleSpec.{0, 0} ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (oa : OracleComp spec α)
    (f : α → OracleComp spec β) (s : σ) :
    (simulateQ impl (oa >>= f)).run' s =
      (simulateQ impl oa).run s >>= fun p => (simulateQ impl (f p.1)).run' p.2 := by
  rw [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  rfl

end OracleComp

/-! ### Projecting the state of a run -/

namespace OracleComp

/-- If each query of `impl₁` from a state `s`, with `proj` applied to its final state, equals the
same query of `impl₂` from `proj s`, then the run of any oracle computation under `impl₁`, with
`proj` applied to its final state, equals its run under `impl₂` from the projected state. Use it
to replace a handler by one that keeps less state. -/
theorem map_run_simulateQ_eq_of_query_map_eq
    {ι : Type*} {spec : OracleSpec ι}
    {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {σ₁ σ₂ : Type _}
    (impl₁ : QueryImpl spec (StateT σ₁ m))
    (impl₂ : QueryImpl spec (StateT σ₂ m))
    (proj : σ₁ → σ₂)
    (hproj : ∀ t s,
      Prod.map id proj <$> (impl₁ t).run s = (impl₂ t).run (proj s))
    {α : Type u} (oa : OracleComp spec α) (s : σ₁) :
    Prod.map id proj <$> (simulateQ impl₁ oa).run s =
      (simulateQ impl₂ oa).run (proj s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x =>
      simp
  | query_bind t oa ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, map_bind]
      rw [← hproj t s, bind_map_left]
      exact bind_congr fun x => by simpa using ih x.1 x.2

/-- `run'` projection corollary of `map_run_simulateQ_eq_of_query_map_eq`. -/
theorem run'_simulateQ_eq_of_query_map_eq
    {ι : Type*} {spec : OracleSpec ι}
    {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {σ₁ σ₂ : Type _}
    (impl₁ : QueryImpl spec (StateT σ₁ m))
    (impl₂ : QueryImpl spec (StateT σ₂ m))
    (proj : σ₁ → σ₂)
    (hproj : ∀ t s,
      Prod.map id proj <$> (impl₁ t).run s = (impl₂ t).run (proj s))
    {α : Type u} (oa : OracleComp spec α) (s : σ₁) :
    (simulateQ impl₁ oa).run' s = (simulateQ impl₂ oa).run' (proj s) := by
  have hmap := congrArg (fun p => Prod.fst <$> p)
    (map_run_simulateQ_eq_of_query_map_eq impl₁ impl₂ proj hproj oa s)
  simpa [StateT.run'_eq, Functor.map_map, Function.comp_def] using hmap

end OracleComp

/-! ### Running two stateful handlers side by side -/

namespace QueryImpl

open OracleComp

variable {ι₁ ι₂ : Type*} {spec₁ : OracleSpec.{_, u} ι₁} {spec₂ : OracleSpec.{_, u} ι₂}
  {m : Type u → Type v} [Monad m] [LawfulMonad m] {σ₁ σ₂ : Type u} {α : Type u}

/-- A computation lifted into the left summand runs under `parallelStateT` as under the left
handler, and the right state does not change. -/
theorem run_simulateQ_parallelStateT_liftComp_left (impl₁ : QueryImpl spec₁ (StateT σ₁ m))
    (impl₂ : QueryImpl spec₂ (StateT σ₂ m)) (oa : OracleComp spec₁ α) (s₁ : σ₁) (s₂ : σ₂) :
    (simulateQ (impl₁.parallelStateT impl₂) (liftComp oa (spec₁ + spec₂))).run (s₁, s₂) =
      (fun z => (z.1, z.2, s₂)) <$> (simulateQ impl₁ oa).run s₁ := by
  rw [simulateQ_liftComp_left_eq_of_apply _ ⟨fun t => impl₁.parallelStateT impl₂ (.inl t)⟩
    fun _ => rfl]
  exact (map_run_simulateQ_eq_of_query_map_eq _ _ (·, s₂) (fun _ _ => rfl) oa s₁).symm

/-- A computation lifted into the right summand runs under `parallelStateT` as under the right
handler, and the left state does not change. -/
theorem run_simulateQ_parallelStateT_liftComp_right (impl₁ : QueryImpl spec₁ (StateT σ₁ m))
    (impl₂ : QueryImpl spec₂ (StateT σ₂ m)) (oa : OracleComp spec₂ α) (s₁ : σ₁) (s₂ : σ₂) :
    (simulateQ (impl₁.parallelStateT impl₂) (liftComp oa (spec₁ + spec₂))).run (s₁, s₂) =
      (fun z => (z.1, s₁, z.2)) <$> (simulateQ impl₂ oa).run s₂ := by
  rw [simulateQ_liftComp_right_eq_of_apply _ ⟨fun t => impl₁.parallelStateT impl₂ (.inr t)⟩
    fun _ => rfl]
  exact (map_run_simulateQ_eq_of_query_map_eq _ _ (s₁, ·) (fun _ _ => rfl) oa s₂).symm

/-- If the right handler of `parallelStateT` ignores its state, the right state never changes
and the left state evolves as under `impl₁.addLift impl₂`. -/
theorem run_simulateQ_parallelStateT_liftTarget (impl₁ : QueryImpl spec₁ (StateT σ₁ m))
    (impl₂ : QueryImpl spec₂ m) (oa : OracleComp (spec₁ + spec₂) α) (s₁ : σ₁) (s₂ : σ₂) :
    (simulateQ (impl₁.parallelStateT (impl₂.liftTarget (StateT σ₂ m))) oa).run (s₁, s₂) =
      (fun z => (z.1, z.2, s₂)) <$>
        (simulateQ (impl₁.addLift impl₂ : QueryImpl _ (StateT σ₁ m)) oa).run s₁ := by
  refine (map_run_simulateQ_eq_of_query_map_eq _ _ (·, s₂) (fun t s => ?_) oa s₁).symm
  rcases t with t | t
  · rfl
  · simp [parallelStateT_apply, addLift_def, Functor.map_map]

/-- A stateless handler `h₀` for `a` answers the same queries inside the left factor of
`parallelStateT` as beside it. So a computation over `a + (spec₁ + spec₂)`, lifted into
`(a + spec₁) + spec₂`, runs the same under both groupings. -/
theorem simulateQ_parallelStateT_liftComp_assoc {ι : Type*} {a : OracleSpec.{_, u} ι}
    (h₀ : QueryImpl a m) (impl₁ : QueryImpl spec₁ (StateT σ₁ m))
    (impl₂ : QueryImpl spec₂ (StateT σ₂ m)) (oa : OracleComp (a + (spec₁ + spec₂)) α) :
    simulateQ ((h₀.liftTarget (StateT σ₁ m) + impl₁).parallelStateT impl₂)
        (liftComp oa ((a + spec₁) + spec₂)) =
      simulateQ (h₀.liftTarget (StateT (σ₁ × σ₂) m) + impl₁.parallelStateT impl₂) oa := by
  have regroup : (h₀.liftTarget (StateT σ₁ m) + impl₁).parallelStateT impl₂ =
      (h₀.liftTarget (StateT (σ₁ × σ₂) m) +
        (⟨fun t => impl₁.parallelStateT impl₂ (.inl t)⟩ : QueryImpl spec₁ _)) +
        (⟨fun t => impl₁.parallelStateT impl₂ (.inr t)⟩ : QueryImpl spec₂ _) := by
    ext ((q | q) | q) : 1
    · apply StateT.ext
      rintro ⟨s₁, s₂⟩
      simp [parallelStateT_apply, Functor.map_map]
    all_goals rfl
  rw [regroup, simulateQ_add_add_liftComp_assoc]
  congr 1

end QueryImpl
