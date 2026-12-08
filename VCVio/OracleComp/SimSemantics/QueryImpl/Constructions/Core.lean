/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module
public import VCVio.OracleComp.Support
public import VCVio.OracleComp.SimSemantics.QueryImpl.Compose

/-!
# Composition and instrumentation of oracle handlers

This file defines `QueryImpl.preInsert` and `QueryImpl.postInsert`, the building blocks for
instrumented handlers: handlers that answer like a base handler and also record something, such as
a trace, a cost or a log. Both take a base handler `so : QueryImpl spec m` and a per-query side
effect in a monad `n` that `m` lifts into, and produce a handler `QueryImpl spec n` that wraps the
base with that side effect:

* `preInsert so nx` runs `nx t` *before* the handler `so t`. The side effect happens
  unconditionally, including when the handler later fails.
* `postInsert so nx` runs `nx t u` *after* the handler returns response `u`. The side effect
  can depend on the response and is skipped when the handler fails.

Their theory is parametric in a projection `proj : ∀ {γ}, n γ → m γ` that strips the
instrumentation and preserves monadic composition. `proj_simulateQ_preInsert` identifies the
projected instrumented execution with the base execution, so every observation of the base
(output measures, events, supports) transfers by rewriting with it.
`support_proj_simulateQ_preInsert` and `finSupport_proj_simulateQ_preInsert` record the support
forms, and `simulateQ_preInsert.induct` is the underlying induction principle; the `postInsert`
analogues are parallel. Query-bound transfer through these wrappers is in
`QueryTracking/QueryBound/Simulation.lean`.

Most of the wrappers in `QueryTracking/` (`withTraceBefore`, `withTrace`,
`withTraceAppendBefore`, `withTraceAppend`, `withCost`, `withCounting`, `withAddCost`,
`withUnitCost`, `withLogging`, `appendInputLog`) are built from these combinators. New
instrumentation should follow the same pattern when its shape is "for each query, run a
side effect and delegate". Wrappers whose control flow depends on external state
or on the answer the base handler would give (a cache hit, a seed fallback, a query budget)
need a custom `QueryImpl` and stay outside this hierarchy.

## Main definitions

* `QueryImpl.preInsert so nx`: on each query `t`, runs `nx t` and then answers with `so t`.
* `QueryImpl.postInsert so nx`: on each query `t`, answers with `so t` and then runs `nx t u` on
  the answer `u`.

## Main statements

* `QueryImpl.proj_simulateQ_preInsert`, `QueryImpl.proj_simulateQ_postInsert`: a projection that
  preserves `pure` and bind and removes the side effect of each query turns the instrumented run
  back into `simulateQ so oa`.
* `QueryImpl.simulateQ_preInsert.induct`, `QueryImpl.simulateQ_postInsert.induct`: induction on
  `oa` for statements about the projected instrumented run.
* `QueryImpl.simulateQ_preInsert_const_pure`, `QueryImpl.simulateQ_postInsert_const_pure`: a side
  effect that is constantly `pure x` gives the lift of `simulateQ so oa`.
-/

public section

open OracleSpec OracleComp Prod Sum

universe u v w

namespace QueryImpl


section insertPre

variable {m : Type u → Type v}
    {n : Type u → Type w} [Monad n] [MonadLiftT m n]
    {ι : Type*} {spec : OracleSpec ι} {α β γ : Type u}

/-- The handler that on each query `t` first runs `nx t` in `n`, discards its result, and then
answers with `so t` lifted into `n`. It is `PFunctor.Handler.preInsert` on the underlying
handler. -/
@[expose] def preInsert (so : QueryImpl spec m) (nx : spec.Domain → n α) :
    QueryImpl spec n :=
  ofHandler (so.toHandler.preInsert nx)

@[simp]
lemma preInsert_apply_seqRight (so : QueryImpl spec m) (nx : spec.Domain → n α)
    (t : spec.Domain) : so.preInsert nx t = nx t *> liftM (so t) :=
  PFunctor.Handler.preInsert_apply so.toHandler nx t

@[grind =]
lemma preInsert_apply [LawfulMonad n] (so : QueryImpl spec m) (nx : spec.Domain → n α)
    (t : spec.Domain) :
    so.preInsert nx t = (do let _ ← nx t; liftM (so t)) := by
  simp [preInsert, seqRight_eq, monad_norm]

/-- One-step characterisation of `simulateQ (preInsert so nx)` on a single query. -/
lemma simulateQ_preInsert_query [LawfulMonad n]
    (so : QueryImpl spec m) (nx : spec.Domain → n α)
    (t : spec.Domain) :
    simulateQ (so.preInsert nx) (query t) = (do let _ ← nx t; liftM (so t)) := by
  have h : simulateQ (so.preInsert nx) (query t) = so.preInsert nx t := by
    simp
  exact h.trans (preInsert_apply so nx t)

/-- Induction principle for `proj (simulateQ (so.preInsert nx) oa)` parametric in a
motive `OracleComp spec β → m β → Prop`. The recursion structure of
`proj_simulateQ_preInsert` is exposed as two cases mirroring `OracleComp.inductionOn`:
in `pure x` the projected term reduces to `pure x`, and in `query t >>= k` it reduces
to `so t >>= k'` for some continuation `k' u = proj (simulateQ (so.preInsert nx) (k u))`.
Tagged `@[elab_as_elim]` so it is usable as `induction oa using simulateQ_preInsert.induct`. -/
@[elab_as_elim]
lemma simulateQ_preInsert.induct [Monad m] [LawfulMonad n]
    (so : QueryImpl spec m) (nx : spec.Domain → n α)
    (proj : ∀ {γ : Type u}, n γ → m γ)
    (hproj_pure : ∀ {γ : Type u} (x : γ), proj (pure x : n γ) = pure x)
    (hproj_bind : ∀ {γ δ : Type u} (b : n γ) (f : γ → n δ),
        proj (b >>= f) = proj b >>= fun x => proj (f x))
    (hproj_apply : ∀ t, proj ((so.preInsert nx) t) = so t)
    {motive : OracleComp spec β → m β → Prop}
    (h_pure : ∀ (x : β), motive (pure x : OracleComp spec β) (pure x))
    (h_query_bind : ∀ (t : spec.Domain) (k : spec.Range t → OracleComp spec β)
        (k' : spec.Range t → m β),
        (∀ u, motive (k u) (k' u)) → motive (query t >>= k) (so t >>= k'))
    (oa : OracleComp spec β) :
    motive oa (proj (simulateQ (so.preInsert nx) oa)) := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      rw [simulateQ_pure, hproj_pure]
      exact h_pure x
  | query_bind t k ih =>
      rw [simulateQ_bind, simulateQ_spec_query, hproj_bind, hproj_apply]
      exact h_query_bind t k _ ih

/-- Generic strip lemma: given a monad-morphism-style projection `proj : ∀ {γ}, n γ → m γ`
that preserves `pure` and `bind` and discards the inserted side effect on each query,
simulating with `preInsert so nx` and projecting back recovers `simulateQ so`. The proof
is the canonical use of `simulateQ_preInsert.induct`: the parametric motive is instantiated
to the equality with `simulateQ so oa`, leaving trivial cases. -/
lemma proj_simulateQ_preInsert [Monad m] [LawfulMonad m] [LawfulMonad n]
    (so : QueryImpl spec m) (nx : spec.Domain → n α)
    (proj : ∀ {γ : Type u}, n γ → m γ)
    (hproj_pure : ∀ {γ : Type u} (x : γ), proj (pure x : n γ) = pure x)
    (hproj_bind : ∀ {γ δ : Type u} (b : n γ) (f : γ → n δ),
        proj (b >>= f) = proj b >>= fun x => proj (f x))
    (hproj_apply : ∀ t, proj ((so.preInsert nx) t) = so t)
    (oa : OracleComp spec β) :
    proj (simulateQ (so.preInsert nx) oa) = simulateQ so oa := by
  induction oa using simulateQ_preInsert.induct so nx proj hproj_pure hproj_bind hproj_apply with
  | h_pure x => rfl
  | h_query_bind t k k' ih =>
      simp only [simulateQ_bind, HasQuery.instOfMonadLift_query, simulateQ_spec_query]
      exact bind_congr ih

/-- When `nx` is constantly `pure x`, `preInsert so nx` is the lift of `so` and the
resulting simulation equals the lifted underlying simulation. Generic analogue of the
`run_simulateQ_withTraceBefore_const_one` no-op identity. -/
lemma simulateQ_preInsert_const_pure [Monad m]
    [LawfulMonad m] [LawfulMonad n] [LawfulMonadLiftT m n]
    (so : QueryImpl spec m) (x : α) (oa : OracleComp spec β) :
    simulateQ (so.preInsert (fun _ => (pure x : n α))) oa = liftM (simulateQ so oa) := by
  have h : so.preInsert (fun _ => (pure x : n α)) = so.liftTarget n := by
    ext t : 1; simp
  rw [h, simulateQ_liftTarget]

/-- The projected `preInsert` run has the same support as `simulateQ so oa`. -/
lemma support_proj_simulateQ_preInsert [Monad m]
    [LawfulMonad m] [LawfulMonad n] [MonadAttach m]
    (so : QueryImpl spec m) (nx : spec.Domain → n α)
    (proj : ∀ {γ : Type u}, n γ → m γ)
    (hproj_pure : ∀ {γ : Type u} (x : γ), proj (pure x : n γ) = pure x)
    (hproj_bind : ∀ {γ δ : Type u} (b : n γ) (f : γ → n δ),
        proj (b >>= f) = proj b >>= fun x => proj (f x))
    (hproj_apply : ∀ t, proj ((so.preInsert nx) t) = so t)
    (oa : OracleComp spec β) :
    support (proj (simulateQ (so.preInsert nx) oa)) = support (simulateQ so oa) := by
  rw [proj_simulateQ_preInsert so nx proj hproj_pure hproj_bind hproj_apply]

/-- The projected `preInsert` run has the same `finSupport` as `simulateQ so oa`. -/
lemma finSupport_proj_simulateQ_preInsert [Monad m]
    [LawfulMonad m] [LawfulMonad n] [MonadAttach m] [HasEvalFinset m] [DecidableEq β]
    (so : QueryImpl spec m) (nx : spec.Domain → n α)
    (proj : ∀ {γ : Type u}, n γ → m γ)
    (hproj_pure : ∀ {γ : Type u} (x : γ), proj (pure x : n γ) = pure x)
    (hproj_bind : ∀ {γ δ : Type u} (b : n γ) (f : γ → n δ),
        proj (b >>= f) = proj b >>= fun x => proj (f x))
    (hproj_apply : ∀ t, proj ((so.preInsert nx) t) = so t)
    (oa : OracleComp spec β) :
    finSupport (proj (simulateQ (so.preInsert nx) oa)) = finSupport (simulateQ so oa) := by
  rw [proj_simulateQ_preInsert so nx proj hproj_pure hproj_bind hproj_apply]

end insertPre

section insertPost

variable {m : Type u → Type v} {n : Type u → Type w} [Monad n] [MonadLiftT m n]
    {ι : Type*} {spec : OracleSpec ι}

/-- The handler that on each query `t` answers with `so t` lifted into `n`, then runs `nx t u` on
the answer `u`, discards its result, and returns `u`. It is `PFunctor.Handler.postInsert` on the
underlying handler. -/
@[expose] def postInsert (so : QueryImpl spec m) {α}
    (nx : (t : spec.Domain) → spec.Range t → n α) :
    QueryImpl spec n :=
  ofHandler (so.toHandler.postInsert nx)

variable {α β : Type u}

@[simp, grind =]
lemma postInsert_apply (so : QueryImpl spec m)
    (nx : (t : spec.Domain) → spec.Range t → n α) (t : spec.Domain) :
    so.postInsert nx t = (do let u ← liftM (so t); let _ ← nx t u; return u) := by
  exact PFunctor.Handler.postInsert_apply so.toHandler nx t

/-- One-step characterisation of `simulateQ (postInsert so nx)` on a single query. -/
lemma simulateQ_postInsert_query [LawfulMonad n]
    (so : QueryImpl spec m)
    (nx : (t : spec.Domain) → spec.Range t → n α) (t : spec.Domain) :
    simulateQ (so.postInsert nx) (query t) =
      (do let u ← liftM (so t); let _ ← nx t u; return u) := by
  simp

variable [Monad m]

/-- Induction principle for `proj (simulateQ (so.postInsert nx) oa)` parametric in a
motive `OracleComp spec β → m β → Prop`. The recursion structure of
`proj_simulateQ_postInsert` is exposed as two cases mirroring `OracleComp.inductionOn`:
in `pure x` the projected term reduces to `pure x`, and in `query t >>= k` it reduces
to `so t >>= k'` for some continuation `k' u = proj (simulateQ (so.postInsert nx) (k u))`.
Tagged `@[elab_as_elim]` so it is usable as `induction oa using simulateQ_postInsert.induct`. -/
@[elab_as_elim]
lemma simulateQ_postInsert.induct [LawfulMonad n]
    (so : QueryImpl spec m) (nx : (t : spec.Domain) → spec.Range t → n α)
    (proj : ∀ {γ : Type u}, n γ → m γ)
    (hproj_pure : ∀ {γ : Type u} (x : γ), proj (pure x : n γ) = pure x)
    (hproj_bind : ∀ {γ δ : Type u} (b : n γ) (f : γ → n δ),
        proj (b >>= f) = proj b >>= fun x => proj (f x))
    (hproj_apply : ∀ t, proj ((so.postInsert nx) t) = so t)
    {motive : OracleComp spec β → m β → Prop}
    (h_pure : ∀ (x : β), motive (pure x : OracleComp spec β) (pure x))
    (h_query_bind : ∀ (t : spec.Domain) (k : spec.Range t → OracleComp spec β)
        (k' : spec.Range t → m β),
        (∀ u, motive (k u) (k' u)) → motive (query t >>= k) (so t >>= k'))
    (oa : OracleComp spec β) :
    motive oa (proj (simulateQ (so.postInsert nx) oa)) := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      rw [simulateQ_pure, hproj_pure]
      exact h_pure x
  | query_bind t k ih =>
      rw [simulateQ_bind, simulateQ_spec_query, hproj_bind, hproj_apply]
      exact h_query_bind t k _ ih

/-- Generic strip lemma: given a monad-morphism-style projection `proj : ∀ {γ}, n γ → m γ`
that preserves `pure` and `bind` and discards the inserted side effect on each query,
simulating with `postInsert so nx` and projecting back recovers `simulateQ so`. The proof
is the canonical use of `simulateQ_postInsert.induct`: the parametric motive is instantiated
to the equality with `simulateQ so oa`, leaving trivial cases. -/
lemma proj_simulateQ_postInsert [LawfulMonad m] [LawfulMonad n]
    (so : QueryImpl spec m) (nx : (t : spec.Domain) → spec.Range t → n α)
    (proj : ∀ {γ : Type u}, n γ → m γ)
    (hproj_pure : ∀ {γ : Type u} (x : γ), proj (pure x : n γ) = pure x)
    (hproj_bind : ∀ {γ δ : Type u} (b : n γ) (f : γ → n δ),
        proj (b >>= f) = proj b >>= fun x => proj (f x))
    (hproj_apply : ∀ t, proj ((so.postInsert nx) t) = so t)
    (oa : OracleComp spec β) :
    proj (simulateQ (so.postInsert nx) oa) = simulateQ so oa := by
  induction oa using simulateQ_postInsert.induct so nx proj hproj_pure hproj_bind hproj_apply with
  | h_pure x => rfl
  | h_query_bind t k k' ih =>
      simp only [simulateQ_bind, HasQuery.instOfMonadLift_query, simulateQ_spec_query]
      exact bind_congr ih

/-- When `nx` is constantly `pure x`, `postInsert so nx` is the lift of `so` and the
resulting simulation equals the lifted underlying simulation. Generic analogue of the
`run_simulateQ_withTrace_const_one` no-op identity. -/
lemma simulateQ_postInsert_const_pure
    [LawfulMonad m] [LawfulMonad n] [LawfulMonadLiftT m n]
    (so : QueryImpl spec m) (x : α) (oa : OracleComp spec β) :
    simulateQ (so.postInsert (fun _ _ => (pure x : n α))) oa = liftM (simulateQ so oa) := by
  have h : so.postInsert (fun _ _ => (pure x : n α)) = so.liftTarget n := by ext t : 1; simp
  rw [h, simulateQ_liftTarget]

/-- The projected `postInsert` run has the same support as `simulateQ so oa`. -/
lemma support_proj_simulateQ_postInsert
    [LawfulMonad m] [LawfulMonad n] [MonadAttach m]
    (so : QueryImpl spec m) (nx : (t : spec.Domain) → spec.Range t → n α)
    (proj : ∀ {γ : Type u}, n γ → m γ)
    (hproj_pure : ∀ {γ : Type u} (x : γ), proj (pure x : n γ) = pure x)
    (hproj_bind : ∀ {γ δ : Type u} (b : n γ) (f : γ → n δ),
        proj (b >>= f) = proj b >>= fun x => proj (f x))
    (hproj_apply : ∀ t, proj ((so.postInsert nx) t) = so t)
    (oa : OracleComp spec β) :
    support (proj (simulateQ (so.postInsert nx) oa)) = support (simulateQ so oa) := by
  rw [proj_simulateQ_postInsert so nx proj hproj_pure hproj_bind hproj_apply]

/-- The projected `postInsert` run has the same `finSupport` as `simulateQ so oa`. -/
lemma finSupport_proj_simulateQ_postInsert
    [LawfulMonad m] [LawfulMonad n] [MonadAttach m] [HasEvalFinset m] [DecidableEq β]
    (so : QueryImpl spec m) (nx : (t : spec.Domain) → spec.Range t → n α)
    (proj : ∀ {γ : Type u}, n γ → m γ)
    (hproj_pure : ∀ {γ : Type u} (x : γ), proj (pure x : n γ) = pure x)
    (hproj_bind : ∀ {γ δ : Type u} (b : n γ) (f : γ → n δ),
        proj (b >>= f) = proj b >>= fun x => proj (f x))
    (hproj_apply : ∀ t, proj ((so.postInsert nx) t) = so t)
    (oa : OracleComp spec β) :
    finSupport (proj (simulateQ (so.postInsert nx) oa)) = finSupport (simulateQ so oa) := by
  rw [proj_simulateQ_postInsert so nx proj hproj_pure hproj_bind hproj_apply]

end insertPost

end QueryImpl
