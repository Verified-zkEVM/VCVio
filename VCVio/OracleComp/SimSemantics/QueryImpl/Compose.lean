/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module

public import VCVio.OracleComp.SimSemantics.SimulateQ

/-!
# Composition of oracle implementations

This file defines the composite `so' ∘ₛ so` of two handlers. The inner handler
`so : QueryImpl spec (OracleComp spec')` answers each query to `spec` with a computation that
queries the oracles of `spec'`, and the outer handler `so' : QueryImpl spec' m` answers those
queries in `m`. The composite answers each query `t` with `simulateQ so' (so t)`. Running a
computation under the composite is the same as running it under `so` and then running the result
under `so'` (`QueryImpl.simulateQ_compose`). Proofs use this to turn a two-stage simulation into
a simulation with one handler.

Composition keeps the effects of the target monad `m` and needs no probabilistic interpretation.

## Main definitions

* `QueryImpl.compose so' so`, written `so' ∘ₛ so`: answers each query `t` by running `so t`
  under `so'`.

## Main statements

* `QueryImpl.simulateQ_compose`: `simulateQ (so' ∘ₛ so) oa = simulateQ so' (simulateQ so oa)`.
* `QueryImpl.simulateQ_simulateQ_eq_of_apply`: if running each `so t` under `so'` gives
  `impl t`, then running `simulateQ so oa` under `so'` gives `simulateQ impl oa`.
* `QueryImpl.compose_id'`: composing with the forwarding handler `QueryImpl.id'` changes nothing.

## Implementation notes

`QueryImpl.simulateQ_compose` is the naturality of the free-monad fold
(`PFunctor.FreeM.liftM_natural`) along the monad morphism `simulateQ' so'`.
-/

public section

open OracleSpec OracleComp

universe u v

namespace QueryImpl

section compose

variable {m : Type u → Type v} [Monad m]
    {ι ι' : Type*} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    {α β γ : Type u}

/-- Compose a handler `so` of `spec` that answers with queries to `spec'` and a handler `so'` of
`spec'` in `m`: the result answers each query `t` to `spec` with `simulateQ so' (so t)`. -/
@[expose, simps]
def compose (so' : QueryImpl spec' m) (so : QueryImpl spec (OracleComp spec')) :
    QueryImpl spec m where
  toFun t := simulateQ so' (so t)

/-- `so' ∘ₛ so` is `QueryImpl.compose so' so`: answer each query with the `spec'`-program from
`so`, then run that program under `so'`. -/
infixl : 65 " ∘ₛ " => QueryImpl.compose

@[simp]
lemma apply_compose (so' : QueryImpl spec' m) (so : QueryImpl spec (OracleComp spec'))
    (t : spec.Domain) : (so' ∘ₛ so) t = simulateQ so' (so t) := rfl

@[simp]
lemma simulateQ_compose [LawfulMonad m] (so' : QueryImpl spec' m)
    (so : QueryImpl spec (OracleComp spec'))
    (oa : OracleComp spec α) : simulateQ (so' ∘ₛ so) oa = simulateQ so' (simulateQ so oa) := by
  exact (PFunctor.FreeM.liftM_natural so (simulateQ' so') oa).symm

/-- If `so'` runs each program `so t` as `impl` answers the query `t`, then running a program
rewritten by `so` through `so'` is running the program through `impl`. -/
lemma simulateQ_simulateQ_eq_of_apply [LawfulMonad m] {so' : QueryImpl spec' m}
    {so : QueryImpl spec (OracleComp spec')} {impl : QueryImpl spec m}
    (h : ∀ t, simulateQ so' (so t) = impl t) (oa : OracleComp spec α) :
    simulateQ so' (simulateQ so oa) = simulateQ impl oa := by
  rw [← simulateQ_compose]
  exact congrArg (simulateQ · oa) (QueryImpl.ext h)

/-- `simulateQ_simulateQ_eq_of_apply` for the handler with answer function `f`. Unification reads
`f` off the hypothesis, so `simulateQ_simulateQ_eq_mk_of_apply (fun _ => rfl) oa` states the
composite handler itself. -/
lemma simulateQ_simulateQ_eq_mk_of_apply [LawfulMonad m] {so' : QueryImpl spec' m}
    {so : QueryImpl spec (OracleComp spec')} {f : (t : spec.Domain) → m (spec.Range t)}
    (h : ∀ t, simulateQ so' (so t) = f t) (oa : OracleComp spec α) :
    simulateQ so' (simulateQ so oa) = simulateQ (QueryImpl.mk f) oa :=
  simulateQ_simulateQ_eq_of_apply h oa

/-- Composing a handler with the forwarding handler `QueryImpl.id' spec` gives the handler. -/
@[simp]
lemma compose_id' [LawfulMonad m] (so : QueryImpl spec m) :
    so ∘ₛ QueryImpl.id' spec = so := by ext x; simp

end compose

end QueryImpl
