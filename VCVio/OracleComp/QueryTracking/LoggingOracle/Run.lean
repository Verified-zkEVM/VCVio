/-
Copyright (c) 2026 0xalpharush. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 0xalpharush, Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core

/-!
# Equations for runs against a logged oracle

`OracleComp.runWithLoggedOracle impl oa` runs a program `oa` over `spec + spec'` in a monad `m`: the
queries to `spec` pass through, `impl` answers the queries to `spec'`, and the run returns the
output with the log of the `spec'` queries. This file gives its equations on `pure`, `bind`, `map`,
single queries and lifted computations of `spec`, for a lawful monad `m`. The equations on lifted
computations also need the lift from `OracleComp spec` to `m` to be lawful. The signing and tagging
oracles of the chosen-message games are instances.

## Main statements

* `OracleComp.runWithLoggedOracle_bind`: the log of `oa >>= ob` is the log of `oa` followed by the
  log of the continuation.
* `OracleComp.runWithLoggedOracle_liftM`: a lifted computation of `spec` runs unchanged and logs
  nothing.
* `OracleComp.runWithLoggedOracle_query_inr_bind`: a query to `spec'` is answered by `impl`, and it
  heads the log.
* `OracleComp.mem_support_of_mem_log_runWithLoggedOracle`: every answer in a possible log is a
  possible answer of `impl` to the logged query.
-/

public section

universe u v w

open OracleSpec

namespace OracleComp

variable {ι : Type w} {κ : Type u} {spec : OracleSpec.{w, u} ι} {spec' : OracleSpec.{u, u} κ}
  {m : Type u → Type v} [Monad m] [MonadLiftT (OracleComp spec) m]
  (impl : QueryImpl spec' m) {α β : Type u}

/-- A program that makes no query returns an empty log. -/
@[simp] theorem runWithLoggedOracle_pure (a : α) :
    runWithLoggedOracle (spec := spec) impl (pure a) = pure (a, []) := rfl

variable [LawfulMonad m]

/-- The log of `oa >>= ob` is the log of `oa` followed by the log of the continuation. -/
theorem runWithLoggedOracle_bind (oa : OracleComp (spec + spec') α)
    (ob : α → OracleComp (spec + spec') β) :
    runWithLoggedOracle impl (oa >>= ob) =
      runWithLoggedOracle impl oa >>= fun z =>
        Prod.map id (z.2 ++ ·) <$> runWithLoggedOracle impl (ob z.1) := by
  simp only [runWithLoggedOracle_def, simulateQ_bind, WriterT.run_bind']

/-- Mapping the output of a program leaves its log unchanged. -/
theorem runWithLoggedOracle_map (f : α → β) (oa : OracleComp (spec + spec') α) :
    runWithLoggedOracle impl (f <$> oa) = Prod.map f id <$> runWithLoggedOracle impl oa := by
  simp only [runWithLoggedOracle_def, simulateQ_map, WriterT.run_map]
  rfl

/-- A query to `spec` passes through and logs nothing. -/
theorem runWithLoggedOracle_query_inl (t : ι) :
    runWithLoggedOracle (spec := spec) (α := no_index ((spec + spec').Range (.inl t))) impl
        (liftM ((spec + spec').query (.inl t))) =
      (·, []) <$> (liftM (liftM (spec.query t) : OracleComp spec (spec.Range t)) : m _) := by
  simp only [runWithLoggedOracle_def, simulateQ_spec_query, QueryImpl.passthrough_add]
  rfl

/-- A query to `spec'` is answered by `impl`, and the log is the query with its answer. -/
theorem runWithLoggedOracle_query_inr (t : κ) :
    runWithLoggedOracle (spec := spec) (α := no_index ((spec + spec').Range (.inr t))) impl
        (liftM ((spec + spec').query (.inr t))) =
      (fun u => (u, [⟨t, u⟩])) <$> impl t := by
  simp [runWithLoggedOracle_def, QueryImpl.withLogging_apply]

/-- A query to `spec'` followed by a program: `impl` answers it, and the query with its answer
heads the log of the program. -/
theorem runWithLoggedOracle_query_inr_bind (t : κ)
    (ob : spec'.Range t → OracleComp (spec + spec') α) :
    runWithLoggedOracle impl (liftM ((spec + spec').query (.inr t)) >>= ob) =
      impl t >>= fun u => Prod.map id (⟨t, u⟩ :: ·) <$> runWithLoggedOracle impl (ob u) := by
  rw [runWithLoggedOracle_bind, runWithLoggedOracle_query_inr, bind_map_left]
  rfl

/-- A computation of `spec`, lifted into `spec + spec'`, runs unchanged and logs nothing.
`QueryImpl.run_simulateQ_passthrough_add_liftM` is the version for any logging handler over
`OracleComp spec`. -/
theorem runWithLoggedOracle_liftM [LawfulMonadLiftT (OracleComp spec) m] (oa : OracleComp spec α) :
    runWithLoggedOracle impl (liftM oa : OracleComp (spec + spec') α) =
      (·, []) <$> (liftM oa : m α) := by
  rw [runWithLoggedOracle_def, QueryImpl.passthrough_add, QueryImpl.simulateQ_add_liftM_left]
  exact (writerT_run_simulateQ_liftTarget ((QueryImpl.id' spec).liftTarget m) oa).trans (by simp)

/-- A lifted computation of `spec` followed by a program: the computation runs unchanged, and only
the queries of the program are logged. -/
theorem runWithLoggedOracle_liftM_bind [LawfulMonadLiftT (OracleComp spec) m]
    (oa : OracleComp spec α) (ob : α → OracleComp (spec + spec') β) :
    runWithLoggedOracle impl ((liftM oa : OracleComp (spec + spec') α) >>= ob) =
      (liftM oa : m α) >>= fun a => runWithLoggedOracle impl (ob a) := by
  rw [runWithLoggedOracle_bind, runWithLoggedOracle_liftM, bind_map_left]
  exact bind_congr fun _ => id_map _

/-- Every answer in a possible log is a possible answer of `impl` to the logged query. -/
theorem mem_support_of_mem_log_runWithLoggedOracle [MonadAttach m] [ExactMonadAttach m]
    (oa : OracleComp (spec + spec') α) {z : α × QueryLog spec'}
    (hz : z ∈ support (runWithLoggedOracle impl oa)) {e : (t : κ) × spec'.Range t}
    (he : e ∈ z.2) : e.2 ∈ support (impl e.1) := by
  induction oa using OracleComp.inductionOn generalizing z with
  | pure a =>
    rw [runWithLoggedOracle_pure, mem_support_pure_iff] at hz
    simp [hz] at he
  | query_bind t k ih =>
    rw [runWithLoggedOracle_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨z', hz', rfl⟩ := (support_map _ _).subset hz
    rcases List.mem_append.1 he with he | he
    · cases t with
      | inl t =>
        rw [runWithLoggedOracle_query_inl, support_map] at hy
        obtain ⟨u, -, rfl⟩ := hy
        cases he
      | inr t =>
        rw [runWithLoggedOracle_query_inr, support_map] at hy
        obtain ⟨u, hu, rfl⟩ := hy
        cases List.mem_singleton.1 he
        exact hu
    · exact ih _ hz' he

end OracleComp
