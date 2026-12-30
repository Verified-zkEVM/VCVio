/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kobi Gurkan, Quang Dao, Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable
public import VCVio.OracleComp.QueryTracking.RandomOracle.LoggedRun

/-!
# Projections of fixed-table runs

A run of a program against a fixed table `g`, started from the cache `c`, answers every hash query
from the completed table `completeTable c g`. The final cache only records these answers. Forgetting
it leaves the output and the log of a run with no cache (`fst_map_fixedTableLoggedRun`), and
forgetting the log too leaves the program interpreted by the completed table
(`fst_fst_map_fixedTableLoggedRun`).

Together with `evalDist_simulateQ_romImpl_run'_eq_completeTable`, one sampled table then interprets
an entire adaptive execution, while uniform queries stay independent.
-/

public section

open OracleComp OracleSpec

namespace OracleComp

variable {D α β : Type} {R : D → Type} [DecidableEq D]

@[simp] theorem fixedTableLoggedRun_pure (a : α) (g : ∀ d, R d) (c : (ofFn R).QueryCache) :
    fixedTableLoggedRun (pure a) g c = pure ((a, []), c) := by
  simp [fixedTableLoggedRun]

/-- Post-processing the result of a program changes only the output of its fixed-table run. -/
@[simp] theorem fixedTableLoggedRun_map (f : α → β)
    (p : OracleComp (unifSpec + ofFn R) α) (g : ∀ d, R d) (c : (ofFn R).QueryCache) :
    fixedTableLoggedRun (f <$> p) g c =
      (fun z => ((f z.1.1, z.1.2), z.2)) <$> fixedTableLoggedRun p g c := by
  rw [map_eq_pure_bind, fixedTableLoggedRun_bind, map_eq_pure_bind]
  simp

/-- A private draw at the head of a fixed-table run is drawn, and leaves the log and cache alone. -/
@[simp] theorem fixedTableLoggedRun_uniformQuery_bind (n : ℕ)
    (k : Fin (n + 1) → OracleComp (unifSpec + ofFn R) α) (g : ∀ d, R d)
    (c : (ofFn R).QueryCache) :
    fixedTableLoggedRun (liftM ((unifSpec + ofFn R).query (.inl n)) >>= k) g c =
      (liftM (unifSpec.query n) : ProbComp _) >>= fun u => fixedTableLoggedRun (k u) g c := by
  rw [fixedTableLoggedRun_bind, fixedTableLoggedRun_uniformQuery, bind_map_left]
  exact bind_congr fun u => id_map _

/-- A hash query against a fixed table is answered by the completed table. The log records the
answer, and the cache stores it. -/
theorem fixedTableLoggedRun_hashQuery_eq_pure (d : D) (g : ∀ d, R d) (c : (ofFn R).QueryCache) :
    fixedTableLoggedRun (liftM ((unifSpec + ofFn R).query (.inr d)) :
        OracleComp (unifSpec + ofFn R) (R d)) g c =
      pure ((completeTable c g d, [⟨d, completeTable c g d⟩]),
        c.cacheQuery d (completeTable c g d)) := by
  rw [fixedTableLoggedRun_hashQuery]
  cases hc : c d with
  | none =>
    simp only [QueryImpl.withCaching_run_none _ hc, completeTable, hc]
    rfl
  | some x =>
    have h : c.cacheQuery d x = c := QueryCache.ext fun i => by
      by_cases h : i = d
      · subst h; simp [hc]
      · simp [h]
    simp [completeTable, hc, h]

/-- A hash query at the head of a fixed-table run is answered by the completed table, and its
request is the first entry of the log. -/
@[simp] theorem fixedTableLoggedRun_hashQuery_bind (d : D)
    (k : R d → OracleComp (unifSpec + ofFn R) α) (g : ∀ d, R d) (c : (ofFn R).QueryCache) :
    fixedTableLoggedRun (liftM ((unifSpec + ofFn R).query (.inr d)) >>= k) g c =
      (fun z => ((z.1.1, ⟨d, completeTable c g d⟩ :: z.1.2), z.2)) <$>
        fixedTableLoggedRun (k (completeTable c g d)) g
          (c.cacheQuery d (completeTable c g d)) := by
  rw [fixedTableLoggedRun_bind, fixedTableLoggedRun_hashQuery_eq_pure]
  rfl

/-- Forgetting the final cache of a fixed-table run leaves the output and the ordered log of the
run that reads the completed table directly. -/
theorem fst_map_fixedTableLoggedRun (p : OracleComp (unifSpec + ofFn R) α) (g : ∀ d, R d)
    (c : (ofFn R).QueryCache) :
    Prod.fst <$> fixedTableLoggedRun p g c =
      (simulateQ (unifSpec.passthrough +
        ((QueryImpl.ofFn (completeTable c g)).liftTarget ProbComp).withLogging) p).run := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure a => simp
  | query_bind t k ih =>
    rw [simulateQ_bind, WriterT.run_bind', simulateQ_spec_query]
    cases t with
    | inl n =>
      rw [fixedTableLoggedRun_uniformQuery_bind, map_bind]
      simp only [ih]
      exact (bind_congr fun _ => (id_map _).symm).trans (bind_map_left ..).symm
    | inr d =>
      have h := congrArg (Prod.map id (⟨d, completeTable c g d⟩ :: ·) <$> ·)
        (ih (completeTable c g d) (c.cacheQuery d (completeTable c g d)))
      simp only [completeTable_cacheQuery_value, Functor.map_map] at h
      rw [fixedTableLoggedRun_hashQuery_bind, Functor.map_map]
      refine h.trans ?_
      simp [QueryImpl.passthrough_add]
      rfl

/-- Forgetting the final cache and the log of a fixed-table run leaves the program interpreted by
the completed table. -/
theorem fst_fst_map_fixedTableLoggedRun (p : OracleComp (unifSpec + ofFn R) α) (g : ∀ d, R d)
    (c : (ofFn R).QueryCache) :
    (fun z => z.1.1) <$> fixedTableLoggedRun p g c =
      simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (completeTable c g))) p := by
  rw [← Functor.map_map Prod.fst Prod.fst, fst_map_fixedTableLoggedRun]
  exact QueryImpl.fst_map_run_passthrough_add_withLogging ..

end OracleComp
