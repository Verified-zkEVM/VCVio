/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core

/-!
# Caching a fixed query trace

A deterministic run extends an agreeing lazy-oracle cache by its logged answers.
The resulting value and cache occur in the support of the lazy-oracle run.
-/

public section

open OracleComp OracleSpec

namespace OracleComp

variable {ι α : Type} {spec : OracleSpec ι}

open Classical in
/-- Extend a cache with the fixed table answers along a deterministic run. -/
noncomputable def cacheOfFixedTrace (table : QueryImpl spec Id) (p : OracleComp spec α)
    (cache : spec.QueryCache) : spec.QueryCache :=
  QueryCache.ofFn fun input =>
    if ∃ e ∈ (simulateQ table.withLogging p).run.run.2, e.1 = input then
      some (table input).run
    else cache input

/-- A logged deterministic query prepends its entry to the continuation log. -/
theorem run_withLogging_query_bind (table : QueryImpl spec Id) (input : spec.Domain)
    (next : spec.Range input → OracleComp spec α) :
    (simulateQ table.withLogging (query (spec := spec) input >>= next)).run.run =
      (fun z => (z.1, ⟨input, (table input).run⟩ :: z.2))
        ((simulateQ table.withLogging (next (table input).run)).run.run) := by
  simp

/-- The trace cache stores the fixed answer at every logged input. -/
theorem cacheOfFixedTrace_apply_of_mem (table : QueryImpl spec Id) (p : OracleComp spec α)
    (cache : spec.QueryCache) {input : spec.Domain}
    (logged : ∃ e ∈ (simulateQ table.withLogging p).run.run.2, e.1 = input) :
    cacheOfFixedTrace table p cache input = some (table input).run := by
  classical
  rw [cacheOfFixedTrace, QueryCache.ofFn_apply, ite_eq_left logged]

/-- Outside the logged inputs, the trace cache returns the initial entry. -/
theorem cacheOfFixedTrace_apply_of_not_mem (table : QueryImpl spec Id) (p : OracleComp spec α)
    (cache : spec.QueryCache) {input : spec.Domain}
    (notLogged : ¬ ∃ e ∈ (simulateQ table.withLogging p).run.run.2, e.1 = input) :
    cacheOfFixedTrace table p cache input = cache input := by
  classical
  rw [cacheOfFixedTrace, QueryCache.ofFn_apply, ite_eq_right notLogged]

variable [DecidableEq ι]

private theorem cacheOfFixedTrace_query_bind (table : QueryImpl spec Id) (input : spec.Domain)
    (next : spec.Range input → OracleComp spec α) (cache : spec.QueryCache) :
    cacheOfFixedTrace table (query (spec := spec) input >>= next) cache =
      cacheOfFixedTrace table (next (table input).run)
        (cache.cacheQuery input (table input).run) := by
  classical
  apply QueryCache.ext
  intro key
  simp only [cacheOfFixedTrace, QueryCache.ofFn_apply, run_withLogging_query_bind, List.mem_cons]
  by_cases k : key = input
  · subst key
    split_ifs <;> simp_all
  · simp [k, Ne.symm k, QueryCache.cacheQuery_of_ne]

/-- A deterministic run under a table agreeing with the initial cache is a possible
lazy-oracle outcome, with the initial cache extended by its actual trace. -/
theorem mem_support_cacheOfFixedTrace [∀ t : spec.Domain, SampleableType (spec.Range t)]
    (p : OracleComp spec α) (table : QueryImpl spec Id)
    (initial : spec.QueryCache) (agree : initial.AgreesWithFn table) :
    ((simulateQ table.withLogging p).run.run.1, cacheOfFixedTrace table p initial) ∈
      support ((simulateQ spec.randomOracle p).run initial) := by
  classical
  induction p using OracleComp.inductionOn generalizing initial with
  | pure value =>
    have hfinal : cacheOfFixedTrace table (pure value) initial = initial := by
      apply QueryCache.ext
      intro input
      simp [cacheOfFixedTrace]
    simp [hfinal]
  | query_bind input next ih =>
    change ((simulateQ table.withLogging (query (spec := spec) input >>= next)).run.run.1,
        cacheOfFixedTrace table (query (spec := spec) input >>= next) initial) ∈ _
    simp only [run_withLogging_query_bind, cacheOfFixedTrace_query_bind]
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff]
    let answer := (table input).run
    let cache := initial.cacheQuery input answer
    refine ⟨(answer, cache), ?_, ?_⟩
    · rw [randomOracle.run_eq]
      cases h : initial input with
      | none =>
        rw [mem_support_bind_iff]
        exact ⟨answer, by simp [support_uniformSample], by simp [cache]⟩
      | some value =>
        have hanswer : answer = value := agree h
        have hcache : cache = initial := by
          apply QueryCache.ext
          intro t
          by_cases ht : t = input
          · subst t
            simp [cache, h, hanswer]
          · simp [cache, ht]
        simp [hcache, hanswer]
    · refine ih answer cache ?_
      intro key value h
      by_cases hi : key = input
      · subst key
        exact Option.some.inj ((QueryCache.cacheQuery_self initial input answer).symm.trans h)
      · exact agree (by simpa [cache, hi] using h)

end OracleComp
