/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.SimSemantics.StateT.PreservesInv
public import VCVio.OracleComp.QueryTracking.RandomOracle.CachePartial

/-!
# Cache Growth and Programming for the Forwarded Random Oracle

Facts about the random oracle model handler `hashSpec.romImpl`, which forwards uniform sampling
and answers `hashSpec` with a lazy random oracle:

* `OracleComp.le_snd_of_mem_support_run_unifFwdImpl_add_withCaching` (`CachePartial.lean`): a run
  only extends its cache.
* `roSim.isCached_of_mem_support_run_withLogging`: along a logged run, the cache gains an answer
  at `t` exactly when the transcript queries `t`.
* `roSim.prEvent_run_uncached_le_run_cacheQuery`: programming an answer at an uncached input is
  invisible to a run until the run queries that input.

Together they justify replacing a random-oracle answer at a hidden input by an independent
sample, up to the event that the input is queried.
-/

public section

open OracleComp OracleSpec

namespace roSim

variable {ι : Type} [DecidableEq ι] {hashSpec : OracleSpec.{0, 0} ι}
  [∀ t, SampleableType (hashSpec.Range t)]

/-- A run of the forwarded lazy random oracle only extends its cache. -/
@[deprecated OracleComp.le_snd_of_mem_support_run_unifFwdImpl_add_withCaching +typeChanged
  (since := "2026-09-29")]
theorem le_of_mem_support_run {α : Type} (oa : OracleComp (unifSpec + hashSpec) α)
    (s : hashSpec.QueryCache) :
    ∀ z ∈ support ((simulateQ hashSpec.romImpl oa).run s), s ≤ z.2 :=
  fun _ hz => OracleComp.le_snd_of_mem_support_run_unifFwdImpl_add_withCaching
    uniformSampleImpl oa hz

/-- One query of the forwarded lazy random oracle gains a cached answer at `t` exactly when it
queries `t`. -/
theorem isCached_of_mem_support_run_apply {q : ℕ ⊕ ι} {s s' : hashSpec.QueryCache}
    {u : (unifSpec + hashSpec).Range q}
    (h : (u, s') ∈ support ((hashSpec.romImpl q).run s)) (t : ι) :
    s'.isCached t = (s.isCached t || decide (q = Sum.inr t)) := by
  cases q with
  | inl n =>
    rw [run_apply_inl, support_map] at h
    obtain ⟨_, _, h⟩ := h
    simp [← (Prod.mk.inj h).2]
  | inr x =>
    rw [OracleSpec.romImpl_apply_inr, randomOracle.run_eq] at h
    cases hsx : s x with
    | some v =>
      rw [hsx, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
      obtain rfl | hxt := eq_or_ne x t <;> simp [QueryCache.isCached, *]
    | none =>
      rw [hsx, mem_support_bind_iff] at h
      obtain ⟨v, _, h⟩ := h
      rw [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
      obtain rfl | hxt := eq_or_ne x t
      · simp [h.2]
      · simp [h.2, hxt, QueryCache.isCached_cacheQuery_of_ne _ _ hxt.symm]

/-- Along a logged run of the forwarded lazy random oracle, the cache gains an answer at `t`
exactly when the transcript queries `t`. -/
theorem isCached_of_mem_support_run_withLogging {α : Type}
    (oa : OracleComp (unifSpec + hashSpec) α) (t : ι) :
    ∀ s : hashSpec.QueryCache,
      ∀ z ∈ support (((simulateQ hashSpec.romImpl.withLogging oa).run).run s),
        z.2.isCached t = (s.isCached t || z.1.2.wasQueried (Sum.inr t)) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s z hz
    simp only [simulateQ_pure, WriterT.run_pure', StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    simp
  | query_bind q k ih =>
    intro s z hz
    rw [QueryImpl.run_run_simulateQ_withLogging_bind, mem_support_bind_iff] at hz
    obtain ⟨p, hp, hz⟩ := hz
    rw [mem_support_bind_iff] at hz
    obtain ⟨z', hz', hz⟩ := hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    obtain ⟨hlog, hstep⟩ :=
      QueryImpl.mem_support_run_simulateQ_withLogging_query_stateT _ q s hp
    rw [ih p.1.1 p.2 z' hz', isCached_of_mem_support_run_apply hstep t,
      QueryLog.wasQueried_append, hlog, Bool.or_assoc]
    congr 2
    obtain rfl | hq := eq_or_ne q (Sum.inr t)
    · simp
    · simp [hq, QueryLog.wasQueried_cons_of_ne hq]

/-- Programming an answer `u` at an uncached input `t` is invisible to a run of the forwarded
lazy random oracle until the run queries `t`: an event of the unprogrammed run that leaves `t`
uncached is at most as likely as the same event in the programmed run. -/
theorem prEvent_run_uncached_le_run_cacheQuery {α : Type}
    (oa : OracleComp (unifSpec + hashSpec) α) (t : ι) (u : hashSpec.Range t) (E : α → Prop) :
    ∀ s : hashSpec.QueryCache,
      Pr{let z ← (simulateQ hashSpec.romImpl oa).run s}[E z.1 ∧ z.2 t = none] ≤
        Pr{let z ← (simulateQ hashSpec.romImpl oa).run (s.cacheQuery t u)}[E z.1] := by
  -- From a cache that answers `t`, the run never ends with `t` uncached.
  have hzero {β : Type} (oa : OracleComp (unifSpec + hashSpec) β) (F : β → Prop)
      {s : hashSpec.QueryCache} {v} (hs : s t = some v) :
      Pr{let z ← (simulateQ hashSpec.romImpl oa).run s}[F z.1 ∧ z.2 t = none] = 0 :=
    prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => by
      simp [le_snd_of_mem_support_run_unifFwdImpl_add_withCaching uniformSampleImpl oa hz hs] at h
  intro s
  rcases hs : s t with _ | v
  swap
  · exact (hzero oa E hs).trans_le bot_le
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => by_cases hE : E a <;> simp [hE, hs]
  | query_bind q k ih =>
    simp only [run_simulateQ_query_bind]
    rcases q with n | x
    · simp only [run_apply_inl, bind_map_left, map_bind]
      exact OracleComp.prEvent_bind_mono_of_support _ _ _ fun v _ => ih v s hs
    · simp only [QueryImpl.add_apply_inr, randomOracle.run_eq]
      rcases eq_or_ne x t with rfl | hxt
      · simp only [hs, bind_assoc, pure_bind]
        exact (prEvent_bind_le_of_forall_le _ _ _ fun v =>
          (hzero (k v) E (QueryCache.cacheQuery_self s x v)).le).trans bot_le
      · rw [QueryCache.cacheQuery_of_ne _ _ hxt]
        rcases hsx : s x with _ | v
        · simp only [bind_assoc, pure_bind, map_bind]
          refine OracleComp.prEvent_bind_mono_of_support _ _ _ fun v _ => ?_
          rw [QueryCache.cacheQuery_comm s hxt.symm u v]
          exact ih v _ (by rwa [QueryCache.cacheQuery_of_ne _ _ hxt.symm])
        · simpa only [pure_bind] using ih v s hs

end roSim
