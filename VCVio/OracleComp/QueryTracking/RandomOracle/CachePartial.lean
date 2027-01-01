/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.OracleComp.QueryTracking.QueryLogCheck
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation

/-!
# Reading a lazy random-oracle run off its cache

The cache that a run of `so.withCaching` leaves behind is a partial answer function. For the lazy
random oracle `OracleSpec.randomOracle` it is the part of the random table sampled during the run.
This file reads a cache as the partial handler `OracleSpec.QueryCache.toPartialImpl`, of type
`QueryImpl spec Option`, which answers a cached query from the cache and fails on an uncached one.
Simulating a computation through it returns `some a` exactly when every query the computation
makes, along the path fixed by the cached answers, is cached, and then `a` is the output those
answers determine.

This links a probabilistic cached run to a deterministic reading of its cache. The final cache of
a run extends the initial one and, read as a partial handler, returns the run's own output. A
successful reading gives the same output from every larger cache and under every total answer
function that agrees with the cache. A handler that answers cached queries from the cache, without
changing its state, runs a computation that the cache settles as `pure` of its output.

Read off a cache, `recheck log` accepts exactly when `agreesWith` accepts. So an accepted
`recheck` run through a caching oracle, such as the lazily sampled random oracle, leaves a final
cache that agrees with the log.

The last part concerns the random oracle model handler `OracleSpec.romImpl`, which forwards
uniform-sampling queries and answers the other queries with the lazy random oracle. A run of it
adds to the cache only the inputs that the program queries.

## Main definitions

* `OracleSpec.QueryCache.toPartialImpl`: a cache read as a partial handler in `Option`.

## Main statements

* `QueryImpl.le_snd_of_mem_support_run_simulateQ_withCaching`: the final cache of a cached run
  extends the initial one.
* `QueryImpl.simulateQ_toPartialImpl_snd_of_mem_support_run_simulateQ_withCaching`: the final
  cache of a cached run, read as a partial handler, returns the run's output.
* `OracleSpec.QueryCache.simulateQ_toPartialImpl_mono`: a successful reading gives the same
  output from every larger cache.
* `OracleSpec.QueryCache.evalWithAnswerFn_eq_of_agreesWithFn`: a successful reading gives the
  output of the computation under every total answer function that agrees with the cache.
* `QueryImpl.run_simulateQ_eq_pure_of_toPartialImpl_frame`: a stateful handler that answers each
  cached query from the cache without changing its state runs a computation that the cache settles
  as `pure` of its output, at the same state.
* `QueryImpl.run_simulateQ_withCaching_eq_pure_of_toPartialImpl`: the case of `so.withCaching`,
  for every base handler `so`.
* `OracleComp.simulateQ_toPartialImpl_of_mem_support_run_simulateQ`: the replay for the run of any
  stateful handler, read on any cache from a chosen set at the final state, when these sets shrink
  along each step and every cache in the set after a step stores that step's answer.
* `OracleSpec.QueryLog.simulateQ_toPartialImpl_recheck_eq_some_true_iff`: read off a cache,
  `recheck log` accepts exactly when `agreesWith` accepts.
* `OracleSpec.QueryLog.agreesWith_snd_of_mem_support_run_simulateQ_withCaching_recheck`: an
  accepted `recheck` run through `so.withCaching` leaves a final cache that agrees with the log.
* `OracleComp.le_snd_of_mem_support_run_unifFwdImpl_add_withCaching`: the cache of a run that
  also forwards uniform-sampling queries through `unifFwdImpl` only grows.
* `OracleComp.forall_isSome_of_mem_support_run_simulateQ_romImpl`: if every query of a program
  satisfies `P`, a run of `romImpl` from a cache whose inputs all satisfy `P` ends with such a
  cache.
* `OracleComp.snd_apply_eq_of_mem_support_run_romImpl`: a program that never queries `target`
  leaves the cache entry at `target` unchanged.
* `OracleComp.simulateQ_toPartialImpl_snd_fst_of_mem_support_run_romImpl`: for a program over the
  summand `spec₁` of `spec₁ + spec₂`, the `spec₁` part of the final cache of a `romImpl` run
  returns the run's output.
* `OracleComp.snd_apply_inl_eq_none_of_mem_support_run_romImpl`: such a program leaves unset
  every `spec₁` entry that was unset at the start and that it never queries.
-/

public section

open OracleComp OracleSpec

universe u v

namespace OracleSpec.QueryCache

variable {ι : Type u} {spec : OracleSpec ι} {α : Type u}

/-- A cache read as a partial oracle: a cached query is answered from the cache and an uncached
one fails. -/
@[expose] def toPartialImpl (cache : spec.QueryCache) : QueryImpl spec Option := ⟨cache.toFn⟩

@[simp] lemma toPartialImpl_apply (cache : spec.QueryCache) (t : spec.Domain) :
    cache.toPartialImpl t = cache t := rfl

/-- A partial reading that succeeds still succeeds, with the same value, from any larger
cache. -/
theorem simulateQ_toPartialImpl_mono {c c' : spec.QueryCache} (h : c ≤ c')
    (oa : OracleComp spec α) {a : α} (ha : simulateQ c.toPartialImpl oa = some a) :
    simulateQ c'.toPartialImpl oa = some a := by
  induction oa using OracleComp.inductionOn with
  | pure x => exact ha
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query] at ha ⊢
    obtain ⟨u, hu, ha⟩ := Option.bind_eq_some_iff.mp ha
    rw [toPartialImpl_apply, h hu]
    exact ih u ha

/-- A successful partial reading determines the value of every total answer function agreeing
with the cache. -/
theorem evalWithAnswerFn_eq_of_agreesWithFn {cache : spec.QueryCache} {f : QueryImpl spec Id}
    (hf : cache.AgreesWithFn f) (oa : OracleComp spec α) {a : α}
    (ha : simulateQ cache.toPartialImpl oa = some a) : evalWithAnswerFn f oa = a := by
  induction oa using OracleComp.inductionOn with
  | pure x => exact Option.some.inj ha
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query] at ha
    obtain ⟨u, hu, ha⟩ := Option.bind_eq_some_iff.mp ha
    unfold evalWithAnswerFn at ih ⊢
    rw [simulateQ_bind, simulateQ_spec_query, hf hu]
    exact ih u ha

end OracleSpec.QueryCache

namespace QueryImpl

/-- If `impl` answers every query cached in `cache` from the cache at state `s` and leaves `s`
unchanged, then a computation that `cache` settles at `a` runs from `s` as `pure (a, s)`. Only
the queries the computation reaches need to be cached. -/
theorem run_simulateQ_eq_pure_of_toPartialImpl_frame
    {ι : Type u} {spec : OracleSpec ι} {m : Type u → Type v}
    [Monad m] [LawfulMonad m] {σ α : Type u}
    (impl : QueryImpl spec (StateT σ m)) (cache : spec.QueryCache) (s : σ)
    (oa : OracleComp spec α) {a : α}
    (hframe : ∀ (t : spec.Domain) (answer : spec.Range t), cache t = some answer →
      (impl t).run s = pure (answer, s))
    (ha : simulateQ cache.toPartialImpl oa = some a) :
    (simulateQ impl oa).run s = pure (a, s) := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    have hx : x = a := Option.some.inj ha
    simp [hx]
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query] at ha
    obtain ⟨answer, hanswer, ha⟩ := Option.bind_eq_some_iff.mp ha
    -- The cached answer frames the same state before the reached continuation.
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      hframe t answer hanswer, pure_bind]
    exact ih answer ha

section Replay

variable {ι : Type u} [DecidableEq ι] {spec : OracleSpec ι} {m : Type u → Type v}
  [Monad m] [LawfulMonad m] {α : Type u}

/-- A successful partial reading makes a cached execution deterministic and leaves its cache
unchanged, regardless of the underlying answer sampler. -/
theorem run_simulateQ_withCaching_eq_pure_of_toPartialImpl (so : QueryImpl spec m)
    (oa : OracleComp spec α) {cache : spec.QueryCache} {a : α}
    (ha : simulateQ cache.toPartialImpl oa = some a) :
    (simulateQ so.withCaching oa).run cache = pure (a, cache) :=
  run_simulateQ_eq_pure_of_toPartialImpl_frame so.withCaching cache cache oa
    (fun _ _ h => withCaching_run_some so h) ha

end Replay

variable {ι : Type u} [DecidableEq ι] {spec : OracleSpec ι} {m : Type u → Type v} [Monad m]
  [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m] {α : Type u}

/-- The final cache of a cached run extends the initial one. -/
theorem le_snd_of_mem_support_run_simulateQ_withCaching (so : QueryImpl spec m)
    (oa : OracleComp spec α) {cache : spec.QueryCache} {z : α × spec.QueryCache}
    (hz : z ∈ support ((simulateQ so.withCaching oa).run cache)) : cache ≤ z.2 :=
  simulateQ_run_preserves_inv_of_query _ (cache ≤ ·)
    (fun t c h _ hy => h.trans (withCaching_cache_le so t c _ hy)) oa cache le_rfl z hz

/-- The final cache of a cached run, read as a partial oracle, replays the run's output. -/
theorem simulateQ_toPartialImpl_snd_of_mem_support_run_simulateQ_withCaching (so : QueryImpl spec m)
    (oa : OracleComp spec α) {cache : spec.QueryCache} {z : α × spec.QueryCache}
    (hz : z ∈ support ((simulateQ so.withCaching oa).run cache)) :
    simulateQ z.2.toPartialImpl oa = some z.1 := by
  induction oa using OracleComp.inductionOn generalizing cache with
  | pure x =>
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    exact hz ▸ rfl
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨⟨u, c₁⟩, h₁, h₂⟩ := hz
    rw [simulateQ_bind, simulateQ_spec_query, QueryCache.toPartialImpl_apply,
      le_snd_of_mem_support_run_simulateQ_withCaching so (k u) h₂
        (withCaching_run_caches so t cache _ h₁)]
    exact ih u h₂

end QueryImpl

namespace OracleComp

/-- Replay for a run of any stateful handler `so`. Fix a set of caches `A s` for each state `s`,
such that every step of `so` from `s` to `s'` with answer `u` at `t` has `A s' ⊆ A s` and every
cache in `A s'` stores `u` at `t`. Then every cache in `A` at the final state of a run of `oa`,
read as a partial handler, returns the run's output. -/
theorem simulateQ_toPartialImpl_of_mem_support_run_simulateQ {ι σ : Type} {spec : OracleSpec ι}
    (so : QueryImpl spec (StateT σ ProbComp)) (A : σ → Set spec.QueryCache)
    (hstep : ∀ t s z, z ∈ support ((so t).run s) → ∀ c ∈ A z.2, c ∈ A s ∧ c t = some z.1)
    {α : Type} (oa : OracleComp spec α) {s : σ} {z : α × σ}
    (hz : z ∈ support ((simulateQ so oa).run s)) {c : spec.QueryCache} (hc : c ∈ A z.2) :
    simulateQ c.toPartialImpl oa = some z.1 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x =>
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    exact hz ▸ rfl
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨z₁, h₁, h₂⟩ := hz
    have hA : A z.2 ⊆ A z₁.2 := simulateQ_run_preservesInv so (A · ⊆ A z₁.2)
      (fun _ _ h _ hz c hc ↦ h (hstep _ _ _ hz c hc).1) (k z₁.1) z₁.2 subset_rfl z h₂
    rw [simulateQ_bind, simulateQ_spec_query, QueryCache.toPartialImpl_apply,
      (hstep t s z₁ h₁ c (hA hc)).2]
    exact ih z₁.1 h₂

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec ι} {α : Type}

/-- Running a computation that draws private randomness through `unifFwdImpl` and answers `spec`
through a cached oracle only extends the cache. -/
theorem le_snd_of_mem_support_run_unifFwdImpl_add_withCaching (so : QueryImpl spec ProbComp)
    (oa : OracleComp (unifSpec + spec) α) {cache : spec.QueryCache}
    {z : α × spec.QueryCache}
    (hz : z ∈ support ((simulateQ (unifFwdImpl spec + so.withCaching) oa).run cache)) :
    cache ≤ z.2 :=
  simulateQ_run_preservesInv _ (cache ≤ ·)
    (QueryImpl.PreservesInv.add
      (fun t s hs _ hz => unifFwdImpl.snd_eq_of_mem_support_run t s hz ▸ hs)
      (QueryImpl.PreservesInv.withCaching_le so cache))
    oa cache le_rfl z hz

section Provenance

variable [∀ t, SampleableType (spec.Range t)]

/-- One step of `OracleSpec.romImpl` at a query that satisfies `P` (every uniform-sampling query
counts as satisfying it) preserves the property that every cached input satisfies `P`. -/
theorem forall_isSome_of_mem_support_run_romImpl {P : ι → Prop}
    {t : (unifSpec + spec).Domain} (ht : Sum.elim (fun _ => True) P t) {c : spec.QueryCache}
    (hc : ∀ q, (c q).isSome → P q) {z : (unifSpec + spec).Range t × spec.QueryCache}
    (hz : z ∈ support ((spec.romImpl t).run c)) : ∀ q, (z.2 q).isSome → P q := by
  rcases t with n | t
  · rw [unifFwdImpl.snd_eq_of_mem_support_run n c hz]
    exact hc
  · intro q hq
    rcases (QueryImpl.withCaching_run_isSome_apply_iff _ hz q).1 hq with h | rfl
    exacts [hc q h, ht]

/-- **A run of the lazy random oracle caches only what the program queries.** If every query of
`oa` satisfies `P`, a run of `oa` from a cache whose points satisfy `P` ends in such a cache. -/
theorem forall_isSome_of_mem_support_run_simulateQ_romImpl {P : ι → Prop}
    {oa : OracleComp (unifSpec + spec) α} (h : AllQueriesSatisfy oa (Sum.elim (fun _ => True) P))
    {c : spec.QueryCache} (hc : ∀ q, (c q).isSome → P q) {z : α × spec.QueryCache}
    (hz : z ∈ support ((simulateQ spec.romImpl oa).run c)) : ∀ q, (z.2 q).isSome → P q :=
  h.holds_of_mem_support_run_simulateQ (fun c => ∀ q, (c q).isSome → P q)
    (fun _ ht _ hc _ hz => forall_isSome_of_mem_support_run_romImpl ht hc hz) hc hz

end Provenance

/-- A program that avoids one random-oracle input leaves its cache entry unchanged, including
when private sampling and repeated queries at other inputs are interleaved. -/
theorem snd_apply_eq_of_mem_support_run_romImpl [∀ t, SampleableType (spec.Range t)]
    (target : ι) {oa : OracleComp (unifSpec + spec) α}
    (havoid : AllQueriesSatisfy oa (Sum.elim (fun _ => True) (· ≠ target)))
    {cache : spec.QueryCache} {z : α × spec.QueryCache}
    (hz : z ∈ support ((simulateQ spec.romImpl oa).run cache)) :
    z.2 target = cache target := by
  apply havoid.holds_of_mem_support_run_simulateQ (fun c => c target = cache target) ?_ rfl hz
  rintro (n | t) ht c hc result hresult
  · rw [unifFwdImpl.snd_eq_of_mem_support_run n c hresult]
    exact hc
  · rw [QueryImpl.withCaching_run_eq_cacheQuery uniformSampleImpl hresult,
      QueryCache.cacheQuery_of_ne _ _ ht.symm]
    exact hc

section Sum

variable {ι₁ ι₂ : Type} [DecidableEq ι₁] [DecidableEq ι₂] {spec₁ : OracleSpec ι₁}
  {spec₂ : OracleSpec ι₂} [∀ t, SampleableType ((spec₁ + spec₂).Range t)]

/-- The final cache of a random-oracle run over `spec₁ + spec₂`, restricted to `spec₁`, replays a
`spec₁`-only program issued through its query capability. -/
theorem simulateQ_toPartialImpl_snd_fst_of_mem_support_run_romImpl (oa : OracleComp spec₁ α)
    {cache : (spec₁ + spec₂).QueryCache} {z : α × (spec₁ + spec₂).QueryCache}
    (hz : z ∈ support ((simulateQ (spec₁ + spec₂).romImpl (simulateQ (HasQuery.toQueryImpl
      (spec := spec₁) (m := OracleComp (unifSpec + (spec₁ + spec₂)))) oa)).run cache)) :
    simulateQ z.2.fst.toPartialImpl oa = some z.1 := by
  rw [← QueryImpl.simulateQ_compose] at hz
  refine simulateQ_toPartialImpl_of_mem_support_run_simulateQ _ (fun s => Set.Ici s.fst)
    (fun t s w hw c hc => ?_) oa hz Set.self_mem_Ici
  rw [QueryImpl.compose_apply, show (HasQuery.toQueryImpl (spec := spec₁)
      (m := OracleComp (unifSpec + (spec₁ + spec₂))) t) =
      liftM ((unifSpec + (spec₁ + spec₂)).query (.inr (.inl t))) from rfl,
    simulateQ_spec_query] at hw
  exact ⟨(QueryCache.fst_mono (QueryImpl.withCaching_cache_le _ _ _ _ hw)).trans hc,
    hc (QueryImpl.withCaching_run_caches _ (Sum.inl t) _ _ hw)⟩

/-- A `spec₁`-only program that makes no query satisfying `K`, issued through its query capability
and run in the random oracle model over `spec₁ + spec₂` from a cache with no `spec₁` entry at a
query satisfying `K`, ends with a cache that has no such entry either. -/
theorem snd_apply_inl_eq_none_of_mem_support_run_romImpl {K : ι₁ → Prop}
    (oa : OracleComp spec₁ α) (hoa : oa.AllQueriesSatisfy fun t => ¬K t)
    {cache : (spec₁ + spec₂).QueryCache} (hc : ∀ t, K t → cache (.inl t) = none)
    {z : α × (spec₁ + spec₂).QueryCache}
    (hz : z ∈ support ((simulateQ (spec₁ + spec₂).romImpl (simulateQ (HasQuery.toQueryImpl
      (spec := spec₁) (m := OracleComp (unifSpec + (spec₁ + spec₂)))) oa)).run cache)) :
    ∀ t, K t → z.2 (.inl t) = none := by
  intro t ht
  refine (snd_apply_eq_of_mem_support_run_romImpl (.inl t) (hoa.simulateQ fun q hq => ?_)
    hz).trans (hc t ht)
  change AllQueriesSatisfy (liftM ((unifSpec + (spec₁ + spec₂)).query (.inr (.inl q)))) _
  simpa using fun h : q = t => hq (h ▸ ht)

end Sum

end OracleComp

namespace OracleSpec.QueryLog

section Recheck

variable {ι : Type u} {spec : OracleSpec.{u, 0} ι} [∀ t, DecidableEq (spec.Range t)]

private theorem simulateQ_toPartialImpl_foldlM_recheckStep_eq_some_true_iff
    (cache : QueryCache spec) (log : QueryLog spec) (acc : Bool) :
    simulateQ cache.toPartialImpl (log.foldlM recheckStep acc) = some true ↔
      acc = true ∧ agreesWith cache log = true := by
  induction log generalizing acc with
  | nil => simp [agreesWith]
  | cons p log ih =>
    rw [List.foldlM_cons, simulateQ_bind]
    cases h : cache p.1 with
    | none => simp [recheckStep, h, agreesWith]
    | some u =>
      simp only [recheckStep, simulateQ_bind, simulateQ_spec_query,
        QueryCache.toPartialImpl_apply, h, simulateQ_pure]
      simp [ih, agreesWith, h, and_assoc]

/-- Read off a cache as a partial oracle, `recheck log` accepts exactly when `agreesWith` accepts:
every logged query is cached with its logged answer. -/
theorem simulateQ_toPartialImpl_recheck_eq_some_true_iff (cache : QueryCache spec)
    (log : QueryLog spec) :
    simulateQ cache.toPartialImpl (recheck log) = some true ↔ agreesWith cache log = true := by
  rw [recheck, simulateQ_toPartialImpl_foldlM_recheckStep_eq_some_true_iff]
  exact and_iff_right rfl

/-- An accepted `recheck log` run through the caching oracle `so.withCaching`, for instance the
lazily sampled random oracle, leaves a final cache that agrees with the log. -/
theorem agreesWith_snd_of_mem_support_run_simulateQ_withCaching_recheck {ι₀ : Type}
    [DecidableEq ι₀] {spec₀ : OracleSpec.{0, 0} ι₀} [∀ t, DecidableEq (spec₀.Range t)]
    {m : Type → Type v} [Monad m] [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]
    (so : QueryImpl spec₀ m) {log : QueryLog spec₀} {cache : QueryCache spec₀}
    {z : Bool × QueryCache spec₀}
    (hz : z ∈ support ((simulateQ so.withCaching (recheck log)).run cache)) (htrue : z.1 = true) :
    agreesWith z.2 log = true :=
  (simulateQ_toPartialImpl_recheck_eq_some_true_iff z.2 log).1
    ((QueryImpl.simulateQ_toPartialImpl_snd_of_mem_support_run_simulateQ_withCaching so _ hz).trans
      (congrArg some htrue))

end Recheck

end OracleSpec.QueryLog
