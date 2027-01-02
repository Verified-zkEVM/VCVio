/-
Copyright (c) 2026 Aleksei Voskresenskii. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.ObservationBatch
public import VCVio.OracleComp.QueryTracking.RandomOracle.SharedRouting
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.OracleComp.EvalDist.Measure
import VCVio.OracleComp.EvalDist.Sum
import VCVio.OracleComp.QueryTracking.CachingLoggingOracle

/-!
# Conditional bounded observations and lens transport

This file extends `Observation.lean` in two directions.

First, after observing a partial cache `c` supported on a finite key set `s_c` (for instance,
after a public prefix transcript `z₁`), any continuation that reads at most `r` new keys outside
`c` (`ReadsAtMostNew`) depends only on `s_c` together with those at most `r` keys. When two
random tables agree on restrictions of size `q` (`AgreeOnRestrictions q μ ν`) and
`s_c.card + r ≤ q`, their joint and conditional laws after `c` coincide. For randomized prefixes,
each transcript probability factors as a table-independent coin weight times the indicator of
agreement with the newly observed log entries (`exists_prEvent_fixedTableLoggedRun_eq_ite`).

Second, for any dependent lens `l : PFunctor.Lens (ofFn R).toPFunctor (ofFn R').toPFunctor`,
translating a program with `sumLens l` preserves `ReadsAtMost q` even when `l.toFunA` is not
injective, and pulling back table distributions along `pullbackTable l` preserves
`AgreeOnRestrictions q`.
-/

public section

open OracleSpec
open scoped ENNReal

namespace OracleComp

variable {D D' α β : Type} {R : D → Type} {R' : D' → Type}

/-! ## Cache agreement and remaining budgets -/

/-- A complete table agrees with every answer recorded in `c`. -/
@[expose] def MatchesCache (c : (ofFn R).QueryCache) (f : (d : D) → R d) : Prop :=
  ∀ d v, c d = some v → f d = v

/-- The set of keys populated in `c` is exactly the finite set `s`. -/
@[expose] def HasCacheSupport (c : (ofFn R).QueryCache) (s : Finset D) : Prop :=
  ∀ d, (c d).isSome ↔ d ∈ s

/-- The empty cache has empty support. -/
theorem hasCacheSupport_empty : HasCacheSupport (∅ : (ofFn R).QueryCache) ∅ := by
  intro d
  simp

/-- Every table matches the empty cache. -/
@[simp] theorem matchesCache_empty (f : (d : D) → R d) :
    MatchesCache (∅ : (ofFn R).QueryCache) f := by
  intro d v h
  simp at h

/-- Caching a value at `d` adds `d` to the cache support. -/
theorem HasCacheSupport.cacheQuery [DecidableEq D] {c : (ofFn R).QueryCache} {s : Finset D}
    (hc : HasCacheSupport c s) (d : D) (v : R d) :
    HasCacheSupport (c.cacheQuery d v) (insert d s) := by
  intro i
  by_cases hi : i = d
  · subst hi; simp
  · simp [hi, hc i]

/-- A table matches `c.cacheQuery d v` exactly when it matches `c` off `d` and equals `v` at `d`. -/
theorem matchesCache_cacheQuery_of_none [DecidableEq D] {c : (ofFn R).QueryCache}
    {f : (d : D) → R d} {d : D} {v : R d} (hd : c d = none) :
    MatchesCache (c.cacheQuery d v) f ↔ MatchesCache c f ∧ f d = v := by
  constructor
  · intro h
    refine ⟨fun i w hi => h i w ?_, h d v (by simp)⟩
    have hne : i ≠ d := fun he => by subst he; simp [hd] at hi
    simpa [hne] using hi
  · rintro ⟨h, hf⟩ i w hi
    by_cases hne : i = d
    · subst hne
      simp only [QueryCache.cacheQuery_self, Option.some.injEq] at hi
      exact hi ▸ hf
    · exact h i w (by simpa [hne] using hi)

/-- `fixedTableLoggedRun` depends on the fallback table only through `completeTable c g`. -/
theorem fixedTableLoggedRun_congr_of_completeTable [DecidableEq D]
    {p : OracleComp (unifSpec + ofFn R) α} {g₁ g₂ : (d : D) → R d}
    {c : (ofFn R).QueryCache} (h : completeTable c g₁ = completeTable c g₂) :
    fixedTableLoggedRun p g₁ c = fixedTableLoggedRun p g₂ c := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure a => simp
  | query_bind t k ih =>
    cases t with
    | inl n =>
      rw [fixedTableLoggedRun_uniformQuery_bind, fixedTableLoggedRun_uniformQuery_bind]
      exact bind_congr fun u => ih u h
    | inr d =>
      rw [fixedTableLoggedRun_hashQuery_bind, fixedTableLoggedRun_hashQuery_bind]
      have hd : completeTable c g₁ d = completeTable c g₂ d := congrFun h d
      rw [hd]
      congr 1
      refine ih _ ?_
      funext i
      by_cases hi : i = d
      · subst hi; simp [completeTable]
      · simpa [completeTable, hi] using congrFun h i

/-- Entries already populated in `c` remain unchanged in the final cache of a fixed-table run. -/
private theorem cache_preserved_of_mem_support_fixedTableLoggedRun [DecidableEq D]
    (p : OracleComp (unifSpec + ofFn R) α) (g : (d : D) → R d) (c : (ofFn R).QueryCache)
    {z : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache}
    (hz : z ∈ support (fixedTableLoggedRun p g c))
    {i : D} {v : R i} (hi : c i = some v) :
    z.2 i = some v := by
  induction p using OracleComp.inductionOn generalizing c z with
  | pure _ =>
    rw [fixedTableLoggedRun_pure, mem_support_pure_iff] at hz
    exact hz ▸ hi
  | query_bind t k ih =>
    cases t with
    | inl _ =>
      rw [fixedTableLoggedRun_uniformQuery_bind, mem_support_bind_iff] at hz
      obtain ⟨u, -, hu⟩ := hz
      exact ih u c hu hi
    | inr d =>
      rw [fixedTableLoggedRun_hashQuery_bind, support_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      refine ih (completeTable c g d) (c.cacheQuery d (completeTable c g d)) (z := y) hy ?_
      by_cases hid : i = d
      · subst hid
        simp [completeTable, hi]
      · simpa [hid] using hi

/-- Every logged entry of a fixed-table run from `c` matches the final cache. -/
private theorem cache_eq_some_of_mem_log_fixedTableLoggedRun [DecidableEq D]
    (p : OracleComp (unifSpec + ofFn R) α) (g : (d : D) → R d) (c : (ofFn R).QueryCache)
    {z : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache}
    (hz : z ∈ support (fixedTableLoggedRun p g c))
    {e : (d : D) × R d} (he : e ∈ z.1.2) :
    z.2 e.1 = some e.2 := by
  induction p using OracleComp.inductionOn generalizing c z with
  | pure _ =>
    rw [fixedTableLoggedRun_pure, mem_support_pure_iff] at hz
    subst hz
    simp at he
  | query_bind t k ih =>
    cases t with
    | inl _ =>
      rw [fixedTableLoggedRun_uniformQuery_bind, mem_support_bind_iff] at hz
      obtain ⟨u, -, hu⟩ := hz
      exact ih u c hu he
    | inr d =>
      rw [fixedTableLoggedRun_hashQuery_bind, support_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      rcases List.mem_cons.1 he with rfl | hrest
      · exact cache_preserved_of_mem_support_fixedTableLoggedRun _ g _ hy (by simp)
      · exact ih (completeTable c g d) (c.cacheQuery d (completeTable c g d)) (z := y) hy hrest

/-- Every logged entry of a fixed-table run from `c` agrees with `completeTable c g`. -/
private theorem snd_eq_completeTable_of_mem_log_fixedTableLoggedRun [DecidableEq D]
    (p : OracleComp (unifSpec + ofFn R) α) (g : (d : D) → R d) (c : (ofFn R).QueryCache)
    {z : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache}
    (hz : z ∈ support (fixedTableLoggedRun p g c))
    {e : (d : D) × R d} (he : e ∈ z.1.2) :
    e.2 = completeTable c g e.1 := by
  induction p using OracleComp.inductionOn generalizing c z with
  | pure _ =>
    rw [fixedTableLoggedRun_pure, mem_support_pure_iff] at hz
    subst hz
    simp at he
  | query_bind t k ih =>
    cases t with
    | inl _ =>
      rw [fixedTableLoggedRun_uniformQuery_bind, mem_support_bind_iff] at hz
      obtain ⟨u, -, hu⟩ := hz
      exact ih u c hu he
    | inr d =>
      rw [fixedTableLoggedRun_hashQuery_bind, support_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      rcases List.mem_cons.1 he with rfl | hrest
      · rfl
      · simpa only [completeTable_cacheQuery_value] using
          ih (completeTable c g d) (c.cacheQuery d (completeTable c g d)) hy hrest

/-- Any final cache produced by a fixed-table logged run from `c` has finite support `s ∪ keys`. -/
theorem HasCacheSupport.of_mem_support_fixedTableLoggedRun [DecidableEq D]
    {c : (ofFn R).QueryCache} {s : Finset D} (hc : HasCacheSupport c s)
    (p : OracleComp (unifSpec + ofFn R) α) (g : (d : D) → R d)
    {z : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache}
    (hz : z ∈ support (fixedTableLoggedRun p g c)) :
    HasCacheSupport z.2 (s ∪ freshKeysOfLog z.1.2) := by
  intro d
  constructor
  · intro hd
    have hne := Option.isSome_iff_ne_none.1 hd
    rcases cache_ne_none_or_mem_freshKeysOfLog_of_mem_support_fixedTableLoggedRun g p c hz d hne
      with hcd | hmem
    · exact Finset.mem_union_left _ ((hc d).1 (Option.isSome_iff_ne_none.2 hcd))
    · exact Finset.mem_union_right _ hmem
  · intro hd
    rcases Finset.mem_union.1 hd with hs | hlog
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((hc d).2 hs)
      rw [cache_preserved_of_mem_support_fixedTableLoggedRun p g c hz hv]
      rfl
    · obtain ⟨e, he, hed⟩ := (mem_freshKeysOfLog z.1.2 d).1 hlog
      have hce := cache_eq_some_of_mem_log_fixedTableLoggedRun p g c hz he
      rw [← hed, hce]
      rfl

/-- A program reads at most `r` distinct keys missing from `c` on every supported fixed-table run
started from `c`. -/
@[expose] def ReadsAtMostNew [DecidableEq D] (r : ℕ) (c : (ofFn R).QueryCache)
    (p : OracleComp (unifSpec + ofFn R) α) : Prop :=
  ∀ g, ∀ z ∈ support (fixedTableLoggedRun p g c), (newQueryKeys c z.1.2).card ≤ r

/-- A global budget `ReadsAtMost r p` implies the same remaining budget from any initial cache. -/
theorem ReadsAtMost.toReadsAtMostNew [DecidableEq D] {r : ℕ}
    {p : OracleComp (unifSpec + ofFn R) α} (hp : ReadsAtMost r p) (c : (ofFn R).QueryCache) :
    ReadsAtMostNew r c p := by
  intro g z hz
  exact (Finset.card_filter_le _ _).trans (hp.of_cache g c z hz)

namespace ReadsAtMostNew

variable [DecidableEq D] {c : (ofFn R).QueryCache} {p : OracleComp (unifSpec + ofFn R) α}
  {r n : ℕ}

theorem mono (hp : ReadsAtMostNew n c p) (h : n ≤ r) : ReadsAtMostNew r c p :=
  fun g z hz => (hp g z hz).trans h

protected theorem pure (a : α) :
    ReadsAtMostNew 0 c (pure a : OracleComp (unifSpec + ofFn R) α) := by
  intro g z hz
  rw [fixedTableLoggedRun_pure, mem_support_pure_iff] at hz
  simp [hz, newQueryKeys]

theorem map (hp : ReadsAtMostNew r c p) (f : α → β) : ReadsAtMostNew r c (f <$> p) := by
  intro g z hz
  rw [fixedTableLoggedRun_map, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact hp g y hy

theorem uniformQuery (m : ℕ) :
    ReadsAtMostNew 0 c
      (liftM ((unifSpec + ofFn R).query (.inl m)) : OracleComp (unifSpec + ofFn R) _) := by
  intro g z hz
  rw [fixedTableLoggedRun_uniformQuery, support_map] at hz
  obtain ⟨u, -, rfl⟩ := hz
  simp [newQueryKeys]

theorem hashQuery_of_some {d : D} {v : R d} (hd : c d = some v) :
    ReadsAtMostNew 0 c
      (liftM ((unifSpec + ofFn R).query (.inr d)) : OracleComp (unifSpec + ofFn R) (R d)) := by
  intro g z hz
  rw [fixedTableLoggedRun_hashQuery_eq_pure, mem_support_pure_iff] at hz
  subst hz
  simp [newQueryKeys, hd]

theorem hashQuery_of_none {d : D} (_hd : c d = none) :
    ReadsAtMostNew 1 c
      (liftM ((unifSpec + ofFn R).query (.inr d)) : OracleComp (unifSpec + ofFn R) (R d)) := by
  intro g z hz
  rw [fixedTableLoggedRun_hashQuery_eq_pure, mem_support_pure_iff] at hz
  subst hz
  have hsub : newQueryKeys c [⟨d, completeTable c g d⟩] ⊆ {d} := by
    intro i hi
    simp only [mem_newQueryKeys, freshKeysOfLog_cons, freshKeysOfLog_nil,
      Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_singleton] at hi ⊢
    exact hi.1
  exact (Finset.card_le_card hsub).trans (by simp)

end ReadsAtMostNew

/-! ## Coin-weighted transcript factorization -/

/-- A table matches every entry of `log` at keys absent from the initial cache `c`. -/
@[expose] def MatchesNewLog (c : (ofFn R).QueryCache) (log : QueryLog (ofFn R))
    (f : (d : D) → R d) : Prop :=
  ∀ e ∈ log, c e.1 = none → f e.1 = e.2

/-- Every transcript probability of a randomized logged run from cache `c` factors as a
table-independent coin weight times the indicator of matching the newly queried log entries. -/
theorem exists_prEvent_fixedTableLoggedRun_eq_ite [DecidableEq D]
    (p : OracleComp (unifSpec + ofFn R) α) (c : (ofFn R).QueryCache)
    (z : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache) :
    ∃ w : ℝ≥0∞, ∀ f : (d : D) → R d,
      Pr{let x ← fixedTableLoggedRun p f c}[x = z] =
        @ite ℝ≥0∞ (MatchesNewLog c z.1.2 f) (Classical.propDecidable _) w 0 := by
  classical
  induction p using OracleComp.inductionOn generalizing c z with
  | pure a =>
    by_cases hz : ((a, ([] : QueryLog (ofFn R))), c) = z
    · subst hz
      exact ⟨1, fun f => by simp [MatchesNewLog]⟩
    · exact ⟨0, fun f => by simp [hz]⟩
  | query_bind t k ih =>
    cases t with
    | inl n =>
      choose w hw using fun u => ih u c z
      refine ⟨∑ u : Fin (n + 1), (n + 1 : ℝ≥0∞)⁻¹ * w u, fun f => ?_⟩
      rw [fixedTableLoggedRun_uniformQuery_bind, prEvent_bind_eq_sum_fintype]
      have hterm (u : Fin (n + 1)) :
          Pr{let x ← (liftM (unifSpec.query n) : ProbComp (Fin (n + 1)))}[x = u] *
            Pr{let x ← fixedTableLoggedRun (k u) f c}[x = z] =
          (n + 1 : ℝ≥0∞)⁻¹ * if MatchesNewLog c z.1.2 f then w u else 0 := by
        rw [hw u f]
        congr 1
        have hu : Pr{let x ← ($ᵗ (Fin (n + 1)) : ProbComp (Fin (n + 1)))}[x = u] =
            (n + 1 : ℝ≥0∞)⁻¹ := by
          simpa [Nat.card_eq_fintype_card] using
            (SampleableType.prEvent_uniformSample_eq_singleton_natCard u)
        exact hu
      simp_rw [hterm]
      by_cases hm : MatchesNewLog c z.1.2 f
      · simp [hm]
      · simp [hm]
    | inr d =>
      rcases z with ⟨⟨a, log⟩, c'⟩
      cases log with
      | nil =>
        refine ⟨0, fun f => ?_⟩
        rw [fixedTableLoggedRun_hashQuery_bind, prEvent_map]
        simp
      | cons e rest =>
        by_cases hed : e.1 = d
        · rcases e with ⟨d', v⟩
          dsimp only at hed
          subst hed
          cases hd : c d' with
          | some u =>
            by_cases hvu : v = u
            · subst hvu
              obtain ⟨w, hw⟩ := ih v c ((a, rest), c')
              refine ⟨w, fun f => ?_⟩
              rw [fixedTableLoggedRun_hashQuery_bind, prEvent_map]
              have hct : completeTable c f d' = v := by simp [completeTable, hd]
              have hcc : c.cacheQuery d' v = c := QueryCache.ext fun i => by
                by_cases hi : i = d'
                · subst hi; simp [hd]
                · simp [hi]
              have hm : MatchesNewLog c (⟨d', v⟩ :: rest) f ↔ MatchesNewLog c rest f := by
                simp [MatchesNewLog, hd]
              have hpred : (fun x : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache =>
                  ((x.1.1, ⟨d', v⟩ :: x.1.2), x.2) = ((a, ⟨d', v⟩ :: rest), c')) =
                  (fun x => x = ((a, rest), c')) := by
                funext ⟨⟨a', log'⟩, c''⟩
                simp [Prod.mk.injEq]
              rw [hct, hcc, hpred, hw f]
              simp [hm]
            · refine ⟨0, fun f => ?_⟩
              rw [fixedTableLoggedRun_hashQuery_bind, prEvent_map]
              have hct : completeTable c f d' = u := by simp [completeTable, hd]
              simp [hct, Ne.symm hvu]
          | none =>
            by_cases hcons : ∀ e' ∈ rest, ∀ he' : e'.1 = d', he' ▸ e'.2 = v
            · obtain ⟨w, hw⟩ := ih v (c.cacheQuery d' v) ((a, rest), c')
              refine ⟨w, fun f => ?_⟩
              rw [fixedTableLoggedRun_hashQuery_bind, prEvent_map]
              have hct : completeTable c f d' = f d' := by simp [completeTable, hd]
              by_cases hf : f d' = v
              · have hlog : MatchesNewLog c (⟨d', v⟩ :: rest) f ↔
                    MatchesNewLog (c.cacheQuery d' v) rest f := by
                  constructor
                  · intro h e' he' hne
                    have hnd : e'.1 ≠ d' := fun he => by subst he; simp at hne
                    exact h e' (List.mem_cons_of_mem _ he') (by simpa [hnd] using hne)
                  · intro h e' he' hne
                    rcases List.mem_cons.1 he' with rfl | hrest
                    · exact hf
                    · by_cases hnd : e'.1 = d'
                      · rcases e' with ⟨i, y⟩
                        dsimp only at hnd
                        subst hnd
                        have hyv : y = v := hcons ⟨i, y⟩ hrest rfl
                        exact hyv ▸ hf
                      · exact h e' hrest (by simpa [hnd] using hne)
                have hpred : (fun x : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache =>
                    ((x.1.1, ⟨d', v⟩ :: x.1.2), x.2) = ((a, ⟨d', v⟩ :: rest), c')) =
                    (fun x => x = ((a, rest), c')) := by
                  funext ⟨⟨a', log'⟩, c''⟩
                  simp [Prod.mk.injEq]
                rw [hct, hf, hpred, hw f]
                simp [hlog]
              · have hnm : ¬ MatchesNewLog c (⟨d', v⟩ :: rest) f := fun h =>
                  hf (h ⟨d', v⟩ (List.mem_cons_self ..) hd)
                simp [hct, hf, hnm]
            · refine ⟨0, fun f => ?_⟩
              rw [fixedTableLoggedRun_hashQuery_bind, prEvent_map]
              have hct : completeTable c f d' = f d' := by simp [completeTable, hd]
              push Not at hcons
              obtain ⟨⟨i, y⟩, hmem, hid, hyn⟩ := hcons
              dsimp only at hid hyn
              subst hid
              by_cases hf : f i = v
              · simp only [hct, hf]
                have hzero : Pr{let x ← fixedTableLoggedRun (k v) f (c.cacheQuery i v)}[
                    ((x.1.1, ⟨i, v⟩ :: x.1.2), x.2) = ((a, ⟨i, v⟩ :: rest), c')] = 0 := by
                  rw [prEvent_eq_zero_iff]
                  intro x hx heq
                  have hrest : x.1.2 = rest := by
                    have := congrArg (fun t => t.1.2) heq
                    simpa using this
                  have hmem' : (⟨i, y⟩ : (d : D) × R d) ∈ x.1.2 := hrest.symm ▸ hmem
                  have hlog := snd_eq_completeTable_of_mem_log_fixedTableLoggedRun
                    (k v) f (c.cacheQuery i v) hx hmem'
                  simp only [completeTable, QueryCache.cacheQuery_self, Option.getD_some] at hlog
                  exact hyn hlog
                simpa using hzero
              · simp [hct, hf]
        · refine ⟨0, fun f => ?_⟩
          rw [fixedTableLoggedRun_hashQuery_bind, prEvent_map]
          have hne : ∀ x : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache,
              ((x.1.1, ⟨d, completeTable c f d⟩ :: x.1.2), x.2) ≠ ((a, e :: rest), c') := by
            intro x heq
            have hfst : d = e.1 := by
              have h1 := congrArg (fun t => (t.1.2.head? : Option _).map Sigma.fst) heq
              simpa using h1
            exact hed hfst.symm
          simp [hne]

/-- For any transcript reachable from the empty cache, matching the new log entries is equivalent
to matching the resulting cache. -/
private theorem matchesNewLog_iff_matchesCache_of_mem_support [DecidableEq D]
    (p : OracleComp (unifSpec + ofFn R) α) (g : (d : D) → R d)
    {z : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache}
    (hz : z ∈ support (fixedTableLoggedRun p g ∅)) (f : (d : D) → R d) :
    MatchesNewLog (∅ : (ofFn R).QueryCache) z.1.2 f ↔ MatchesCache z.2 f := by
  have hsupp := hasCacheSupport_empty.of_mem_support_fixedTableLoggedRun p g hz
  rw [Finset.empty_union] at hsupp
  constructor
  · intro h d v hd
    have hmem : d ∈ freshKeysOfLog z.1.2 := (hsupp d).1 (by simp [hd])
    rw [mem_freshKeysOfLog] at hmem
    obtain ⟨e, he, hed⟩ := hmem
    have hce := cache_eq_some_of_mem_log_fixedTableLoggedRun p g ∅ hz he
    rcases e with ⟨d', w⟩
    dsimp only at hed
    subst hed
    rw [hd] at hce
    have hw : w = v := (Option.some.inj hce).symm
    exact hw ▸ h ⟨d', w⟩ he (by simp)
  · intro h e he _
    exact h e.1 e.2 (cache_eq_some_of_mem_log_fixedTableLoggedRun p g ∅ hz he)

/-! ## Conditional security after a public cache or transcript -/

/-- If two tables agree on `c` and on the new keys of every run satisfying `E`, then the joint
event `E` has the same probability under both tables when started from `c`. -/
theorem prEvent_fixedTableLoggedRun_eq_of_agree_new [DecidableEq D]
    (p : OracleComp (unifSpec + ofFn R) α) (f g : (d : D) → R d)
    (c : (ofFn R).QueryCache)
    (E : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache → Prop)
    (hmatch_f : MatchesCache c f) (hmatch_g : MatchesCache c g)
    (h : ∀ z, E z → ∀ i ∈ newQueryKeys c z.1.2, f i = g i) :
    Pr{let z ← fixedTableLoggedRun p f c}[E z] =
    Pr{let z ← fixedTableLoggedRun p g c}[E z] := by
  refine prEvent_fixedTableLoggedRun_eq_of_agree p f g c E fun z hz i hi => ?_
  cases hc : c i with
  | some v => exact (hmatch_f i v hc).trans (hmatch_g i v hc).symm
  | none => exact h z hz i (by simp [newQueryKeys, hi, hc])

namespace AgreeOnRestrictions

variable [DecidableEq D] {q r : ℕ} {μ ν : ProbComp ((d : D) → R d)}
  (h : AgreeOnRestrictions q μ ν) {c : (ofFn R).QueryCache} {s_c : Finset D}

include h

/-- A single transcript with at most `q - s_c.card` new keys outside `c` has the same joint
probability with `MatchesCache c` under both tables. -/
theorem transcript_matchesCache (hc : HasCacheSupport c s_c)
    (p : OracleComp (unifSpec + ofFn R) α)
    (z : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache)
    (hs : s_c.card + (newQueryKeys c z.1.2).card ≤ q) :
    Pr{let f ← μ; let y ← fixedTableLoggedRun p f c}[MatchesCache c f ∧ y = z] =
    Pr{let f ← ν; let y ← fixedTableLoggedRun p f c}[MatchesCache c f ∧ y = z] := by
  classical
  let s := s_c ∪ newQueryKeys c z.1.2
  have hscard : s.card ≤ q := (Finset.card_union_le _ _).trans hs
  obtain ⟨base, _⟩ := support_nonempty μ
  let complete (u : (i : s) → R i.val) (i : D) : R i :=
    if hi : i ∈ s then u ⟨i, hi⟩ else base i
  have step (ρ : ProbComp ((d : D) → R d)) :
      Pr{let f ← ρ; let y ← fixedTableLoggedRun p f c}[MatchesCache c f ∧ y = z] =
      Pr{let w ← (s.restrict <$> ρ >>= fun u =>
          (fun y => (u, y)) <$> fixedTableLoggedRun p (complete u) c)}[
        MatchesCache c (complete w.1) ∧ w.2 = z] := by
    rw [prEvent_bind_eq_tsum_prEvent, bind_map_left]
    rw [show Pr{let w ← (ρ >>= fun f =>
            (fun y => (s.restrict f, y)) <$> fixedTableLoggedRun p (complete (s.restrict f)) c)}[
          MatchesCache c (complete w.1) ∧ w.2 = z] =
        prEvent (ρ >>= fun f =>
          (fun w => MatchesCache c (complete w.1) ∧ w.2 = z) <$>
            ((fun y => (s.restrict f, y)) <$> fixedTableLoggedRun p (complete (s.restrict f)) c))
      from congrArg prEvent (map_bind _ _ _)]
    rw [prEvent_bind_eq_tsum_prEvent]
    refine tsum_congr fun f => ?_
    congr 1
    rw [prEvent_map]
    have hmc : MatchesCache c f ↔ MatchesCache c (complete (s.restrict f)) := by
      refine forall₃_congr fun i v hi => ?_
      have his : i ∈ s := Finset.mem_union_left _ ((hc i).1 (by simp [hi]))
      simp [complete, his]
    by_cases hmf : MatchesCache c f
    · have hmc' : MatchesCache c (complete (s.restrict f)) := hmc.1 hmf
      simp only [hmf, hmc', true_and]
      refine prEvent_fixedTableLoggedRun_eq_of_agree_new p f (complete (s.restrict f)) c
        (· = z) hmf hmc' ?_
      rintro _ rfl i hi
      have his : i ∈ s := Finset.mem_union_right _ hi
      simp [complete, his]
    · have hmc' : ¬ MatchesCache c (complete (s.restrict f)) := mt hmc.2 hmf
      simp [hmf, hmc']
  exact (step μ).trans ((((h s hscard).bind_left fun u =>
    (fun y => (u, y)) <$> fixedTableLoggedRun p (complete u) c).prEvent_eq
      (fun w => MatchesCache c (complete w.1) ∧ w.2 = z)).trans (step ν).symm)

/-- Conditional joint equality on any event restricted to runs with at most `r` new keys outside
a cache `c` of size `s_c.card`, whenever `s_c.card + r ≤ q`. -/
theorem withinBudget_matchesCache (hc : HasCacheSupport c s_c) (hr : s_c.card + r ≤ q)
    (p : OracleComp (unifSpec + ofFn R) α)
    (E : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache → Prop) :
    Pr{let f ← μ; let y ← fixedTableLoggedRun p f c}[
      MatchesCache c f ∧ E y ∧ (newQueryKeys c y.1.2).card ≤ r] =
    Pr{let f ← ν; let y ← fixedTableLoggedRun p f c}[
      MatchesCache c f ∧ E y ∧ (newQueryKeys c y.1.2).card ≤ r] := by
  classical
  have split (ρ : ProbComp ((d : D) → R d)) :
      Pr{let f ← ρ; let y ← fixedTableLoggedRun p f c}[
        MatchesCache c f ∧ E y ∧ (newQueryKeys c y.1.2).card ≤ r] =
      ∑' z, if E z ∧ (newQueryKeys c z.1.2).card ≤ r then
        Pr{let f ← ρ; let y ← fixedTableLoggedRun p f c}[MatchesCache c f ∧ y = z] else 0 := by
    rw [prEvent_bind_eq_tsum_prEvent]
    have hpt (f : (d : D) → R d) :
        Pr{let y ← fixedTableLoggedRun p f c}[
          MatchesCache c f ∧ E y ∧ (newQueryKeys c y.1.2).card ≤ r] =
        ∑' z, if E z ∧ (newQueryKeys c z.1.2).card ≤ r then
          Pr{let y ← fixedTableLoggedRun p f c}[MatchesCache c f ∧ y = z] else 0 := by
      rw [prEvent_eq_tsum_ite]
      refine tsum_congr fun z => ?_
      by_cases hE : E z ∧ (newQueryKeys c z.1.2).card ≤ r
      · by_cases hm : MatchesCache c f <;> simp [hE, hm]
      · simp [hE]
    simp_rw [hpt, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun z => ?_
    split_ifs with hz
    · rw [prEvent_bind_eq_tsum_prEvent]
    · simp
  rw [split μ, split ν]
  refine tsum_congr fun z => ?_
  split_ifs with hz
  · exact h.transcript_matchesCache hc p z ((Nat.add_le_add_left hz.2 _).trans hr)
  · rfl

/-- Bounded continuations from a cache `c` have identical unnormalized joint probability of
`MatchesCache c f ∧ E y` under both tables. -/
theorem prEvent_matchesCache (hc : HasCacheSupport c s_c) (hr : s_c.card + r ≤ q)
    {p : OracleComp (unifSpec + ofFn R) α} (hp : ReadsAtMostNew r c p)
    (E : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache → Prop) :
    Pr{let f ← μ; let y ← fixedTableLoggedRun p f c}[MatchesCache c f ∧ E y] =
    Pr{let f ← ν; let y ← fixedTableLoggedRun p f c}[MatchesCache c f ∧ E y] := by
  have hb (ρ : ProbComp ((d : D) → R d)) :
      Pr{let f ← ρ; let y ← fixedTableLoggedRun p f c}[MatchesCache c f ∧ E y] =
      Pr{let f ← ρ; let y ← fixedTableLoggedRun p f c}[
        MatchesCache c f ∧ E y ∧ (newQueryKeys c y.1.2).card ≤ r] := by
    rw [prEvent_bind_eq_tsum_prEvent, prEvent_bind_eq_tsum_prEvent]
    refine tsum_congr fun f => ?_
    congr 1
    exact prEvent_congr_of_support _ _ _ fun y hy => by simp [hp f y hy]
  rw [hb μ, hb ν, h.withinBudget_matchesCache hc hr p E]

/-- **Two-phase conditional security after a public transcript.**
For any randomized prefix `p₁` producing a transcript `z₁` that populates `c₁` with at most `q`
distinct keys, and any continuation `p₂` reading at most `q - (freshKeysOfLog z₁.1.2).card` new
keys missing from `c₁`, the joint event `(x = z₁ ∧ E y)` has the same probability under `μ` and
`ν`. -/
theorem twoPhase_prEvent {β : Type} (p₁ : OracleComp (unifSpec + ofFn R) α)
    (p₂ : OracleComp (unifSpec + ofFn R) β)
    (z₁ : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache)
    (hk : (freshKeysOfLog z₁.1.2).card ≤ q)
    (hp₂ : ReadsAtMostNew (q - (freshKeysOfLog z₁.1.2).card) z₁.2 p₂)
    (E : (β × QueryLog (ofFn R)) × (ofFn R).QueryCache → Prop) :
    Pr{let f ← μ; let x ← fixedTableLoggedRun p₁ f ∅;
        let y ← fixedTableLoggedRun p₂ f x.2}[x = z₁ ∧ E y] =
    Pr{let f ← ν; let x ← fixedTableLoggedRun p₁ f ∅;
        let y ← fixedTableLoggedRun p₂ f x.2}[x = z₁ ∧ E y] := by
  classical
  by_cases hreach : ∃ g, z₁ ∈ support (fixedTableLoggedRun p₁ g ∅)
  · obtain ⟨g₀, hg₀⟩ := hreach
    have hsupp := hasCacheSupport_empty.of_mem_support_fixedTableLoggedRun p₁ g₀ hg₀
    rw [Finset.empty_union] at hsupp
    obtain ⟨w, hw⟩ := exists_prEvent_fixedTableLoggedRun_eq_ite p₁ ∅ z₁
    have hmatch := matchesNewLog_iff_matchesCache_of_mem_support p₁ g₀ hg₀
    have factor (ρ : ProbComp ((d : D) → R d)) :
        Pr{let f ← ρ; let x ← fixedTableLoggedRun p₁ f ∅;
            let y ← fixedTableLoggedRun p₂ f x.2}[x = z₁ ∧ E y] =
        w * Pr{let f ← ρ; let y ← fixedTableLoggedRun p₂ f z₁.2}[MatchesCache z₁.2 f ∧ E y] := by
      simp only [prEvent_bind_eq_tsum_prEvent]
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun f => ?_
      rw [tsum_eq_single z₁ (fun x hx => by simp [hx])]
      rw [hw f, hmatch f]
      by_cases hm : MatchesCache z₁.2 f
      · simp [hm, mul_left_comm]
      · simp [hm]
    rw [factor μ, factor ν]
    congr 1
    exact h.prEvent_matchesCache hsupp (by omega) hp₂ E
  · push Not at hreach
    have hzero (ρ : ProbComp ((d : D) → R d)) :
        Pr{let f ← ρ; let x ← fixedTableLoggedRun p₁ f ∅;
            let y ← fixedTableLoggedRun p₂ f x.2}[x = z₁ ∧ E y] = 0 := by
      simp only [prEvent_bind_eq_tsum_prEvent]
      refine (tsum_eq_zero_iff).2 fun f => ?_
      have hx0 : ∑' x, Pr{let a ← fixedTableLoggedRun p₁ f ∅}[a = x] *
          Pr{let y ← fixedTableLoggedRun p₂ f x.2}[x = z₁ ∧ E y] = 0 := by
        refine (tsum_eq_zero_iff).2 fun x => ?_
        by_cases hx : x = z₁
        · subst hx
          have h0 : Pr{let a ← fixedTableLoggedRun p₁ f ∅}[a = x] = 0 :=
            (prEvent_eq_zero_iff _ _).2 fun a ha hax => hreach f (hax ▸ ha)
          simp [h0]
        · simp [hx]
      simp [hx0]
    rw [hzero μ, hzero ν]

/-- **Conditional ratio equality after a public transcript.**
Wherever `z₁` has positive probability, the conditional law of `p₂` given `x = z₁` is identical
under `μ` and `ν`. -/
theorem twoPhase_cond_eq {β : Type} (p₁ : OracleComp (unifSpec + ofFn R) α)
    (p₂ : OracleComp (unifSpec + ofFn R) β)
    (z₁ : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache)
    (hk : (freshKeysOfLog z₁.1.2).card ≤ q)
    (hp₂ : ReadsAtMostNew (q - (freshKeysOfLog z₁.1.2).card) z₁.2 p₂)
    (E : (β × QueryLog (ofFn R)) × (ofFn R).QueryCache → Prop) :
    Pr{let f ← μ; let x ← fixedTableLoggedRun p₁ f ∅;
        let y ← fixedTableLoggedRun p₂ f x.2}[x = z₁ ∧ E y] /
      Pr{let f ← μ; let x ← fixedTableLoggedRun p₁ f ∅}[x = z₁] =
    Pr{let f ← ν; let x ← fixedTableLoggedRun p₁ f ∅;
        let y ← fixedTableLoggedRun p₂ f x.2}[x = z₁ ∧ E y] /
      Pr{let f ← ν; let x ← fixedTableLoggedRun p₁ f ∅}[x = z₁] := by
  have h1 := h.twoPhase_prEvent p₁ p₂ z₁ hk hp₂ E
  have h2 := h.transcript p₁ z₁ hk
  have h2' : Pr{let f ← μ; let x ← fixedTableLoggedRun p₁ f ∅}[x = z₁] =
      Pr{let f ← ν; let x ← fixedTableLoggedRun p₁ f ∅}[x = z₁] := by
    simpa only [prEvent_norm] using h2
  rw [h1, h2']

end AgreeOnRestrictions

/-! ## Transporting budgets and agreement through a dependent lens -/

/-- Lift a dependent oracle lens to leave private `unifSpec` draws unchanged. -/
@[expose] def sumLens (l : PFunctor.Lens (ofFn R).toPFunctor (ofFn R').toPFunctor) :
    PFunctor.Lens (unifSpec + ofFn R).toPFunctor (unifSpec + ofFn R').toPFunctor :=
  PFunctor.Lens.sumMap (PFunctor.Lens.id unifSpec.toPFunctor) l

/-- Pull back a target table along a dependent lens. -/
@[expose] def pullbackTable (l : PFunctor.Lens (ofFn R).toPFunctor (ofFn R').toPFunctor)
    (g : (d' : D') → R' d') (d : D) : R d :=
  l.toFunB d (g (l.toFunA d))

/-- Simulating a lens-translated program against `g` directly produces the same output and maps
each logged key forward along `l.toFunA`. -/
theorem run_withLogging_mapLens_sumLens
    (l : PFunctor.Lens (ofFn R).toPFunctor (ofFn R').toPFunctor)
    (g : (d' : D') → R' d') (p : OracleComp (unifSpec + ofFn R) α) :
    (simulateQ (unifSpec.passthrough +
      ((QueryImpl.ofFn g).liftTarget ProbComp).withLogging)
      (p.mapLens (sumLens l))).run =
    (fun w => (w.1, w.2.map fun e => ⟨l.toFunA e.1, g (l.toFunA e.1)⟩)) <$>
      (simulateQ (unifSpec.passthrough +
        ((QueryImpl.ofFn (pullbackTable l g)).liftTarget ProbComp).withLogging) p).run := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [mapLens_bind, mapLens_liftM_query, simulateQ_bind, simulateQ_bind,
      WriterT.run_bind', WriterT.run_bind', simulateQ_map, WriterT.run_map',
      simulateQ_spec_query, simulateQ_spec_query]
    cases t with
    | inl n =>
      simp only [sumLens, PFunctor.Lens.sumMap, Sum.map_inl, QueryImpl.passthrough_add,
        QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.id'_apply,
        WriterT.run_liftM, map_bind, bind_map_left, Functor.map_map, Prod.map,
        id_eq, List.empty_eq, List.nil_append]
      exact bind_congr fun u => by
        have h1 : (Prod.map (@id α) fun x : QueryLog (ofFn R') => x) = id := by
          funext ⟨a, b⟩; rfl
        rw [h1, id_map]
        exact ih u
    | inr d =>
      simp only [sumLens, PFunctor.Lens.sumMap, Sum.map_inr, QueryImpl.passthrough_add,
        QueryImpl.add_apply_inr, QueryImpl.withLogging_apply, QueryImpl.liftTarget_apply,
        QueryImpl.ofFn_apply, pullbackTable, WriterT.run_liftM, WriterT.run_bind',
        WriterT.run_pure, WriterT.run_tell, map_bind, bind_map_left, map_pure, pure_bind,
        Functor.map_map, Prod.map, id_eq, List.empty_eq, List.nil_append, List.append_nil]
      change (do
          let a ← (pure (g (l.toFunA d)) : ProbComp _)
          (fun w : α × QueryLog (ofFn R') =>
            (w.1, (⟨l.toFunA d, a⟩ : (d' : D') × R' d') :: w.2)) <$>
            (simulateQ (unifSpec.passthrough +
              ((QueryImpl.ofFn g).liftTarget ProbComp).withLogging)
              ((k (l.toFunB d a)).mapLens (sumLens l))).run) =
        (do
          let a ← (pure (l.toFunB d (g (l.toFunA d))) : ProbComp _)
          (fun w : α × QueryLog (ofFn R) =>
            (w.1, (⟨l.toFunA d, g (l.toFunA d)⟩ : (d' : D') × R' d') ::
              w.2.map fun e : (d : D) × R d => ⟨l.toFunA e.1, g (l.toFunA e.1)⟩)) <$>
            (simulateQ (unifSpec.passthrough +
              ((QueryImpl.ofFn (pullbackTable l g)).liftTarget ProbComp).withLogging)
              (k a)).run)
      rw [pure_bind, pure_bind, ih (l.toFunB d (g (l.toFunA d))), Functor.map_map]

/-- Translating a program through any dependent lens preserves `ReadsAtMost q`, even when
`l.toFunA` is not injective. -/
theorem ReadsAtMost.mapLens [DecidableEq D] [DecidableEq D'] {q : ℕ}
    (l : PFunctor.Lens (ofFn R).toPFunctor (ofFn R').toPFunctor)
    {p : OracleComp (unifSpec + ofFn R) α} (hp : ReadsAtMost q p) :
    ReadsAtMost q (p.mapLens (sumLens l)) := by
  rw [readsAtMost_iff_log] at hp ⊢
  intro g z hz
  rw [run_withLogging_mapLens_sumLens, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  refine le_trans ?_ (hp (pullbackTable l g) w hw)
  refine (congrArg Finset.card ?_).trans_le (Finset.card_image_le (f := l.toFunA))
  ext d'
  simp [freshKeysOfLog, List.mem_map]

/-- Pulling back two target tables along a dependent lens preserves `AgreeOnRestrictions q`. -/
theorem AgreeOnRestrictions.pullbackTable {q : ℕ}
    (l : PFunctor.Lens (ofFn R).toPFunctor (ofFn R').toPFunctor)
    {μ ν : ProbComp ((d' : D') → R' d')} (h : AgreeOnRestrictions q μ ν) :
    AgreeOnRestrictions q (OracleComp.pullbackTable l <$> μ)
      (OracleComp.pullbackTable l <$> ν) := by
  classical
  intro s hs
  let t := s.image l.toFunA
  have ht : t.card ≤ q := (Finset.card_image_le (f := l.toFunA)).trans hs
  let proj : ((j : t) → R' j.val) → ((i : s) → R i.val) :=
    fun u i => l.toFunB i.val (u ⟨l.toFunA i.val, Finset.mem_image_of_mem l.toFunA i.property⟩)
  have hcomp : ∀ a : (d' : D') → R' d',
      proj (t.restrict a) = s.restrict (OracleComp.pullbackTable l a) :=
    fun _ => rfl
  have hmap := (h t ht).map proj
  simpa only [Functor.map_map, Function.comp_def, hcomp] using hmap

/-- Routing a client along `RandomOracleRouting.sharedLens` preserves `ReadsAtMost q`. -/
theorem ReadsAtMost.mapLens_sharedLens [DecidableEq D] [DecidableEq D'] {q : ℕ}
    {S R₀ : Type} (address : D → D') (field : D → S → R₀)
    {p : OracleComp (unifSpec + (D →ₒ R₀)) α} (hp : ReadsAtMost q p) :
    ReadsAtMost q (p.mapLens (RandomOracleRouting.sharedLens address field)) :=
  hp.mapLens (R' := fun _ : D' => S) ⟨address, field⟩

end OracleComp
