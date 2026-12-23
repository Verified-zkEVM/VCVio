/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.Observation
public import VCVio.OracleComp.QueryTracking.RandomOracle.InitialCacheExpectedQuery
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# Bounds on the distinct keys a program reads

Rules for `ReadsAtMost`, one for each way to build a program: a returned value and a private draw
read nothing, a hash query reads one key, and budgets add across a bind. A syntactic bound on the
number of hash queries is also a bound on distinct keys (`ReadsAtMost.of_isQueryBoundP`).

The bind rule with the finest count is `ReadsAtMost.bind_of_remaining`. A prefix can pay for a key
that the continuation reads again, and the continuation may use the prefix result to choose both
the next key and how much of the budget to spend.
-/

public section

open OracleSpec

namespace OracleComp

variable {D α β : Type} {R : D → Type} [DecidableEq D]
  {p : OracleComp (unifSpec + ofFn R) α} {f : α → OracleComp (unifSpec + ofFn R) β}
  {q n : ℕ}

namespace ReadsAtMost

/-- A budget can be raised. -/
theorem mono (hp : ReadsAtMost n p) (h : n ≤ q) : ReadsAtMost q p :=
  fun g z hz => (hp g z hz).trans h

/-- A budget proved from the empty cache also bounds the log from any initial cache. -/
theorem of_cache (hp : ReadsAtMost q p) (g : ∀ d, R d) (c : (ofFn R).QueryCache)
    (z) (hz : z ∈ support (fixedTableLoggedRun p g c)) : (freshKeysOfLog z.1.2).card ≤ q := by
  have hm : z.1 ∈ support (Prod.fst <$> fixedTableLoggedRun p g c) := by
    rw [support_map]
    exact ⟨z, hz, rfl⟩
  rw [fst_map_fixedTableLoggedRun, ← completeTable_empty (completeTable c g),
    ← fst_map_fixedTableLoggedRun, support_map] at hm
  obtain ⟨y, hy, he⟩ := hm
  exact he ▸ hp _ y hy

/-- Charge the continuation only for keys missing from the cache it actually receives.
The total budget can be split differently on each supported prefix. -/
theorem bind_of_remaining
    (h : ∀ g, ∀ x ∈ support (fixedTableLoggedRun p g ∅),
      ∀ y ∈ support (fixedTableLoggedRun (f x.1.1) g x.2),
        (freshKeysOfLog x.1.2).card + (newQueryKeys x.2 y.1.2).card ≤ q) :
    ReadsAtMost q (p >>= f) := by
  intro g z hz
  simp only [fixedTableLoggedRun_bind, mem_support_bind_iff, support_map] at hz
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  refine (Finset.card_le_card fun i hi => ?_).trans
    ((Finset.card_union_le _ _).trans (h g x hx y hy))
  have hc := cache_ne_none_or_mem_freshKeysOfLog_of_mem_support_fixedTableLoggedRun g p ∅ hx i
  simp only [freshKeysOfLog, Finset.mem_union, mem_newQueryKeys, List.map_append,
    List.toFinset_append] at hi hc ⊢
  by_cases hm : x.2 i = none <;> simp_all

/-- Constant budgets for the prefix and every continuation add. -/
theorem bind (hp : ReadsAtMost q p) (hf : ∀ a, ReadsAtMost n (f a)) :
    ReadsAtMost (q + n) (p >>= f) :=
  bind_of_remaining fun g x hx y hy => Nat.add_le_add (hp g x hx)
    ((Finset.card_filter_le _ _).trans ((hf _).of_cache g x.2 y hy))

/-- A returned value reads nothing. -/
protected theorem pure (a : α) : ReadsAtMost 0 (pure a : OracleComp (unifSpec + ofFn R) α) := by
  intro g z hz
  rw [fixedTableLoggedRun_pure, mem_support_pure_iff] at hz
  simp [hz]

/-- Post-processing the result reads nothing. -/
theorem map (hp : ReadsAtMost q p) (f : α → β) : ReadsAtMost q (f <$> p) := by
  intro g z hz
  rw [fixedTableLoggedRun_map, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact hp g y hy

/-- A private draw reads nothing. -/
theorem uniformQuery (m : ℕ) : ReadsAtMost 0
    (liftM ((unifSpec + ofFn R).query (.inl m)) : OracleComp (unifSpec + ofFn R) _) := by
  intro g z hz
  rw [fixedTableLoggedRun_uniformQuery, support_map] at hz
  obtain ⟨u, -, rfl⟩ := hz
  simp

/-- A hash query reads one key. -/
theorem hashQuery (d : D) : ReadsAtMost 1
    (liftM ((unifSpec + ofFn R).query (.inr d)) : OracleComp (unifSpec + ofFn R) (R d)) := by
  intro g z hz
  rw [fixedTableLoggedRun_hashQuery, support_map] at hz
  obtain ⟨u, -, rfl⟩ := hz
  simp

/-- A program that makes at most `q` hash queries reads at most `q` distinct keys. -/
theorem of_isQueryBoundP (h : IsQueryBoundP p (·.isRight = true) q) : ReadsAtMost q p := by
  induction p using OracleComp.inductionOn generalizing q with
  | pure a => exact (ReadsAtMost.pure a).mono q.zero_le
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    cases t with
    | inl m => simpa using (uniformQuery m).bind fun u => ih u (h.2 u)
    | inr d =>
      have hq : 0 < q := by simpa using h.1
      exact ((hashQuery d).bind fun u => ih u (h.2 u)).mono (by simp; omega)

end ReadsAtMost

end OracleComp
