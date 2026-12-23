/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.Observation
public import VCVio.OracleComp.QueryTracking.RandomOracle.InitialCacheExpectedQuery
import VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable

/-!
# Distinct reads across a bind

A prefix can pay for a key that the continuation reads again. The continuation may use
the prefix result to choose both the next key and how much of the budget to spend.
-/

public section

open OracleSpec
namespace OracleComp

variable {D α β : Type} {R : D → Type} [DecidableEq D]
  {p : OracleComp (unifSpec + ofFn R) α} {f : α → OracleComp (unifSpec + ofFn R) β}
  {q n : ℕ}

/-- Charge the continuation only for keys missing from the cache it actually receives.
The total budget can be split differently on each supported prefix. -/
theorem ReadsAtMost.bind_of_remaining
    (h : ∀ g, ∀ x ∈ support (fixedTableLoggedRun p g ∅),
      ∀ y ∈ support (fixedTableLoggedRun (f x.1.1) g x.2),
        (freshKeysOfLog x.1.2).card + (newQueryKeys x.2 y.1.2).card ≤ q) :
    ReadsAtMost q (p >>= f) := by
  intro g z hz
  rw [fixedTableLoggedRun_bind, mem_support_bind_iff] at hz
  obtain ⟨x, hx, hz⟩ := hz
  rw [support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  refine le_trans (Finset.card_le_card ?_) ((Finset.card_union_le _ _).trans (h g x hx y hy))
  intro i hi
  change i ∈ freshKeysOfLog (x.1.2 ++ y.1.2) at hi
  rw [Finset.mem_union, mem_newQueryKeys]
  have he : freshKeysOfLog (x.1.2 ++ y.1.2) = freshKeysOfLog x.1.2 ∪ freshKeysOfLog y.1.2 := by
    simp [freshKeysOfLog]
  rw [he, Finset.mem_union] at hi
  rcases hi with hleft | hright
  · exact Or.inl hleft
  by_cases hm : x.2 i = none
  · exact Or.inr ⟨hright, hm⟩
  have hc := cache_ne_none_or_mem_freshKeysOfLog_of_mem_support_fixedTableLoggedRun
    g p ∅ hx i hm
  exact Or.inl (hc.resolve_left (by simp))

private theorem fixedStep (c : (ofFn R).QueryCache) (g : ∀ d, R d) (i : D) :
    ∃ c', (((QueryImpl.ofFn g).liftTarget ProbComp).withCaching i).run c =
      pure (completeTable c g i, c') ∧ completeTable c' g = completeTable c g := by
  cases hc : c i with
  | none =>
    refine ⟨_, ?_, completeTable_cacheQuery_value c g i⟩
    rw [QueryImpl.withCaching_run_none _ hc]
    simp [completeTable, hc, QueryImpl.ofFn_apply]
    rfl
  | some x =>
    refine ⟨c, ?_, rfl⟩
    rw [QueryImpl.withCaching_run_some _ hc]
    simp [completeTable, hc]

/-- If two completed tables coincide, the same result and log are possible in each run. -/
private theorem replayLog (p : OracleComp (unifSpec + ofFn R) α)
    (g g' : ∀ d, R d) (c c' : (ofFn R).QueryCache)
    (he : completeTable c g = completeTable c' g') :
    Prod.fst <$> fixedTableLoggedRun p g c = Prod.fst <$> fixedTableLoggedRun p g' c' := by
  induction p using OracleComp.inductionOn generalizing c c' with
  | pure a => simp [fixedTableLoggedRun]
  | query_bind t k ih =>
    rw [fixedTableLoggedRun_bind, fixedTableLoggedRun_bind]
    cases t with
    | inl n =>
      rw [fixedTableLoggedRun_uniformQuery, fixedTableLoggedRun_uniformQuery]
      simp only [bind_map_left, map_bind, Functor.map_map, List.nil_append, Prod.mk.eta]
      exact congrArg (Bind.bind _) (funext fun u => ih u c c' he)
    | inr i =>
      obtain ⟨d, hd, ed⟩ := fixedStep c g i
      obtain ⟨d', hd', ed'⟩ := fixedStep c' g' i
      rw [fixedTableLoggedRun_hashQuery, fixedTableLoggedRun_hashQuery]
      simp only [hd, hd', he, map_pure, pure_bind, Functor.map_map]
      have h := congrArg (Functor.map (fun x : α × QueryLog (ofFn R) =>
        (x.1, [⟨i, completeTable c' g' i⟩] ++ x.2)))
        (ih (completeTable c' g' i) d d' (ed.trans (he.trans ed'.symm)))
      simpa only [Functor.map_map] using h

/-- A budget proved from the empty cache also bounds the log from any initial cache. -/
theorem ReadsAtMost.of_cache (hp : ReadsAtMost q p) (g : ∀ d, R d) (c : (ofFn R).QueryCache)
    (z) (hz : z ∈ support (fixedTableLoggedRun p g c)) : (freshKeysOfLog z.1.2).card ≤ q := by
  have hm : z.1 ∈ support (Prod.fst <$> fixedTableLoggedRun p g c) := by
    rw [support_map]
    exact ⟨z, hz, rfl⟩
  rw [replayLog p g (completeTable c g) c ∅ (completeTable_empty _).symm, support_map] at hm
  obtain ⟨y, hy, he⟩ := hm
  rw [← he]
  exact hp _ y hy

/-- Constant budgets for the prefix and every continuation add. -/
theorem ReadsAtMost.bind (hp : ReadsAtMost q p) (hf : ∀ a, ReadsAtMost n (f a)) :
    ReadsAtMost (q + n) (p >>= f) := by
  apply bind_of_remaining
  intro g x hx y hy
  exact Nat.add_le_add (hp g x hx)
    ((Finset.card_filter_le _ _).trans ((hf _).of_cache g x.2 y hy))

end OracleComp
