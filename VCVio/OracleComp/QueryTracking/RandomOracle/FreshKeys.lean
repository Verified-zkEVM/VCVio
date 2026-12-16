/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.OracleComp.QueryTracking.CachingOracle
public import VCVio.OracleComp.QueryTracking.QueryBound.Simulation
public import VCVio.OracleComp.SimSemantics.StateT.Basic
public import VCVio.OracleComp.Coercions.SubSpec.Routing

/-!
# Caching is invisible on distinct keys

A program makes *fresh key queries* when every execution branch queries each key at most once
(`OracleComp.FreshKeyQueries`). The keys are read off the query index by a selector
`key : ι → Option κ`, so the predicate covers any layout of keyed and unkeyed slots.

Freshness is equivalent to a query bound of one at each available key, together with the absence
of queries at other keys (`OracleComp.freshKeyQueries_iff_isQueryBoundP`, and
`OracleComp.freshKeyQueries_some_iff` when the query index is its own key). This is the way to
prove freshness from per-key query budgets.

For such a program, a cache in front of the key handler never returns a stored answer. So running
the program against `side.parallelStateT so.withCaching` from a cache that is empty on the
available keys is the same computation as running it against `side.addLift so`
(`OracleComp.run'_simulateQ_parallelStateT_withCaching_eq`). With `so := uniformSampleImpl` the
cached handler is the lazy random oracle `keyed.randomOracle`, and the right-hand side draws a fresh
uniform answer for each key. The side handler may keep its own state, and its answers may steer the
program's choice of keys.
-/

public section

open OracleSpec

universe u v w

namespace OracleComp

variable {ι : Type u}

section Selector

variable {κ : Type w} {spec : OracleSpec.{u, u} ι} {α β : Type u}

/-- The program queries only keys in `available` and removes each key from the available set
when it queries it, so every execution branch queries each key at most once. The selector `key`
gives the key of a query index, or `none` for a query that carries no key; those queries leave
the available set unchanged. -/
@[expose] def FreshKeyQueries (key : ι → Option κ) (available : Set κ)
    (program : OracleComp spec α) : Prop :=
  program.IsQueryBound available
    (fun q keys => ∀ c ∈ key q, c ∈ keys)
    (fun q keys => match key q with
      | some c => keys \ {c}
      | none => keys)

namespace FreshKeyQueries

variable {key : ι → Option κ} {available : Set κ} {program : OracleComp spec α}
  {k : α → OracleComp spec β}

/-- A pure result uses no keys. -/
theorem pure (key : ι → Option κ) (available : Set κ) (x : α) :
    FreshKeyQueries key available (pure x : OracleComp spec α) :=
  trivial

/-- A query without a key leaves every key available to the continuation. -/
theorem query_bind {q : ι} {next : spec q → OracleComp spec α} (hq : key q = none)
    (hk : ∀ x, FreshKeyQueries key available (next x)) :
    FreshKeyQueries key available (liftM (spec.query q) >>= next) := by
  rw [FreshKeyQueries, isQueryBound_query_bind_iff]
  refine ⟨fun c hc => by simp [hq] at hc, fun x => ?_⟩
  simp only [hq]
  exact hk x

/-- A key query consumes its key before the continuation runs. -/
theorem key_bind {q : ι} {c : κ} {next : spec q → OracleComp spec α} (hq : key q = some c)
    (hc : c ∈ available) (hk : ∀ x, FreshKeyQueries key (available \ {c}) (next x)) :
    FreshKeyQueries key available (liftM (spec.query q) >>= next) := by
  rw [FreshKeyQueries, isQueryBound_query_bind_iff]
  refine ⟨fun c' hc' => ?_, fun x => ?_⟩
  · rw [hq, Option.mem_some_iff] at hc'
    exact hc' ▸ hc
  · simp only [hq]
    exact hk x

/-- A prefix without key queries leaves every key available. -/
theorem bind_left (h : AllQueriesSatisfy program (key · = none))
    (hk : ∀ x, FreshKeyQueries key available (k x)) :
    FreshKeyQueries key available (program >>= k) := by
  induction program using OracleComp.inductionOn with
  | pure x => simpa only [LawfulMonad.pure_bind] using hk x
  | query_bind q next ih =>
    obtain ⟨hq, hn⟩ := (allQueriesSatisfy_query_bind_iff q next _).mp h
    rw [bind_assoc]
    exact query_bind hq fun x => ih x (hn x)

/-- A continuation without key queries preserves freshness. -/
theorem bind_right (h : FreshKeyQueries key available program)
    (hk : ∀ x, AllQueriesSatisfy (k x) (key · = none)) :
    FreshKeyQueries key available (program >>= k) := by
  induction program using OracleComp.inductionOn generalizing available with
  | pure x =>
    simpa using bind_left (available := available) (hk x) (k := Pure.pure)
      (fun y => FreshKeyQueries.pure key available y)
  | query_bind q next ih =>
    rw [bind_assoc]
    exact ⟨h.1, fun x => ih x (h.2 x)⟩

end FreshKeyQueries

/-- A program makes fresh key queries exactly when, on every path, it queries each available key
at most once and queries no key outside `available`. -/
theorem freshKeyQueries_iff_isQueryBoundP [DecidableEq κ] (key : ι → Option κ) (available : Set κ)
    (program : OracleComp spec α) :
    FreshKeyQueries key available program ↔
      (∀ c ∈ available, IsQueryBoundP program (fun q => key q = some c) 1) ∧
        AllQueriesSatisfy program (fun q => ∀ c, key q = some c → c ∈ available) := by
  induction program using OracleComp.inductionOn generalizing available with
  | pure x => simp [FreshKeyQueries.pure]
  | query_bind q next ih =>
    have fresh : FreshKeyQueries key available (liftM (spec.query q) >>= next) ↔
        (∀ c ∈ key q, c ∈ available) ∧ ∀ x, FreshKeyQueries key
          (match key q with | some c => available \ {c} | none => available) (next x) := Iff.rfl
    rw [fresh, allQueriesSatisfy_query_bind_iff]
    simp only [isQueryBoundP_query_bind_iff, ih]
    cases hq : key q with
    | none =>
      simp only [Option.mem_def, reduceCtorEq, IsEmpty.forall_iff, implies_true,
        true_and, not_false_eq_true, true_or, ite_false, forall_and]
      exact and_congr_left fun _ => ⟨fun h c hc u => h u c hc, fun h u c hc => h c hc u⟩
    | some c₀ =>
      simp only [Option.mem_def, Option.some.injEq, forall_eq', zero_lt_one, or_true, true_and]
      have zero (x) : IsQueryBoundP (next x) (fun q => key q = some c₀) 0 ↔
          AllQueriesSatisfy (next x) (fun q => ¬ key q = some c₀) := by
        rw [← isQueryBoundP_zero_iff]
        simp only [not_not]
      constructor
      · rintro ⟨hc₀, hk⟩
        refine ⟨fun c hc x => ?_, hc₀, fun x => (hk x).2.mono fun q h c hq => (h c hq).1⟩
        by_cases e : c₀ = c
        · subst e
          simp only [↓reduceIte, Nat.sub_self, zero]
          exact (hk x).2.mono fun q h hq => (h c₀ hq).2 rfl
        · simpa [e] using (hk x).1 c ⟨hc, Ne.symm e⟩
      · rintro ⟨hk, hc₀, hall⟩
        refine ⟨hc₀, fun x => ⟨fun c hc => ?_, ?_⟩⟩
        · simpa [Ne.symm hc.2] using hk c hc.1 x
        · have h0 := (zero x).1 (by simpa using hk c₀ hc₀ x)
          exact ((hall x).and h0).mono fun q h c hq =>
            ⟨h.1 c hq, fun e => h.2 (e ▸ hq)⟩

/-- With the query index as its own key, a program makes fresh key queries exactly when it makes
each available query at most once and makes no query outside `available`. -/
theorem freshKeyQueries_some_iff [DecidableEq ι] (available : Set ι)
    (program : OracleComp spec α) :
    FreshKeyQueries some available program ↔
      (∀ c ∈ available, IsQueryBoundP program (· = c) 1) ∧
        AllQueriesSatisfy program (· ∈ available) := by
  rw [freshKeyQueries_iff_isQueryBoundP]
  refine and_congr (forall₂_congr fun c _ => isQueryBoundP_congr_pred fun q => Option.some_inj) ?_
  simp only [Option.some_inj, forall_eq']

end Selector

variable {κ α : Type u}

namespace FreshKeyQueries

/-- Lifting a program from `a + (b + c)` into `(a + b) + c` keeps its key queries, so it
preserves freshness for the regrouped selector. -/
theorem liftComp_add_assoc {ν : Type u} {K : Type w}
    {a : OracleSpec.{u, u} ι} {b : OracleSpec.{u, u} κ} {c : OracleSpec.{u, u} ν}
    {key : ι ⊕ (κ ⊕ ν) → Option K} {available : Set K}
    {program : OracleComp (a + (b + c)) α} (h : FreshKeyQueries key available program) :
    FreshKeyQueries (key ∘ Equiv.sumAssoc ι κ ν) available (liftComp program ((a + b) + c)) := by
  induction program using OracleComp.inductionOn generalizing available with
  | pure x => exact FreshKeyQueries.pure _ available x
  | query_bind q next ih =>
    rw [liftComp_def, simulateQ_query_bind]
    rcases q with q | q | q <;>
      exact ⟨h.1, fun x => ih x (h.2 x)⟩

end FreshKeyQueries

section withCaching

variable {τ : Type u} {other : OracleSpec.{u, u} τ} {keyed : OracleSpec.{u, u} κ}
  [DecidableEq κ] {m : Type u → Type v} [Monad m] [LawfulMonad m] {σ : Type u}

/-- **Caching is invisible on distinct keys.** If the program queries each available key at most
once and the initial cache holds none of them, a cache in front of the key handler `so` never
answers from storage. So the run against the cached handler is the run against `so` itself. The
side handler and its state are shared by both runs. -/
theorem run'_simulateQ_parallelStateT_withCaching_eq (side : QueryImpl other (StateT σ m))
    (so : QueryImpl keyed m) (program : OracleComp (other + keyed) α) {available : Set κ}
    (h : FreshKeyQueries (Sum.elim (fun _ => none) some) available program) (state : σ)
    (cache : keyed.QueryCache) (hc : ∀ c ∈ available, cache c = none) :
    (simulateQ (side.parallelStateT so.withCaching) program).run' (state, cache) =
      (simulateQ (side.addLift so : QueryImpl _ (StateT σ m)) program).run' state := by
  induction program using OracleComp.inductionOn generalizing available state cache with
  | pure x => simp
  | query_bind q k ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
      monadLift_self, StateT.run'_eq, StateT.run_bind, map_bind]
    rcases q with q | c
    · simp only [QueryImpl.parallelStateT_apply, QueryImpl.addLift_def,
        QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, StateT.run_mk, bind_map_left]
      exact bind_congr fun x => ih x.1 (h.2 x.1) x.2 cache hc
    · have hcache : cache c = none := hc c (h.1 c rfl)
      simp only [QueryImpl.parallelStateT_apply, QueryImpl.addLift_def,
        QueryImpl.add_apply_inr, QueryImpl.liftTarget_apply, StateT.run_mk,
        QueryImpl.withCaching_run_none so hcache,
        liftM_run_StateT, Functor.map_map, bind_map_left, bind_assoc, LawfulMonad.pure_bind]
      exact bind_congr fun x => ih x (h.2 x) state (cache.cacheQuery c x) fun c' hc' => by
        rw [QueryCache.cacheQuery_of_ne cache x (fun e => hc'.2 (Set.mem_singleton_iff.mpr e))]
        exact hc c' hc'.1

end withCaching

end OracleComp
