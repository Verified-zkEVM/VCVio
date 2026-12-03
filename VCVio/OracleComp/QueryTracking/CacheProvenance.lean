/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.OracleComp.QueryTracking.CachingOracle
public import VCVio.OracleComp.SimSemantics.StateT.PreservesInv
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-!
# Provenance of cache entries

A stateful handler `so : QueryImpl spec (StateT σ ProbComp)` keeps a cache `cache s` of a hash
oracle `C` inside its state. Each step either leaves the cache unchanged or writes one new entry
at a key that was not cached (`OracleComp.CacheProvenance.WritesOnce`). The function `written`
names the entry a step writes. The state also carries *targets*: a key may have a target
predicate `tgt s k` on its answers. A target may be set by any step, but once set it never
changes.

`OracleComp.CacheProvenance.update` extends the state with a ghost write log and a flag. Each
write appends its key and value to the log, tagged with whether the key had a target before the
step. The write sets the flag if that target holds of the value. Then on every reachable state
(`OracleComp.CacheProvenance.provenance_of_mem_support`):

* the cache is the initial cache together with the log, and the log writes each key once, never
  at an initially cached key;
* every tagged entry still has a target, and if that target holds of the entry's value, the flag
  is set.

Entries written before their key had a target are untagged and carry no claim. A step that both
sets a target and writes its key therefore does not set the flag.

`QueryImpl.withCaching` writes once, with a cache as its whole state
(`OracleComp.CacheProvenance.writesOnce_withCaching`); its targets can depend only on the cache.
Targets set by other parts of the state need a handler whose state holds them, as in a signing
oracle that fixes the targets of the positions it signs.

## Main definitions

* `OracleComp.CacheProvenance.WritesOnce so cache tgt written`: every step writes at most the one
  fresh entry `written` names, and keeps every target that is set.
* `OracleComp.CacheProvenance.update tgt written`: append each write to the log and test it
  against its key's target.
* `OracleComp.CacheProvenance.Provenance cache tgt c₀`: the invariant on the extended state.

## Main statements

* `OracleComp.CacheProvenance.provenance_of_mem_support`: every reachable state of the extended
  handler satisfies `Provenance`.
* `OracleComp.CacheProvenance.writesOnce_withCaching`: a cached handler writes once.
-/

public section

open OracleSpec

namespace OracleComp.CacheProvenance

variable {ι κ σ : Type} {spec : OracleSpec ι} {C : OracleSpec κ}

/-- A log entry: the key, the value written, and whether the key had a target when written. -/
abbrev Entry (C : OracleSpec κ) := (k : κ) × (C.Range k × Bool)

/-- Whether the target `P`, if there is one, holds of `v`. -/
@[expose] def hit {k : κ} : Option (C.Range k → Bool) → C.Range k → Bool
  | some P, v => P v
  | none, _ => false

/-- Every step of `so` either leaves the cache unchanged or writes the value `v` at a key `k` that
was not cached, as `written` names; and every target that is set stays the same. -/
structure WritesOnce [DecidableEq κ] (so : QueryImpl spec (StateT σ ProbComp))
    (cache : σ → C.QueryCache)
    (tgt : σ → (k : κ) → Option (C.Range k → Bool))
    (written : (t : ι) → σ → spec.Range t → σ → Option ((k : κ) × C.Range k)) : Prop where
  /-- A step that writes nothing leaves the cache unchanged. -/
  cache_eq_of_none : ∀ t s z, z ∈ support ((so t).run s) → written t s z.1 z.2 = none →
    cache z.2 = cache s
  /-- A step that writes `v` at `k` writes it at an uncached key, and nothing else. -/
  cache_eq_of_some : ∀ t s z, z ∈ support ((so t).run s) → ∀ k v,
    written t s z.1 z.2 = some ⟨k, v⟩ → cache s k = none ∧ cache z.2 = (cache s).cacheQuery k v
  /-- A target that is set stays the same. -/
  frozen : ∀ t s z, z ∈ support ((so t).run s) → ∀ k P, tgt s k = some P → tgt z.2 k = some P

/-- Append each write to the log, tagged with whether its key had a target before the step, and
set the flag if that target holds of the value written. -/
@[expose] def update (tgt : σ → (k : κ) → Option (C.Range k → Bool))
    (written : (t : ι) → σ → spec.Range t → σ → Option ((k : κ) × C.Range k))
    (t : ι) (s : σ) (u : spec.Range t) (s' : σ) (q : List (Entry C) × Bool) :
    List (Entry C) × Bool :=
  match written t s u s' with
  | none => q
  | some ⟨k, v⟩ => (q.1 ++ [⟨k, (v, (tgt s k).isSome)⟩], q.2 || hit (tgt s k) v)

/-- The provenance invariant on a state `s` with log `log` and flag `flag`, from the initial cache
`c₀`. -/
structure Provenance [DecidableEq κ] (cache : σ → C.QueryCache)
    (tgt : σ → (k : κ) → Option (C.Range k → Bool)) (c₀ : C.QueryCache)
    (st : σ × List (Entry C) × Bool) : Prop where
  /-- The cache holds the initial entries and the logged ones. -/
  cache_eq_some_iff : ∀ k v, cache st.1 k = some v ↔
    c₀ k = some v ∨ ∃ b, (⟨k, (v, b)⟩ : Entry C) ∈ st.2.1
  /-- The log writes each key once. -/
  nodup : (st.2.1.map Sigma.fst).Nodup
  /-- The log writes only keys that were not initially cached. -/
  fresh : ∀ e ∈ st.2.1, c₀ e.1 = none
  /-- A tagged entry still has a target. -/
  tagged : ∀ e ∈ st.2.1, e.2.2 = true → (tgt st.1 e.1).isSome
  /-- A tagged entry whose target holds of its value has set the flag. -/
  flagged : ∀ e ∈ st.2.1, e.2.2 = true → ∀ P, tgt st.1 e.1 = some P → P e.2.1 = true →
    st.2.2 = true

variable [DecidableEq κ] {so : QueryImpl spec (StateT σ ProbComp)} {cache : σ → C.QueryCache}
  {tgt : σ → (k : κ) → Option (C.Range k → Bool)}
  {written : (t : ι) → σ → spec.Range t → σ → Option ((k : κ) × C.Range k)}

/-- One step of the extended handler preserves the provenance invariant. -/
theorem WritesOnce.preservesInv (law : WritesOnce so cache tgt written) (c₀ : C.QueryCache) :
    (so.extendState (update tgt written)).PreservesInv (Provenance cache tgt c₀) := by
  rintro t ⟨s, log, flag⟩ inv z hz
  obtain ⟨base, hq⟩ := (QueryImpl.mem_support_extendState_run_iff _ _ _ _ _).1 hz
  clear hz
  obtain ⟨u, s', log', flag'⟩ := z
  simp only at base hq ⊢
  have keep (k : κ) (P) (h : tgt s k = some P) : tgt s' k = some P :=
    law.frozen t s (u, s') base k P h
  have targets (e : Entry C) (he : e ∈ log) (tag : e.2.2 = true) :
      ∃ P, tgt s e.1 = some P ∧ tgt s' e.1 = some P := by
    obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp (inv.tagged e he tag)
    exact ⟨P, hP, keep _ P hP⟩
  cases hw : written t s u s' with
  | none =>
    simp only [update, hw, Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    have same : cache s' = cache s := law.cache_eq_of_none t s (u, s') base hw
    refine ⟨fun k v => by dsimp only; rw [same]; exact inv.cache_eq_some_iff k v, inv.nodup,
      inv.fresh, fun e he tag => ?_, fun e he tag P hP ok => ?_⟩
    · obtain ⟨P, -, hP⟩ := targets e he tag
      simp [hP]
    · obtain ⟨P', h, h'⟩ := targets e he tag
      obtain rfl : P' = P := Option.some_inj.mp (h'.symm.trans hP)
      exact inv.flagged e he tag P' h ok
  | some kv =>
    obtain ⟨k, v⟩ := kv
    obtain ⟨cold, hcache⟩ := law.cache_eq_of_some t s (u, s') base k v hw
    replace hcache : cache s' = (cache s).cacheQuery k v := hcache
    simp only [update, hw, Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    have notInit : c₀ k = none := by
      cases h : c₀ k with
      | none => rfl
      | some w => simp [(inv.cache_eq_some_iff k w).2 (.inl h)] at cold
    have notLogged : ∀ e ∈ log, e.1 ≠ k := by
      rintro ⟨k', v', b⟩ he rfl
      simp [(inv.cache_eq_some_iff k' v').2 (.inr ⟨b, he⟩)] at cold
    refine ⟨fun k' v' => ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [hcache]
      by_cases e : k' = k
      · subst e
        simp only [QueryCache.cacheQuery_self, notInit, reduceCtorEq, false_or, List.mem_append,
          List.mem_singleton, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and]
        constructor
        · rintro ⟨⟩
          exact ⟨_, .inr ⟨rfl, rfl⟩⟩
        · rintro ⟨b, he | ⟨rfl, -⟩⟩
          · exact (notLogged _ he rfl).elim
          · rfl
      · rw [QueryCache.cacheQuery_of_ne _ _ e, inv.cache_eq_some_iff]
        simp only [List.mem_append, List.mem_singleton, Sigma.mk.injEq, e, false_and, or_false]
    · rw [List.map_append, List.map_singleton]
      refine inv.nodup.append (List.nodup_singleton _) (List.disjoint_singleton.mpr fun h => ?_)
      obtain ⟨e, he, hk⟩ := List.mem_map.mp h
      exact notLogged e he hk
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact inv.fresh e he
      · obtain rfl := List.mem_singleton.mp he
        exact notInit
    · intro e he tag
      rcases List.mem_append.mp he with he | he
      · obtain ⟨P, -, hP⟩ := targets e he tag
        simp [hP]
      · obtain rfl := List.mem_singleton.mp he
        obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp tag
        simp [keep k P hP]
    · intro e he tag P hP ok
      rcases List.mem_append.mp he with he | he
      · obtain ⟨P', h, h'⟩ := targets e he tag
        obtain rfl : P' = P := Option.some_inj.mp (h'.symm.trans hP)
        have old : flag = true := inv.flagged e he tag P' h ok
        change (flag || _) = true
        rw [old, Bool.true_or]
      · obtain rfl := List.mem_singleton.mp he
        obtain ⟨P', h⟩ := Option.isSome_iff_exists.mp tag
        obtain rfl : P' = P := Option.some_inj.mp ((keep k P' h).symm.trans hP)
        simp [hit, h, ok]

/-- **Cache provenance.** Run `oa` with `so` extended by `update tgt written`, from a state `s₀`
with an empty log and a clear flag. Every reachable final state satisfies `Provenance` from the
initial cache `cache s₀`. -/
theorem provenance_of_mem_support {α : Type} (law : WritesOnce so cache tgt written)
    (oa : OracleComp spec α) (s₀ : σ) :
    ∀ z ∈ support ((simulateQ (so.extendState (update tgt written)) oa).run (s₀, [], false)),
      Provenance cache tgt (cache s₀) z.2 :=
  simulateQ_run_preservesInv _ _ (law.preservesInv (cache s₀)) oa (s₀, [], false)
    ⟨fun _ _ => by simp, by simp, by simp, by simp, by simp⟩

/-- A cached handler writes each missed query to its cache and nothing else. Its targets are
functions of the cache that stay the same once set. -/
theorem writesOnce_withCaching [DecidableEq ι] (so : QueryImpl spec ProbComp)
    (tgt : spec.QueryCache → (t : ι) → Option (spec.Range t → Bool))
    (frozen : ∀ c t u k P, c t = none → tgt c k = some P → tgt (c.cacheQuery t u) k = some P) :
    WritesOnce so.withCaching id tgt
      (fun t c u _ => if (c t).isNone then some ⟨t, u⟩ else none) where
  cache_eq_of_none t c z hz hw := by
    cases h : c t with
    | none => simp [h] at hw
    | some w =>
      rw [QueryImpl.withCaching_run_some so h] at hz
      simp_all
  cache_eq_of_some t c z hz k v hw := by
    cases h : c t with
    | some w => simp [h] at hw
    | none =>
      simp only [h, Option.isNone_none, ite_true, Option.some.injEq] at hw
      obtain ⟨rfl, hv⟩ := Sigma.mk.inj_iff.mp hw
      obtain rfl := eq_of_heq hv
      rw [QueryImpl.withCaching_run_none so h] at hz
      rw [support_map] at hz
      obtain ⟨u, -, rfl⟩ := hz
      exact ⟨h, rfl⟩
  frozen t c z hz k P hP := by
    cases h : c t with
    | some w =>
      rw [QueryImpl.withCaching_run_some so h] at hz
      simp_all
    | none =>
      rw [QueryImpl.withCaching_run_none so h] at hz
      rw [support_map] at hz
      obtain ⟨u, -, rfl⟩ := hz
      exact frozen c t u k P h hP

end OracleComp.CacheProvenance
