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
oracle `C` inside its state. The state also carries *targets*: a key `k` may have a target
predicate `tgt s k` on its answers. Suppose that from every state satisfying an invariant `I`,
each step only adds cache entries and keeps every target that is set
(`OracleComp.CacheProvenance.KeepsEntries`). A step may write any number of entries, and it may
set new targets.

The provenance of an entry is recorded per key, in two more parts of the state that the handler
maintains (`OracleComp.CacheProvenance.ProvenanceStep`):

* a tag `tag s k`: `none` while `k` has not been written during the run, and `some b` once it
  has, where `b` says whether `k` had a target just before the step that wrote it;
* a flag `flag s`, which stays set once set, and is set by every step that writes a key whose
  target, before the step, holds of the value written.

On every reachable state (`OracleComp.CacheProvenance.provenance_of_mem_support`) the cache
extends the initial cache, and a key is tagged exactly when it was written during the run. Every
entry written while its key had a target has set the flag if that target holds. In particular, a
key whose target is set from the start and whose value written during the run satisfies it has
set the flag (`OracleComp.CacheProvenance.flag_of_mem_support`). Entries written before their key
had a target, including those written by the step that sets the target, are tagged `some false`
and carry no claim.

The tag and the flag are read through lenses, so a handler can keep them in its own state and
prove `ProvenanceStep` for it. In particular the flag lens may be a ghost flag the handler already
keeps: `flag_mono` and `flag_hit` are then the two facts to check about it, and the conclusions
apply to that flag directly. A handler with a ghost flag but no tags gets them
from `extendState` with an update whose tag part is `OracleComp.CacheProvenance.tagUpdate`
(`OracleComp.CacheProvenance.KeepsEntries.provenanceStep_extendState_of_tag`); only the two flag
laws remain to check. `extendState` with `OracleComp.CacheProvenance.ghostUpdate` adds both a tag
and a flag to any handler that keeps its entries
(`OracleComp.CacheProvenance.KeepsEntries.provenanceStep_extendState`). `QueryImpl.withCaching`
keeps its entries (`OracleComp.CacheProvenance.keepsEntries_withCaching`).

## Main definitions

* `OracleComp.CacheProvenance.KeepsEntries so I cache tgt`: on `I`-states, every step keeps every
  cache entry and every target that is set, and preserves `I`.
* `OracleComp.CacheProvenance.ProvenanceStep so I cache tgt tag flag`: moreover, every step tags
  the keys it writes and sets the flag when a write hits its target.
* `OracleComp.CacheProvenance.Provenance`: the invariant on a state.
* `OracleComp.CacheProvenance.tagUpdate cache tgt`: the tag update of one step.
* `OracleComp.CacheProvenance.ghostUpdate cache tgt`: the tag and flag updates, for `extendState`.

## Main statements

* `OracleComp.CacheProvenance.provenance_of_mem_support`: every reachable state satisfies
  `Provenance`.
* `OracleComp.CacheProvenance.flag_of_mem_support`: a key written during the run, whose initial
  target holds of its value, has set the flag.
* `OracleComp.CacheProvenance.KeepsEntries.provenanceStep_extendState`: `ghostUpdate` makes a
  handler that keeps its entries satisfy `ProvenanceStep`.
* `OracleComp.CacheProvenance.KeepsEntries.provenanceStep_extendState_of_tag`: the same with the
  tags from `tagUpdate` and a flag of the handler's own.
* `OracleComp.CacheProvenance.keepsEntries_withCaching`: a cached handler keeps its entries.
-/

public section

open OracleSpec

namespace OracleComp.CacheProvenance

variable {ι κ σ : Type} {spec : OracleSpec ι} {C : OracleSpec κ}

/-- From every state satisfying `I`, every step of `so` preserves `I`, keeps every cache entry,
and keeps every target that is set. A step may add any number of entries and set new targets. -/
structure KeepsEntries (so : QueryImpl spec (StateT σ ProbComp)) (I : σ → Prop)
    (cache : σ → C.QueryCache) (tgt : σ → (k : κ) → Option (C.Range k → Bool)) : Prop where
  /-- Every step preserves `I`. -/
  preserves : so.PreservesInv I
  /-- A cached entry stays. -/
  cache_mono : ∀ t s, I s → ∀ z ∈ support ((so t).run s), ∀ k v, cache s k = some v →
    cache z.2 k = some v
  /-- A target that is set stays the same. -/
  frozen : ∀ t s, I s → ∀ z ∈ support ((so t).run s), ∀ k P, tgt s k = some P →
    tgt z.2 k = some P

/-- A handler that keeps its entries and moreover maintains the tag `tag` and the flag `flag`.
Every step tags each key it writes with whether the key had a target before the step. It leaves
the other tags alone. It keeps the flag once set, and sets it when a write hits the key's
target. -/
structure ProvenanceStep (so : QueryImpl spec (StateT σ ProbComp)) (I : σ → Prop)
    (cache : σ → C.QueryCache) (tgt : σ → (k : κ) → Option (C.Range k → Bool))
    (tag : σ → κ → Option Bool) (flag : σ → Bool) : Prop
    extends KeepsEntries so I cache tgt where
  /-- A key written by the step is tagged with whether it had a target before the step. -/
  tag_write : ∀ t s, I s → ∀ z ∈ support ((so t).run s), ∀ k v, cache s k = none →
    cache z.2 k = some v → tag z.2 k = some (tgt s k).isSome
  /-- A key the step does not write keeps its tag. -/
  tag_keep : ∀ t s, I s → ∀ z ∈ support ((so t).run s), ∀ k,
    (cache s k).isNone = (cache z.2 k).isNone → tag z.2 k = tag s k
  /-- The flag stays set. -/
  flag_mono : ∀ t s, I s → ∀ z ∈ support ((so t).run s), flag s = true → flag z.2 = true
  /-- A write that satisfies its key's target, as it was before the step, sets the flag. -/
  flag_hit : ∀ t s, I s → ∀ z ∈ support ((so t).run s), ∀ k v P, cache s k = none →
    cache z.2 k = some v → tgt s k = some P → P v = true → flag z.2 = true

/-- The provenance invariant on a state `s`, relative to the cache `c₀` and the targets `tgt₀` at
the start of the run. -/
structure Provenance (I : σ → Prop) (cache : σ → C.QueryCache)
    (tgt : σ → (k : κ) → Option (C.Range k → Bool)) (tag : σ → κ → Option Bool)
    (flag : σ → Bool) (c₀ : C.QueryCache) (tgt₀ : (k : κ) → Option (C.Range k → Bool))
    (s : σ) : Prop where
  /-- The handler's invariant holds. -/
  inv : I s
  /-- The initial entries stay. -/
  init_mono : ∀ k v, c₀ k = some v → cache s k = some v
  /-- A key is tagged exactly when it was written during the run. -/
  isSome_tag : ∀ k, (tag s k).isSome ↔ c₀ k = none ∧ (cache s k).isSome
  /-- The initial targets stay. -/
  kept : ∀ k P, tgt₀ k = some P → tgt s k = some P
  /-- A key tagged `true` has a target. -/
  tagged : ∀ k, tag s k = some true → (tgt s k).isSome
  /-- A key tagged `false` had no target at the start. -/
  untagged : ∀ k, tag s k = some false → tgt₀ k = none
  /-- A key tagged `true` whose value satisfies its target has set the flag. -/
  flagged : ∀ k v P, tag s k = some true → cache s k = some v → tgt s k = some P →
    P v = true → flag s = true

variable {so : QueryImpl spec (StateT σ ProbComp)} {I : σ → Prop} {cache : σ → C.QueryCache}
  {tgt : σ → (k : κ) → Option (C.Range k → Bool)} {tag : σ → κ → Option Bool} {flag : σ → Bool}

/-- One step of a handler that maintains provenance preserves the provenance invariant. -/
theorem ProvenanceStep.preservesInv (law : ProvenanceStep so I cache tgt tag flag)
    (c₀ : C.QueryCache) (tgt₀ : (k : κ) → Option (C.Range k → Bool)) :
    so.PreservesInv (Provenance I cache tgt tag flag c₀ tgt₀) := by
  intro t s inv z hz
  have mono := law.cache_mono t s inv.inv z hz
  have keep := law.frozen t s inv.inv z hz
  have cases (k : κ) : (cache s k = none ∧ (cache z.2 k).isSome) ∨
      (cache s k).isNone = (cache z.2 k).isNone := by
    cases h : cache s k with
    | some v => simp [mono k v h]
    | none => cases cache z.2 k <;> simp
  refine ⟨law.preserves t s inv.inv z hz, fun k v h => mono k v (inv.init_mono k v h),
    fun k => ?_, fun k P h => keep k P (inv.kept k P h), fun k h => ?_, fun k h => ?_,
    fun k v P h hv hP ok => ?_⟩
  · rcases cases k with ⟨cold, hot⟩ | same
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hot
      have : c₀ k = none := by
        cases h : c₀ k with
        | none => rfl
        | some w => simp [inv.init_mono k w h] at cold
      simp [law.tag_write t s inv.inv z hz k v cold hv, this, hv]
    · rw [law.tag_keep t s inv.inv z hz k same, inv.isSome_tag]
      cases h1 : cache s k <;> cases h2 : cache z.2 k <;> simp_all
  · rcases cases k with ⟨cold, hot⟩ | same
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hot
      rw [law.tag_write t s inv.inv z hz k v cold hv, Option.some_inj] at h
      obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp h
      simp [keep k P hP]
    · rw [law.tag_keep t s inv.inv z hz k same] at h
      obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp (inv.tagged k h)
      simp [keep k P hP]
  · rcases cases k with ⟨cold, hot⟩ | same
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hot
      rw [law.tag_write t s inv.inv z hz k v cold hv, Option.some_inj] at h
      cases h0 : tgt₀ k with
      | none => rfl
      | some P => simp [inv.kept k P h0] at h
    · rw [law.tag_keep t s inv.inv z hz k same] at h
      exact inv.untagged k h
  · rcases cases k with ⟨cold, -⟩ | same
    · rw [law.tag_write t s inv.inv z hz k v cold hv, Option.some_inj] at h
      obtain ⟨P', hP'⟩ := Option.isSome_iff_exists.mp h
      obtain rfl : P' = P := Option.some_inj.mp ((keep k P' hP').symm.trans hP)
      exact law.flag_hit t s inv.inv z hz k v P' cold hv hP' ok
    · rw [law.tag_keep t s inv.inv z hz k same] at h
      obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp ((inv.isSome_tag k).mp (by simp [h])).2
      obtain rfl : v' = v := Option.some_inj.mp ((mono k v' hv').symm.trans hv)
      obtain ⟨P', hP'⟩ := Option.isSome_iff_exists.mp (inv.tagged k h)
      obtain rfl : P' = P := Option.some_inj.mp ((keep k P' hP').symm.trans hP)
      exact law.flag_mono t s inv.inv z hz (inv.flagged k v' P' h hv' hP' ok)

/-- **Cache provenance.** Run `oa` with a handler that maintains provenance, from a state `s₀`
satisfying `I` in which no key is tagged. Every reachable final state satisfies `Provenance`
relative to the initial cache and the initial targets. -/
theorem provenance_of_mem_support {α : Type} (law : ProvenanceStep so I cache tgt tag flag)
    (oa : OracleComp spec α) (s₀ : σ) (start : I s₀) (untouched : ∀ k, tag s₀ k = none) :
    ∀ z ∈ support ((simulateQ so oa).run s₀),
      Provenance I cache tgt tag flag (cache s₀) (tgt s₀) z.2 :=
  simulateQ_run_preservesInv _ _ (law.preservesInv (cache s₀) (tgt s₀)) oa s₀
    ⟨start, fun _ _ h => h, fun k => by simp [untouched k], fun _ _ h => h,
      fun k h => by simp [untouched k] at h, fun k h => by simp [untouched k] at h,
      fun k _ _ h => by simp [untouched k] at h⟩

/-- **A hit on a target set from the start.** Run `oa` with a handler that maintains provenance,
from a state `s₀` satisfying `I` in which no key is tagged. If a key that was not cached at the
start ends with a value that satisfies its initial target, the flag is set. -/
theorem flag_of_mem_support {α : Type} (law : ProvenanceStep so I cache tgt tag flag)
    (oa : OracleComp spec α) (s₀ : σ) (start : I s₀) (untouched : ∀ k, tag s₀ k = none)
    (z : α × σ) (hz : z ∈ support ((simulateQ so oa).run s₀)) {k : κ} {v : C.Range k}
    {P : C.Range k → Bool} (hv : cache z.2 k = some v) (fresh : cache s₀ k = none)
    (hP : tgt s₀ k = some P) (ok : P v = true) : flag z.2 = true := by
  have inv := provenance_of_mem_support law oa s₀ start untouched z hz
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((inv.isSome_tag k).mpr ⟨fresh, by simp [hv]⟩)
  cases b with
  | false => simp [inv.untagged k hb] at hP
  | true => exact inv.flagged k v P hb hv (inv.kept k P hP) ok

/-- The tags after one step from `s` to `s'`: a key written by the step is tagged with whether
it had a target in `s`. Every other key keeps its tag in `tags`. -/
@[expose] def tagUpdate (cache : σ → C.QueryCache)
    (tgt : σ → (k : κ) → Option (C.Range k → Bool)) (s s' : σ) (tags : κ → Option Bool) :
    κ → Option Bool :=
  fun k => if cache s k = none ∧ (cache s' k).isSome then some (tgt s k).isSome else tags k

open scoped Classical in
/-- The tag and flag updates of one step from `s` to `s'`. The tags follow `tagUpdate`. The flag
is set if a written value satisfies its key's target in `s`. -/
@[expose] noncomputable def ghostUpdate (cache : σ → C.QueryCache)
    (tgt : σ → (k : κ) → Option (C.Range k → Bool)) (t : ι) (s : σ) (_ : spec.Range t) (s' : σ)
    (q : (κ → Option Bool) × Bool) : (κ → Option Bool) × Bool :=
  (tagUpdate cache tgt s s' q.1,
    q.2 || decide (∃ k v P, cache s k = none ∧ cache s' k = some v ∧ tgt s k = some P ∧
      P v = true))

/-- **Tags added to a handler with its own flag.** Let `so` keep its entries, and extend its
state by `aux`, whose tag part `tagOf` follows `tagUpdate`. The flag may be any lens on the
extended state, for instance a ghost flag of the handler. If it satisfies the two flag laws, the
extended handler maintains provenance. -/
theorem KeepsEntries.provenanceStep_extendState_of_tag {Q : Type}
    (law : KeepsEntries so I cache tgt) (aux : (t : ι) → σ → spec.Range t → σ → Q → Q)
    (tagOf : Q → κ → Option Bool) (flag : σ × Q → Bool)
    (htag : ∀ t s u s' q, tagOf (aux t s u s' q) = tagUpdate cache tgt s s' (tagOf q))
    (flag_mono : ∀ t s, I s.1 → ∀ z ∈ support ((so.extendState aux t).run s), flag s = true →
      flag z.2 = true)
    (flag_hit : ∀ t s, I s.1 → ∀ z ∈ support ((so.extendState aux t).run s), ∀ k v P,
      cache s.1 k = none → cache z.2.1 k = some v → tgt s.1 k = some P → P v = true →
      flag z.2 = true) :
    ProvenanceStep (so.extendState aux) (fun s => I s.1) (fun s => cache s.1) (fun s => tgt s.1)
      (fun s => tagOf s.2) flag := by
  have base (t) (s : σ × Q) (z) (hz : z ∈ support ((so.extendState aux t).run s)) :
      (z.1, z.2.1) ∈ support ((so t).run s.1) ∧ z.2.2 = aux t s.1 z.1 z.2.1 s.2 :=
    (QueryImpl.mem_support_extendState_run_iff _ _ _ _ _).1 hz
  refine ⟨⟨fun t s hs z hz => law.preserves t s.1 hs _ (base t s z hz).1,
    fun t s hs z hz => law.cache_mono t s.1 hs _ (base t s z hz).1,
    fun t s hs z hz => law.frozen t s.1 hs _ (base t s z hz).1⟩, ?_, ?_, flag_mono, flag_hit⟩
  · intro t s hs z hz k v cold hv
    simp [(base t s z hz).2, htag, tagUpdate, cold, hv]
  · intro t s hs z hz k same
    have : ¬ (cache s.1 k = none ∧ (cache z.2.1 k).isSome) := by
      rintro ⟨cold, hot⟩
      simp [cold, ← Option.not_isSome, hot] at same
    simp [(base t s z hz).2, htag, tagUpdate, this]

/-- A handler that keeps its entries maintains provenance once `ghostUpdate` adds the tag and the
flag to its state. -/
theorem KeepsEntries.provenanceStep_extendState (law : KeepsEntries so I cache tgt) :
    ProvenanceStep (so.extendState (ghostUpdate cache tgt)) (fun s => I s.1)
      (fun s => cache s.1) (fun s => tgt s.1) (fun s => s.2.1) (fun s => s.2.2) := by
  have base (t) (s : σ × (κ → Option Bool) × Bool) (z) (hz : z ∈ support
      ((so.extendState (ghostUpdate cache tgt) t).run s)) :
      z.2.2 = ghostUpdate cache tgt t s.1 z.1 z.2.1 s.2 :=
    ((QueryImpl.mem_support_extendState_run_iff _ _ _ _ _).1 hz).2
  refine law.provenanceStep_extendState_of_tag _ Prod.fst (fun s => s.2.2)
    (fun _ _ _ _ _ => rfl) (fun t s _ z hz h => ?_) (fun t s _ z hz k v P cold hv hP ok => ?_)
  · simp [base t s z hz, ghostUpdate, h]
  · simp only [base t s z hz, ghostUpdate, Bool.or_eq_true, decide_eq_true_eq]
    exact .inr ⟨k, v, P, cold, hv, hP, ok⟩

/-- A cached handler keeps its entries, for targets that depend only on the cache and stay the
same once set. -/
theorem keepsEntries_withCaching [DecidableEq ι] (so : QueryImpl spec ProbComp)
    (tgt : spec.QueryCache → (t : ι) → Option (spec.Range t → Bool))
    (frozen : ∀ c t u k P, c t = none → tgt c k = some P → tgt (c.cacheQuery t u) k = some P) :
    KeepsEntries so.withCaching (fun _ => True) id tgt where
  preserves _ _ _ _ _ := trivial
  cache_mono t c _ z hz k v hk := by
    cases h : c t with
    | some w =>
      rw [QueryImpl.withCaching_run_some so h] at hz
      simp_all
    | none =>
      rw [QueryImpl.withCaching_run_none so h, support_map] at hz
      obtain ⟨u, -, rfl⟩ := hz
      have : k ≠ t := by rintro rfl; simp [h] at hk
      simpa [QueryCache.cacheQuery_of_ne _ _ this] using hk
  frozen t c _ z hz k P hP := by
    cases h : c t with
    | some w =>
      rw [QueryImpl.withCaching_run_some so h] at hz
      simp_all
    | none =>
      rw [QueryImpl.withCaching_run_none so h, support_map] at hz
      obtain ⟨u, -, rfl⟩ := hz
      exact frozen c t u k P h hP

end OracleComp.CacheProvenance
