/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.CachePartial
import PolyFun.PFunctor.Handler.Hint

/-!
# A common cache for caches with the same hint

This file is about a family of caches `cache : T → spec.QueryCache`, called histories, and a
labelling `hint : T → H`. A decoder that sees only the hint can
choose a cache `replay h` that extends every cache with hint `h` exactly when any two caches with
the same hint agree at every input where both have an answer
(`OracleSpec.QueryCache.exists_hint_upperBound_iff`).
-/

public section

namespace OracleSpec.QueryCache

variable {ι T H : Type*} {spec : OracleSpec ι}

/-- There is a map `replay : H → spec.QueryCache` with `cache t ≤ replay (hint t)` for every `t`
exactly when any two caches with the same hint agree at every input where both have an answer.
A hint value that no `t` has may map to any cache, for example the empty one. -/
theorem exists_hint_upperBound_iff (cache : T → spec.QueryCache) (hint : T → H) :
    (∃ replay : H → spec.QueryCache, ∀ t, cache t ≤ replay (hint t)) ↔
      ∀ t t', hint t = hint t' → ∀ q b b', cache t q = some b →
        cache t' q = some b' → b = b' := by
  refine Iff.trans ?_ (PFunctor.Handler.Hint.exists_preservesSettled_iff
    (P := spec.toPFunctor) (fun t => (cache t).toPartialImpl.toHandler) hint)
  constructor
  · rintro ⟨replay, extendsCache⟩
    exact ⟨fun s => (replay s).toPartialImpl.toHandler, fun t _ _ hb => extendsCache t hb⟩
  · rintro ⟨d, hd⟩
    exact ⟨fun s => ofFn (d s), fun t q b hb => hd t q b hb⟩

end OracleSpec.QueryCache
