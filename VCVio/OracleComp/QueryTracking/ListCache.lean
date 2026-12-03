/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.CachingOracle

/-!
# Association-list representation of an oracle cache

This file defines `QueryImpl.ListCache.handler draw`, a version of the caching transformer
`draw.withCaching` for a single function oracle `D →ₒ R` whose cache is an association list
`List (D × R)` instead of a `QueryCache`. The first binding of each key is its cached answer, and
later bindings of the same key are ignored. On a query `d` the handler looks `d` up in the list.
On a hit it returns the first bound answer without running `draw`. On a miss it runs `draw d`,
adds the binding `(d, r)` at the front of the list, and returns `r`: new bindings come first.

`QueryImpl.ListCache.decode` reads a list as a `QueryCache`. For every program, including one that
chooses each query from earlier answers, and every initial list, including lists with repeated
keys, decoding the final list of a `handler draw` run gives the run of `draw.withCaching` from the
decoded cache, with the same outputs.

## Main definitions

* `QueryImpl.ListCache.decode`: the `QueryCache` whose answer at `d` is the first binding of `d`.
* `QueryImpl.ListCache.handler draw`: answers repeated queries from an association list and
  forwards new queries to `draw`. Run it as `(simulateQ (handler draw) program).run cache`.

## Main statements

* `QueryImpl.ListCache.local_projection`: one step of `handler draw` followed by `decode` is one
  step of `draw.withCaching` from the decoded cache.
* `QueryImpl.ListCache.adaptive_projection`: the same holds for a whole run of any program.
-/

public section

universe u v

open OracleComp OracleSpec

namespace QueryImpl.ListCache

variable {D R : Type u} [DecidableEq D]

/-- Read an association list as a query cache: the cached answer at `q` is the first binding of `q`
in the list, and `q` is uncached when the list has no binding for it. -/
@[expose]
def decode (cache : List (D × R)) : (D →ₒ R).QueryCache :=
  QueryCache.ofFn fun q => cache.lookup q

@[simp] theorem decode_nil : decode ([] : List (D × R)) = ∅ := by
  ext q
  simp only [decode, QueryCache.ofFn_apply, List.lookup_nil, QueryCache.empty_apply]

@[simp] theorem decode_cons (cache : List (D × R)) (d : D) (r : R) :
    decode ((d, r) :: cache) = (decode cache).cacheQuery d r := by
  ext q
  by_cases h : q = d
  · subst q; simp [decode]
  · simp [decode, List.lookup_cons, beq_eq_false_iff_ne.mpr h, h, QueryCache.cacheQuery_of_ne]

/-- The caching transformer `draw.withCaching` with an association list as the cache. The handler
keeps a state of type `List (D × R)`. On a query `d` whose key is bound, it returns the first bound
answer and leaves the list unchanged. Otherwise it runs `draw d` to get `r`, adds `(d, r)` at the
front of the list, and returns `r`. `adaptive_projection` relates its runs to those of
`draw.withCaching`. -/
@[expose, simps]
def handler {m : Type u → Type v} [Monad m]
    (draw : QueryImpl (D →ₒ R) m) : QueryImpl (D →ₒ R) (StateT (List (D × R)) m) where
  toFun d cache := match cache.lookup d with
    | some r => pure (r, cache)
    | none => (fun r => (r, (d, r) :: cache)) <$> draw d

/-- One query: running `handler draw d` from the list `cache` and decoding the final list gives
the run of `draw.withCaching d` from `decode cache`, with the same answer. -/
theorem local_projection {m : Type u → Type v} [Monad m] [LawfulMonad m]
    (draw : QueryImpl (D →ₒ R) m) (d : D) (cache : List (D × R)) :
    Prod.map id decode <$> handler draw d cache =
      draw.withCaching d (decode cache) := by
  change _ = (draw.withCaching d).run (decode cache)
  cases h : cache.lookup d with
  | none =>
      erw [QueryImpl.withCaching_run_none draw (show decode cache d = none from h)]
      simp only [handler_apply, h, Functor.map_map, Prod.map_apply, id_eq, decode_cons]
  | some r =>
      erw [QueryImpl.withCaching_run_some draw (show decode cache d = some r from h)]
      simp only [handler_apply, h, map_pure]
      rfl

/-- A whole run: for every program, running it with `handler draw` from the list `cache` and
decoding the final list gives the run with `draw.withCaching` from `decode cache`, with the same
output. -/
theorem adaptive_projection {m : Type u → Type v} [Monad m] [LawfulMonad m]
    (draw : QueryImpl (D →ₒ R) m) {A : Type u}
    (program : OracleComp (D →ₒ R) A) (cache : List (D × R)) :
    Prod.map id decode <$> (simulateQ (handler draw) program).run cache =
      (simulateQ draw.withCaching program).run (decode cache) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ decode (local_projection draw) program cache

end QueryImpl.ListCache
