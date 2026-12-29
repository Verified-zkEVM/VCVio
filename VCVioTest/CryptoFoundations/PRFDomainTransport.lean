/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import VCVio.CryptoFoundations.PRF.DomainTransport

/-!
# Native PRF input transport controls

Two reads at the same input use one cached pair. An unrelated preprogrammed
cache entry lies outside the embedding. The native run projects back to the small cache.
-/

public section
namespace PRFDomainTransportProbe
open OracleComp OracleSpec PRFScheme.DomainTransport

/-- Correlated observations of the same cached response, with private sampling between calls. -/
@[expose] def program : OracleComp (PRFScheme.PRFOracleSpec Bool (Bool × Bool)) (Bool × Bool) := do
  let first ← PRFScheme.functionQuery false
  let _ ← (PRFScheme.PRFOracleSpec Bool (Bool × Bool)).query (.inl 1)
  let second ← PRFScheme.functionQuery false
  pure (first.1, !second.1)

/-- The repeated read observes the same first bit after the intervening uniform query. -/
private theorem repeated_read {x y : Bool}
    (h : (x, y) ∈ support ((simulateQ PRFScheme.prfIdealQueryImpl program).run' ∅)) :
    y = !x := by
  simp only [program, StateT.run'_eq, simulateQ_bind, simulateQ_pure,
    PRFScheme.simulateQ_prfIdealQueryImpl_functionQuery, simulateQ_spec_query,
    StateT.run_bind, StateT.run_pure, randomOracle.run_eq, QueryCache.empty_apply] at h
  simp [PRFScheme.prfIdealQueryImpl, OracleSpec.romImpl, unifFwdImpl] at h
  aesop

/-- A fixed complete response programmed at a coordinate outside the embedding. -/
@[expose] def cache : ((Bool ⊕ Unit) →ₒ (Bool × Bool)).QueryCache :=
  QueryCache.ofFn fun input => if input = Sum.inr () then some (true, false) else none

/-- The outside entry contributes nothing to the pulled-back cache. -/
theorem cache_pullback_empty : pullbackCache Sum.inl cache = ∅ := by
  ext input
  simp [pullbackCache, cache]

/-- Entire output and complete in-image cache agree, including the repeated pair response. -/
theorem native_ideal_run :
    Prod.map id (pullbackCache Sum.inl) <$>
        (simulateQ PRFScheme.prfIdealQueryImpl
          (simulateQ (inputMap (Sum.inl : Bool → Bool ⊕ Unit)) program)).run cache =
      (simulateQ PRFScheme.prfIdealQueryImpl program).run ∅ := by
  rw [ideal_run Sum.inl Sum.inl_injective, cache_pullback_empty]

/-- Input transport charges both function calls, even though they use the same cached input. -/
theorem two_function_calls :
    IsQueryBoundP (simulateQ (inputMap (Sum.inl : Bool → Bool ⊕ Unit)) program)
      (fun query => query.isRight = true) 2 := by
  rw [functionQuery_bound_iff]
  simp [program, PRFScheme.functionQuery, isQueryBoundP_query_bind_iff]

/-- Cache reuse does not lower the pathwise function-query count to one. -/
theorem not_one_function_call :
    ¬ IsQueryBoundP (simulateQ (inputMap (Sum.inl : Bool → Bool ⊕ Unit)) program)
      (fun query => query.isRight = true) 1 := by
  rw [functionQuery_bound_iff]
  simp [program, PRFScheme.functionQuery, isQueryBoundP_query_bind_iff]

/-- An input map that identifies two distinct coordinates breaks the cache update identity. -/
private theorem noninjective_cache_update :
    pullbackCache (fun _ : Bool => ()) (((∅ : (Unit →ₒ Bool).QueryCache).cacheQuery () true)) ≠
      ((∅ : (Bool →ₒ Bool).QueryCache).cacheQuery false true) := by
  intro heq
  have different := congrArg (fun c : (Bool →ₒ Bool).QueryCache => c true) heq
  simp [pullbackCache] at different

end PRFDomainTransportProbe
