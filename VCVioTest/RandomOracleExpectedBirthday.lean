/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.OccupiedPolynomial
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Birthday bounds from the number of cache entries

The oracle takes bit strings of any length, so these examples fail if the bound asks for a finite
domain. The repeated read separates distinct addresses from requests: a bound on requests gives
`1 / 8` there. The two distinct reads attain their bound, so no smaller numerator is sound.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace VCVioTest.RandomOracleExpectedBirthday

/-- An oracle on bit strings of every length. -/
abbrev hash : OracleSpec (List Bool) := List Bool →ₒ Fin 8

/-- A budget on hash requests bounds the number of entries, whatever the private randomness. -/
example {α : Type} (p : OracleComp (unifSpec + hash) α) (q : ℕ)
    (h : IsQueryBoundP p (fun t => t.isRight = true) q) :
    Pr{let z ← (simulateQ hash.romImpl p).run ∅}[CacheHasCollision z.2] ≤
      (q.choose 2 : ℝ≥0∞) / (8 : ℕ) :=
  prEvent_romImpl_collision_le_choose (by simp) p q fun _ hz =>
    enncard_le_of_mem_support_run_unifFwdImpl_add_randomOracle h hz

-- The polynomial exists even when no finite enumeration of the addresses is available.
example {α : Type} (p : OracleComp (unifSpec + hash) α) :
    Pr{let z ← (simulateQ hash.romImpl p).run ∅}[CacheHasCollision z.2] ≤
      (Polynomial.hasseDeriv 2 (occupiedPolynomial p)).eval 1 / (8 : ℕ) :=
  prEvent_romImpl_collision_le_hasseDeriv p

example (p : OracleComp (unifSpec + ofFn (fun i : ℕ => Fin (i + 1))) Unit) :
    (Polynomial.derivative (occupiedPolynomial p)).eval 1 =
      expectedNewQueryCharge p ∅ (fun _ => 1) := by
  rw [← occupiedPolynomialFrom_empty, derivative_occupiedPolynomialFrom]

/-- The same address twice. -/
def readTwice : OracleComp hash (Fin 8) := do
  let _ ← hash.query [true]
  hash.query [true]

/-- Reading one address twice makes one entry and cannot collide. -/
example : Pr{let z ← (simulateQ hash.randomOracle readTwice).run ∅}[CacheHasCollision z.2] = 0 := by
  have h := prEvent_randomOracle_collision_le_choose (N := 8) (by simp) readTwice 1 fun z hz => by
    obtain ⟨u, rfl⟩ : ∃ u, (u, QueryCache.cacheQuery ∅ [true] u) = z := by
      simpa [readTwice] using hz
    exact (QueryCache.enncard_cacheQuery_le _ _ _).trans (by simp)
  simpa using h

/-- The same address twice, for a client that may also draw private coins. -/
def readTwiceWithCoins : OracleComp (unifSpec + hash) (Fin 8) := do
  let _ ← (unifSpec + hash).query (.inr [true])
  (unifSpec + hash).query (.inr [true])

/-- The polynomial of the repeated read is `X`: every path has one new address. Counting requests
would give `X ^ 2`. -/
example : occupiedPolynomial readTwiceWithCoins = Polynomial.X := by
  ext n
  rw [← occupiedPolynomialFrom_empty, coeff_occupiedPolynomialFrom, Polynomial.coeff_X,
    readTwiceWithCoins, randomOracleLoggedRun_bind]
  by_cases h : n = 1
  · simp [randomOracleLoggedRun_hashQuery, freshKeysOfLog, h]
  · simp [randomOracleLoggedRun_hashQuery, freshKeysOfLog, h, Ne.symm h]

/-- Two addresses. -/
def readBoth : OracleComp hash (Fin 8) := do
  let _ ← hash.query []
  hash.query [true]

/-- Two distinct reads collide with probability exactly `2.choose 2 / 8`. -/
example : Pr{let z ← (simulateQ hash.randomOracle readBoth).run ∅}[CacheHasCollision z.2] =
    1 / 8 := by
  have collision (u v : Fin 8) : CacheHasCollision
      (((∅ : hash.QueryCache).cacheQuery [] u).cacheQuery [true] v) ↔ v = u := by
    constructor
    · rintro ⟨s, t, a, b, hst, ha, hb, hab⟩
      by_cases hs : s = [true] <;> by_cases ht : t = [true] <;>
        by_cases hs' : s = [] <;> by_cases ht' : t = [] <;>
        (try subst s) <;> (try subst t) <;> simp_all
    · rintro rfl
      exact ⟨[], [true], v, v, by simp, by simp, by simp, HEq.rfl⟩
  have inner (u : Fin 8) : Pr{let v ← $ᵗ (Fin 8)}[v = u] = 1 / 8 := by
    simp [SampleableType.prEvent_uniformSample, Finset.filter_eq']
  simpa [readBoth, collision] using
    prEvent_bind_eq_of_forall_eq ($ᵗ (Fin 8)) (by simp)
      (fun u => (fun v => v = u) <$> ($ᵗ (Fin 8))) id (by simpa using inner)

/-- The least reply count is enough when oracles with different reply types are combined. -/
example (p : OracleComp ((List Bool →ₒ Fin 8) + (ℕ →ₒ Fin 16)) Unit) :
    Pr{let z ← (simulateQ ((List Bool →ₒ Fin 8) + (ℕ →ₒ Fin 16)).randomOracle p).run ∅}[
        CacheHasCollision z.2] ≤
      ∑' z, Pr{let y ← (simulateQ ((List Bool →ₒ Fin 8) + (ℕ →ₒ Fin 16)).randomOracle p).run ∅}[
        y = z] * pairPotential 8 z.2 :=
  prEvent_randomOracle_collision_le_expected_pairs (by rintro (_ | _) <;> simp) p

end VCVioTest.RandomOracleExpectedBirthday
