/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.StoppedPairs
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Distinct reads across a bind, a private coin and an adaptive stop

The prefix reads the first cell. The suffix reads both cells. Starting the suffix
from an empty cache would charge three cells for a two-cell table.
A separate reader stops at the first match. Enumerating its final caches checks
that the collision bound obtained from its polynomial is exact.
-/

public section
open OracleSpec OracleComp Polynomial
open scoped ENNReal

namespace OccupiedPolynomialTest

abbrev cells := Bool →ₒ Fin 8
abbrev Reader := OracleComp (unifSpec + cells)

def readCell (i : Bool) : Reader (Fin 8) :=
  liftM ((unifSpec + cells).query (.inr i))

def first : Reader Unit := readCell false >>= fun _ => pure ()
def both : Reader Unit := readCell false >>= fun _ => readCell true >>= fun _ => pure ()
def repeatFirst : Reader Unit := first >>= fun _ => both

-- The fresh second cell costs one, regardless of its reply.
theorem lastCell (c : cells.QueryCache) (h : c true = none) :
    occupiedPolynomialFrom (readCell true >>= fun _ => pure ()) c = X := by
  rw [readCell, occupiedPolynomialFrom_miss c true _ h 1 (by simp), mul_one]

-- Reading both cells from scratch differs from reading them after the prefix.
example : occupiedPolynomial both = X ^ 2 := by
  rw [← occupiedPolynomialFrom_empty, both, readCell, pow_two]
  apply occupiedPolynomialFrom_miss _ false _ rfl
  intro u
  exact lastCell _ (by simp)

theorem firstLaw : occupiedPolynomialFrom first ∅ = X := by
  rw [first, readCell, occupiedPolynomialFrom_miss _ false _ rfl 1 (by simp), mul_one]

theorem remaining (z) (hz : z ∈ support ((simulateQ cells.romImpl first).run ∅)) :
    occupiedPolynomialFrom both z.2 = X := by
  simp only [first, readCell, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
    romImpl_apply_inr, randomOracle.run_eq, QueryCache.empty_apply, simulateQ_pure, StateT.run_pure,
    mem_support_bind_iff, mem_support_pure_iff] at hz
  obtain ⟨_, ⟨u, _, rfl⟩, rfl⟩ := hz
  rw [both, readCell, occupiedPolynomialFrom_hit _ false _ (QueryCache.cacheQuery_self _ false u)]
  exact lastCell _ (by simp)

theorem repeatLaw : occupiedPolynomialFrom repeatFirst ∅ = X ^ 2 := by
  rw [repeatFirst, occupiedPolynomialFrom_bind_of_constant _ _ _ X remaining, firstLaw, pow_two]

-- There is exactly one pair and it straddles the two phases.
example : (hasseDeriv 2 (occupiedPolynomial repeatFirst)).eval 1 = 1 := by
  rw [← occupiedPolynomialFrom_empty, repeatFirst,
    hasseDeriv_two_occupiedPolynomialFrom_bind_of_constant _ _ _ X remaining]
  simp [firstLaw, hasseDeriv_X 2 (by decide)]

-- A free coin chooses zero or two distinct reads. Giving both branches unit weight
-- doubles the bound. Treating the repeat as fresh triples it.
def burst : Reader Unit :=
  liftM ($ᵗ Bool : ProbComp _) >>= fun b => if b then repeatFirst else pure ()

theorem burstLaw :
    occupiedPolynomial burst = monomial 2 (2⁻¹) + C (2⁻¹) := by
  rw [← occupiedPolynomialFrom_empty, burst,
    occupiedPolynomialFrom_branch _ _ _ (fun b => b = true), repeatLaw,
    occupiedPolynomialFrom_pure, mul_one, C_mul_X_pow_eq_monomial]
  simp [Finset.filter_insert, Finset.filter_singleton, one_div]

/-! ## Exact coefficients and collision bounds -/

example : occupiedCoeffsFrom burst ∅ = [1 / 2, 0, 1 / 2] := by decide +kernel

example : Pr{let z ← (simulateQ cells.romImpl burst).run ∅}[CacheHasCollision z.2] ≤
    (1 : ℝ≥0∞) / 16 := by
  simpa using prEvent_romImpl_collision_le_of_occupiedMoment burst 1 16 (by decide +kernel)

-- The list includes zeros up to the size of the domain even for an infinite result type.
example : occupiedCoeffsFrom (pure id : Reader (ℕ → ℕ)) ∅ = [1, 0, 0] := by decide +kernel

-- Starting with the first cell populated leaves one new key.
example : occupiedCoeffsFrom repeatFirst (QueryCache.cacheQuery ∅ false 7) = [0, 1, 0] := by
  decide +kernel

example : occupiedMomentFrom repeatFirst ∅ 3 = 0 := by decide +kernel

abbrev table := Fin 3 →ₒ Fin 8

def readKey (d : Fin 3) : OracleComp (unifSpec + table) (Fin 8) :=
  liftM ((unifSpec + table).query (.inr d))

-- A match stops the program before it can populate the third cell.
def stopAtMatch : OracleComp (unifSpec + table) Unit := do
  let a ← readKey 0
  let b ← readKey 1
  if a = b then return ()
  let _ ← readKey 2

theorem stopCoeffs : occupiedCoeffsFrom stopAtMatch ∅ = [0, 0, 1 / 8, 7 / 8] := by
  decide +kernel

example : occupiedPolynomial stopAtMatch = ofCoeffList [0, 0, 1 / 8, 7 / 8] := by
  rw [← occupiedPolynomialFrom_empty, occupiedPolynomialFrom_eq_ofCoeffList, stopCoeffs]
  norm_num [NNRat.cast_div, ENNReal.coe_div]

example : occupiedMomentFrom stopAtMatch ∅ 2 = 11 / 4 := by decide +kernel

example : Pr{let z ← (simulateQ table.romImpl stopAtMatch).run ∅}[CacheHasCollision z.2] ≤
    (11 : ℝ≥0∞) / 32 :=
  prEvent_romImpl_collision_le_of_occupiedMoment stopAtMatch 11 32 (by decide +kernel)

-- Two caches of the same size give different costs depending on the stored replies.
private def twoKeys (u : Fin 8) : table.QueryCache :=
  ((∅ : table.QueryCache).cacheQuery 0 5).cacheQuery 1 u

example : occupiedCoeffsFrom stopAtMatch (twoKeys 5) = [1, 0, 0, 0] := by decide +kernel

example : occupiedCoeffsFrom stopAtMatch (twoKeys 6) = [0, 1, 0, 0] := by decide +kernel

-- Always filling the third cell gives a larger pair bound of 3 / 8.
def allThree : OracleComp (unifSpec + table) Unit := do
  let _ ← readKey 0
  let _ ← readKey 1
  let _ ← readKey 2

example : occupiedMomentFrom allThree ∅ 2 = 3 := by decide +kernel

-- Independently check the event on the final cache.
private def collision (z : Unit × table.QueryCache) : Bool :=
  decide (∃ i j : Fin 3, i ≠ j ∧ (z.2 i).isSome ∧ z.2 i = z.2 j)

private theorem collision_iff (z : Unit × table.QueryCache) :
    collision z = true ↔ CacheHasCollision z.2 := by
  rw [collision, decide_eq_true_iff]
  constructor
  · rintro ⟨i, j, hij, hi, he⟩
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hi
    exact ⟨i, j, u, u, hij, hu, he.symm.trans hu, HEq.rfl⟩
  · rintro ⟨i, j, u, v, hij, hi, hj, he⟩
    exact ⟨i, j, hij, by simp [hi], by rw [hi, hj, eq_of_heq he]⟩

private theorem exactRisk (p : OracleComp (unifSpec + table) Unit)
    (h : (simulateQ (FinRatPMF.finRatImpl (spec := unifSpec))
      (collision <$> (simulateQ table.romImpl p).run ∅)).prob true = 11 / 32) :
    Pr{let z ← (simulateQ table.romImpl p).run ∅}[CacheHasCollision z.2] = (11 : ℝ≥0∞) / 32 := by
  let m := (simulateQ table.romImpl p).run ∅
  simp_rw [← collision_iff]
  rw [← prEvent_map m collision (· = true), ← FinRatPMF.finRatImpl.prEvent_simulateQ,
    prEvent_eq_evalDist_singleton, FinRatPMF.Raw.evalDist_apply_singleton_eq_prob, h]
  norm_num [NNRat.cast_div, ENNReal.coe_div]

-- Both readers have the same collision probability. Only the stopped bound is tight.
example : Pr{let z ← (simulateQ table.romImpl stopAtMatch).run ∅}[CacheHasCollision z.2] =
    (11 : ℝ≥0∞) / 32 :=
  exactRisk stopAtMatch (by decide +kernel)

example : Pr{let z ← (simulateQ table.romImpl allThree).run ∅}[CacheHasCollision z.2] =
    (11 : ℝ≥0∞) / 32 :=
  exactRisk allThree (by decide +kernel)

-- The address type has infinitely many elements. A private coin chooses zero
-- or two reads of the same address. The second read adds no charge.
abbrev strings := List Bool →ₒ Bool

def repeatString : OracleComp (unifSpec + strings) Unit := do
  let b ← liftM ($ᵗ Bool : ProbComp _)
  if b then
    let _ ← liftM ((unifSpec + strings).query (.inr [true]))
    let _ ← liftM ((unifSpec + strings).query (.inr [true]))
    return ()

-- Both caches are infinite. The odd-length key is still new on the branch that reads it.
private def evenLengths : strings.QueryCache :=
  ⟨fun key => if key.length % 2 = 0 then some false else none⟩

example : occupiedTailRatFrom repeatString evenLengths 0 = 1 / 2 := by decide +kernel

example : (occupiedLawFrom repeatString ∅).prob 1 = 1 / 2 := by decide +kernel
example : occupiedMomentFrom repeatString ∅ 2 = 0 := by decide +kernel
example : occupiedTailRatFrom repeatString ∅ 0 = 1 / 2 := by decide +kernel
example : occupiedTailRatFrom repeatString ∅ 1 = 0 := by decide +kernel
example : occupiedTailRatFrom stopAtMatch ∅ 2 = 7 / 8 := by decide +kernel

-- The third read still runs, but it adds no stopped pairs after a match.
example : stoppedMoment allThree 2 = 11 / 4 := by decide +kernel
example : stoppedMoment stopAtMatch 2 = 11 / 4 := by decide +kernel
example : stoppedMoment repeatString 2 = 0 := by decide +kernel
example : stoppedMoment burst 2 = 1 / 2 := by decide +kernel

example : Pr{let z ← (simulateQ table.romImpl allThree).run ∅}[CacheHasCollision z.2] =
    (11 : ℝ≥0∞) / 32 := by
  rw [prEvent_romImpl_collision_eq_of_stoppedMoment allThree (11 / 32) (by decide +kernel)]
  norm_num [NNRat.cast_div, ENNReal.coe_div]

end OccupiedPolynomialTest
