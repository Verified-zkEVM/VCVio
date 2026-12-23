/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.OccupiedPolynomial
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Distinct reads across a bind and a private coin

The prefix reads the first cell. The suffix reads both cells. Starting the suffix
from an empty cache would charge three cells for a two-cell table.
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

example :
    Pr{let z ← (simulateQ cells.romImpl burst).run ∅}[CacheHasCollision z.2] ≤
      (2 : ℝ≥0∞)⁻¹ / 8 := by
  simpa [burstLaw, eval_monomial, hasseDeriv_C 2 _ (by decide)] using
    prEvent_romImpl_collision_le_hasseDeriv burst

end OccupiedPolynomialTest
