/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.Constructions.SpotCheck

/-!
# Two inspections of four positions

Two positions pass. The uniform subset experiment accepts one of six pairs.
Four ordered pairs pass when queries may repeat. Two of those repeat the same index.
The exhaustive counts below run the verifier on the actual indices.
-/

public section

open Finset OracleComp SpotCheck Polynomial
open scoped ENNReal

namespace SpotCheckExample

/-- The positions accepted by the local check. -/
@[expose] def passing : Finset (Fin 4) := {0, 1}

/-- Run the verifier on every ordered pair, retaining only those with k distinct positions. -/
@[expose] def acceptedPairs (good : Finset (Fin 4)) (k : ℕ) : ℕ :=
  (univ.filter fun f : Fin 2 → Fin 4 =>
    verify good (univ.image f) && decide ((univ.image f).card = k)).card

-- These exhaustive checks distinguish independent draws from a uniform subset.
example : acceptedPairs passing 1 = 2 ∧ acceptedPairs passing 2 = 2 := by decide
example : ontoCount 2 1 = 1 ∧ ontoCount 2 2 = 2 ∧ ontoCount 2 3 = 0 := by decide
example : ((univ : Finset (Fin 4)).powersetCard 2).card = 6 ∧
    (((univ : Finset (Fin 4)).powersetCard 2).filter (verify passing ·)).card = 1 := by decide

local instance : Nonempty {s : Finset (Fin 4) // s.card = 2} := ⟨⟨passing, by decide⟩⟩

/-- A pair of distinct positions succeeds with probability one sixth. -/
theorem distinct_pair :
    Pr{let s ← $ᵗ {s : Finset (Fin 4) // s.card = 2}}[verify passing s.val = true] =
      (1 / 6 : ℝ≥0∞) := by
  rw [distinct_pass]
  norm_num [passing, Nat.choose]

-- Empty checks pass, impossible samples have no inhabitants, and a complete object always passes.
example : verify ∅ (∅ : Finset (Fin 4)) = true ∧
    verify ∅ passing = false ∧ verify univ passing = true := by decide
example : (univ : Finset (Fin 4)).powersetCard 5 = ∅ := by decide

/-- On a fair bit, either one or three positions pass. -/
@[expose] def variableSet (b : Bool) : Finset (Fin 4) :=
  if b then {0, 1, 2} else {0}

/-- Equal mean sizes can give different numbers of successful pairs. -/
theorem same_mean :
    (hasseDeriv 1 (profile ($ᵗ Bool) variableSet)).eval 1 = 2 ∧
    (hasseDeriv 2 (profile ($ᵗ Bool) variableSet)).eval 1 = 3 / 2 := by
  rw [marks, marks]
  norm_num [Fintype.sum_bool, variableSet, SampleableType.prEvent_uniformSample,
    Nat.choose, Finset.filter_insert, Finset.filter_singleton, div_eq_mul_inv,
    ← mul_assoc, ← add_mul]
  rw [← add_one_mul, show (3 : ℝ≥0∞) + 1 = 2 * 2 by norm_num, mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]

end SpotCheckExample
