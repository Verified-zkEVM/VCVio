/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.Constructions.SpotCheck
import VCVio.OracleComp.EvalDist.Sum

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

/-- A natural-valued history can select the passing set before either sampling procedure. -/
example (hist : ProbComp ℕ) (good : ℕ → Finset (Fin 4)) :
    Pr{let h ← hist; let s ← $ᵗ {s : Finset (Fin 4) // s.card = 2}}[verify (good h) s.val = true] ≤
      Pr{let h ← hist; let xs ← $ᵗ (Fin 2 → Fin 4)}[∀ i, xs i ∈ good h] := by
  simpa [verify] using SampleableType.prEvent_uniformSample_subset_le_pi_bind hist good 2

/-- A pair of distinct positions succeeds with probability one sixth. -/
theorem distinct_pair :
    Pr{let s ← $ᵗ {s : Finset (Fin 4) // s.card = 2}}[verify passing s.val = true] =
      (1 / 6 : ℝ≥0∞) := by
  rw [distinct_pass]
  norm_num [passing, Nat.choose]

/-- The distinct pair succeeds strictly less often than two independent draws. -/
theorem strict_pair :
    Pr{let s ← $ᵗ {s : Finset (Fin 4) // s.card = 2}}[s.val ⊆ passing] <
      Pr{let xs ← $ᵗ (Fin 2 → Fin 4)}[∀ i, xs i ∈ passing] := by
  rw [SampleableType.prEvent_uniformSample_subset, SampleableType.prEvent_uniformSample_pi_mem]
  norm_num [passing, Nat.choose]
  by_contra! h
  have h' := ENNReal.toReal_mono (by finiteness) h
  norm_num at h'

example : Pr{let s ← $ᵗ {s : Finset (Fin 4) // s.card = 2}}[s.val ⊆ {0}] = 0 := by
  rw [SampleableType.prEvent_uniformSample_subset]
  norm_num [Nat.choose]

local instance : Nonempty {s : Finset (Fin 4) // s.card = 0} := ⟨⟨∅, rfl⟩⟩

example : Pr{let s ← $ᵗ {s : Finset (Fin 4) // s.card = 0}}[s.val ⊆ ∅] = 1 := by
  rw [SampleableType.prEvent_uniformSample_subset]
  simp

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

/-- With the same mean as the fixed pair, the random set passes a distinct pair
with probability one quarter. -/
theorem variable_distinct :
    Pr{let b ← ($ᵗ Bool) >>= fun h =>
      (fun s => verify (variableSet h) s.val) <$>
        ($ᵗ {s : Finset (Fin 4) // s.card = 2})}[b = true] = (1 / 4 : ℝ≥0∞) := by
  rw [distinct_pass_eq_hasse, same_mean.2]
  apply (ENNReal.toReal_eq_toReal_iff' (by norm_num [Nat.choose])
    (by finiteness)).mp
  norm_num [Nat.choose]

/-- Conditioning on the passing set before sampling gives five sixteenths.
Taking the square of the mean passing fraction would give one quarter. -/
theorem variable_iid :
    Pr{let h ← $ᵗ Bool; let xs ← $ᵗ (Fin 2 → Fin 4)}[∀ i, xs i ∈ variableSet h] =
      (5 / 16 : ℝ≥0∞) := by
  rw [prEvent_bind_eq_tsum_prEvent, tsum_fintype, Fintype.sum_bool,
    SampleableType.prEvent_uniformSample_pi_mem, SampleableType.prEvent_uniformSample_pi_mem]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [variableSet, SampleableType.prEvent_uniformSample, Finset.filter_insert,
    Finset.filter_singleton]

/-- Under independent sampling, the mass of a passing pair with two different
indices is three sixteenths. The remaining passing pairs repeat a position. -/
theorem variable_iid_distinct :
    Pr{let z ← ($ᵗ Bool) >>= fun h =>
      (fun f => (h, f)) <$> ($ᵗ (Fin 2 → Fin 4))}[
        verify (variableSet z.1) (univ.image z.2) = true ∧ (univ.image z.2).card = 2] =
      (3 / 16 : ℝ≥0∞) := by
  rw [iid_pass_image, same_mean.2, show ontoCount 2 2 = 2 by decide]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num

end SpotCheckExample
