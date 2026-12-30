/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/

module

public import VCVio.OracleComp.Constructions.RandomPermutation.Avoidance

/-!
# Uniform permutations extending a finite trace

Sequential swaps retain both programmed edges even when one source is an earlier target.
The avoidance bound allows repeated trace entries and requires distinct fresh inputs.
-/

public section

open OracleComp OracleComp.PermutationConditioning OracleComp.UniformPreimage

namespace VCVioTest.RandomPermutationConditioning

variable {α : Type}

/-- The empty trace is satisfied by every permutation. -/
theorem extensions_nil_nonempty : Nonempty (Extensions ([] : List (α × α))) :=
  ⟨⟨1, by simp⟩⟩

/-- The source `1` of the second edge is the first edge's target. The fresh-program law must
allow this overlap and retain both constraints after sequential swaps. -/
example :
    Pr{let p ← (fun p : Equiv.Perm (Fin 3) => install p [(0, 1), (1, 2)]) <$>
      uniformPermutations [] extensions_nil_nonempty}[p 0 = 1 ∧ p 1 = 2] = 1 := by
  have hfresh : FreshProgram ([] : List (Fin 3 × Fin 3)) [(0, 1), (1, 2)] := by
    constructor <;> simp
  have hdist := map_install_uniformPermutations [] [(0, 1), (1, 2)] hfresh
    extensions_nil_nonempty
  rw [(evalDistEq_iff_evalDist_eq.mpr hdist).prEvent_eq]
  let _ := extensions_append_nonempty [] [(0, 1), (1, 2)] hfresh extensions_nil_nonempty
  let _ := SampleableType.ofFintype (Extensions ([] ++ [(0, 1), (1, 2)] : List (Fin 3 × Fin 3)))
  simp only [uniformPermutations, uniformExtensions, prEvent_map]
  change Pr{let p ← $ᵗ (Extensions ([] ++ [(0, 1), (1, 2)] : List (Fin 3 × Fin 3)))}[
    p.val 0 = 1 ∧ p.val 1 = 2] = 1
  apply (SampleableType.prEvent_uniformSample_eq_one_iff _).mpr
  intro p
  exact ⟨p.property (0, 1) (by simp), p.property (1, 2) (by simp)⟩

open scoped ENNReal

/-! ## Avoidance under uniform permutations

These tests exercise the public bounds through an ordinary import. Requiring decidability
of the target or distinct edges in the conditioning trace would break the first or second
example. The final example shows why the new inputs must be distinct.
-/

/-- The two-input bound needs no decision procedure for the target predicate. -/
example [SampleableType (Equiv.Perm α)] (a b : α) (h : a ≠ b) (C : α → Prop) :
    Pr{let p ← $ᵗ (Equiv.Perm α)}[¬ C (p a) ∧ ¬ C (p b)] ≤
      ((Nat.card {y // ¬ C y} : ℝ≥0∞) / Nat.card α) ^ 2 := by
  simpa using prEvent_misses_le C [a, b] (by simp [h])

/-- Recording the same miss twice still permits two fresh queries on a three-point space. -/
example (ht : Nonempty (Extensions ([(0, 0), (0, 0)] : List (Fin 3 × Fin 3)))) :
    Pr{let p ← uniformExtensions [(0, 0), (0, 0)] ht}[p.val 1 ≠ 2 ∧ p.val 2 ≠ 2] ≤
      ((2 : ℝ≥0∞) / 3) ^ 2 := by
  have hc : Nat.card {y : Fin 3 // ¬ y = 2} = 2 := by
    rw [Nat.card_eq_fintype_card]
    decide
  simpa [hc, Ne] using prEvent_uniformExtensions_misses_le _ ht (· = 2)
    (by decide) [1, 2] (by decide) (by decide)

/-- Asking twice at the same input gives one chance of a miss, with probability 1/2. -/
example : Pr{let p ← $ᵗ (Equiv.Perm (Fin 2))}[∀ x ∈ [0, 0], p x ≠ 0] =
    (1 : ℝ≥0∞) / 2 := by
  rw [SampleableType.prEvent_uniformSample]
  have h : (Finset.univ.filter (fun p : Equiv.Perm (Fin 2) => p 0 ≠ 0)).card = 1 := by decide
  rw [Finset.filter_congr (p := fun p : Equiv.Perm (Fin 2) => ∀ x ∈ [0, 0], p x ≠ 0)
    (q := fun p => p 0 ≠ 0) (by simp), h]
  simp only [show Fintype.card (Equiv.Perm (Fin 2)) = 2 by decide, Nat.cast_one, Nat.cast_ofNat]

end VCVioTest.RandomPermutationConditioning
