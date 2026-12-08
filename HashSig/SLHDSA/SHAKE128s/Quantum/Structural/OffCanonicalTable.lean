/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Randomizer.Gate
public import ToMathlib.MeasureTheory.Measure.UniformTable.Target
import HashSig.SLHDSA.SHAKE128s.Proof.FreshHitBound
import HashSig.SLHDSA.SHAKE128s.Proof.KeygenUniform

/-!
# Addressed truncation matches in a raw SHAKE table

At each eligible address the marker is equality to that address's 128-bit target.
Independent uniform labels determine the marked addresses. A marked cell keeps its
full 240-bit label as the answer, including the trailing 112 bits.
-/

public section

open OracleComp OracleSpec ProbabilityTheory MeasureTheory
open scoped ENNReal

namespace SLHDSA.SHAKE128s

variable {X : Type}

/-- The row-specific match condition at an eligible raw address. -/
@[expose]
def truncationMatch (eligible : X → Prop) (target : X → Digest) (x : X)
    (y : HashOutput) : Prop :=
  eligible x ∧ Hashing.truncate y = target x

/-- The addressed check is decidable whenever address eligibility is decidable. -/
instance (eligible : X → Prop) [DecidablePred eligible] (target : X → Digest) (x : X)
    (y : HashOutput) : Decidable (truncationMatch eligible target x y) :=
  instDecidableAnd

/-- An avoiding answer exists at every address. -/
theorem truncationMatch_avoiding_nonempty (eligible : X → Prop) (target : X → Digest) (x : X) :
    Nonempty {y : HashOutput // ¬ truncationMatch eligible target x y} := by
  let e := Equiv.ofBijective KeygenUniform.splitOutput KeygenUniform.splitOutput_bijective
  let z : Digest := if target x = 0 then 1 else 0
  have hz : z ≠ target x := by
    dsimp only [z]
    split_ifs with h
    · rw [h]
      decide
    · exact Ne.symm h
  refine ⟨⟨e.symm (z, 0), fun h ↦ hz ?_⟩⟩
  exact (congrArg Prod.fst (e.apply_symm_apply (z, 0))).symm.trans h.2

variable [Fintype X] [DecidableEq X]

/-- The off-canonical table and its matching addresses have the joint law of a table
avoiding the row-specific truncation targets, patched at independent marked addresses. -/
theorem average_truncationMatch_patch (eligible : X → Prop) [DecidablePred eligible]
    (target : X → Digest) (observe : (X → HashOutput) → Set X → ℝ≥0∞) :
    let marked := truncationMatch eligible target
    (∑ H : X → HashOutput, (Fintype.card (X → HashOutput) : ℝ≥0∞)⁻¹ *
      observe H {x | marked x (H x)}) =
      ∑ base : ∀ x, {y : HashOutput // ¬ marked x y},
        (Fintype.card (∀ x, {y : HashOutput // ¬ marked x y}) : ℝ≥0∞)⁻¹ *
          ∑ labels : X → HashOutput, (Fintype.card (X → HashOutput) : ℝ≥0∞)⁻¹ *
            observe (predicatePatch marked base labels) {x | marked x (labels x)} := by
  dsimp only
  let := truncationMatch_avoiding_nonempty eligible target
  exact average_predicatePatch_with_matches (truncationMatch eligible target) observe

/-- Each eligible address is marked with probability `2⁻¹²⁸`. Ineligible
addresses have zero incidence. -/
theorem sum_indicator_truncationMatch_le (eligible : X → Prop) (target : X → Digest) (x : X) :
    (∑ labels : X → HashOutput, Set.indicator {z | truncationMatch eligible target z (labels z)}
      (fun _ ↦ (Fintype.card (X → HashOutput) : ℝ)⁻¹) x) ≤ (2 ^ 128 : ℝ)⁻¹ := by
  classical
  rw [sum_indicator_predicate_eq]
  by_cases hx : eligible x
  · have he : Finset.univ.filter (truncationMatch eligible target x) =
        Finset.univ.filter (fun y ↦ Hashing.truncate y = target x) := by
      ext y
      simp [truncationMatch, hx]
    rw [he]
    let : MeasurableSpace HashOutput := ⊤
    have h := FreshHitBound.prob_truncate_eq (target x)
    rw [prEvent_eq_evalDist_of_discrete, SampleableType.evalDist_uniformSample,
      uniformOn_univ_apply_setOf] at h
    have hr := congrArg ENNReal.toReal h
    simpa only [ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
      Nat.cast_pow, Nat.cast_ofNat, one_div] using hr.le
  · have he : Finset.univ.filter (truncationMatch eligible target x) = ∅ := by
      ext y
      simp [truncationMatch, hx]
    rw [he]
    simp

end SLHDSA.SHAKE128s
