/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.GroupModel.GenericRelation
public import Mathlib.Algebra.Field.ZMod

/-!
# Generic discrete-log relation regression tests

A free equality query compares the two challenge handles. It returns `![1, -1]` on equality
and the zero vector otherwise, using no group operations.

Over `ZMod 3`, two of four challenge elements are equal. Free equality queries find such a pair,
and the difference of its unit vectors is a relation, found with probability `1` and no group
operation, so the bound cannot omit the number of challenge elements.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace GroupModel

/-- Comparing two given elements over `ZMod 101` has relation success probability at most
`4 / 101` by the master bound with two initial table entries and no group operations. -/
theorem relation_generic_zmod_101 :
    letI : Fact (Nat.Prime 101) := ⟨by decide⟩
    let A : OracleComp (genSpec (ZMod 101) groupSig) (Fin 2 → ZMod 101) := do
      let eq : Bool ← (genSpec (ZMod 101) groupSig).query (.inl (.eq () 0 1))
      pure (if eq then ![1, -1] else 0)
    Pr{let b ← (DiscreteLogRelation.plainExperiment (1 : ZMod 101)
      (DiscreteLogRelation.Adversary.ofGeneric A))}[b = true] ≤ (4 / 101 : ℝ≥0∞) := by
  let : Fact (Nat.Prime 101) := ⟨by decide⟩
  dsimp only
  apply (DiscreteLogRelation.plainExperiment_ofGeneric_le (1 : ZMod 101) one_ne_zero _ 0
    ?_).trans
  · norm_num [ZMod.card, Nat.choose, FinEnum.card_fin]
  · rw [OracleComp.isQueryBoundP_def]
    exact ⟨by decide, fun _ => trivial⟩

/-- Over `ZMod 3`, among four challenge elements two are equal. Six free equality queries find
the first equal pair `(i, j)`, and the difference `Pi.single i 1 - Pi.single j 1` of unit vectors
is a relation, so the adversary wins with probability exactly `1` with no group operation. The
bound of `DiscreteLogRelation.plainExperiment_ofGeneric_le` is `11 / 3` here. Hence no bound in
`q` and `|F|` alone that is below `1` at `q = 0` and `|F| = 3` holds at `ι := Fin 4`: the bound
must depend on `FinEnum.card ι`. This fails if equality queries stop comparing the entries the
handles read, or if `DiscreteLogRelation.Adversary.ofGeneric` stops placing challenge `i` at
handle `i`. -/
theorem relation_generic_zmod_three :
    let A : OracleComp (genSpec (ZMod 3) groupSig) (Fin 4 → ZMod 3) := do
      let b₀₁ : Bool ← (genSpec (ZMod 3) groupSig).query (.inl (.eq () 0 1))
      let b₀₂ : Bool ← (genSpec (ZMod 3) groupSig).query (.inl (.eq () 0 2))
      let b₀₃ : Bool ← (genSpec (ZMod 3) groupSig).query (.inl (.eq () 0 3))
      let b₁₂ : Bool ← (genSpec (ZMod 3) groupSig).query (.inl (.eq () 1 2))
      let b₁₃ : Bool ← (genSpec (ZMod 3) groupSig).query (.inl (.eq () 1 3))
      let b₂₃ : Bool ← (genSpec (ZMod 3) groupSig).query (.inl (.eq () 2 3))
      pure (if b₀₁ then Pi.single 0 1 - Pi.single 1 1
        else if b₀₂ then Pi.single 0 1 - Pi.single 2 1
        else if b₀₃ then Pi.single 0 1 - Pi.single 3 1
        else if b₁₂ then Pi.single 1 1 - Pi.single 2 1
        else if b₁₃ then Pi.single 1 1 - Pi.single 3 1
        else if b₂₃ then Pi.single 2 1 - Pi.single 3 1 else 0)
    IsQueryBoundP A (fun i => isGroupOp i = true) 0 ∧
      Pr{let b ← (DiscreteLogRelation.plainExperiment (1 : ZMod 3)
        (DiscreteLogRelation.Adversary.ofGeneric A))}[b = true] = 1 := by
  intro A
  refine ⟨?_, ?_⟩
  · rw [OracleComp.isQueryBoundP_def]
    exact ⟨by decide, fun _ => ⟨by decide, fun _ => ⟨by decide, fun _ => ⟨by decide, fun _ =>
      ⟨by decide, fun _ => ⟨by decide, fun _ => trivial⟩⟩⟩⟩⟩⟩
  · have he : ∀ i : Fin 4, FinEnum.equiv.symm (Fin.cast FinEnum.card_fin.symm i) = i := by
      decide
    have hrun (x : Fin 4 → ZMod 3) :
        DiscreteLogRelation.Adversary.ofGeneric (G := ZMod 3) A (fun i => x i • 1) =
          pure (if decide (x 0 = x 1) then Pi.single 0 1 - Pi.single 1 1
            else if decide (x 0 = x 2) then Pi.single 0 1 - Pi.single 2 1
            else if decide (x 0 = x 3) then Pi.single 0 1 - Pi.single 3 1
            else if decide (x 1 = x 2) then Pi.single 1 1 - Pi.single 2 1
            else if decide (x 1 = x 3) then Pi.single 1 1 - Pi.single 3 1
            else if decide (x 2 = x 3) then Pi.single 2 1 - Pi.single 3 1 else 0) := by
      have ht : List.ofFn ((fun i => x i • (1 : ZMod 3)) ∘ FinEnum.equiv.symm) =
          [x 0, x 1, x 2, x 3] := by
        simp [List.ofFn_succ, he]
      simp only [DiscreteLogRelation.Adversary.ofGeneric, ht]
      rfl
    have h : DiscreteLogRelation.plainExperiment (1 : ZMod 3)
        (DiscreteLogRelation.Adversary.ofGeneric A) =
          (do let _ ← @uniformSample (Fin 4 → ZMod 3) instSampleableTypeFunc; pure true) := by
      simp only [DiscreteLogRelation.plainExperiment, DiscreteLogRelation.experiment,
        DiscreteLogRelation.plainAdversary, StateT.run'_eq, DiscreteLogRelation.map_run_plainImpl,
        hrun, pure_bind]
      congr 1
      funext x
      congr 1
      revert x
      decide
    simp [h]

end GroupModel
