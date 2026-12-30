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

Over a field with at least `2 ^ 254` elements and with a nonzero generator `g`, at most `2 ^ 32`
given elements and at most `2 ^ 64` group operations keep the direct relation bound below
`2 ^ (-126)`. Once `(q + FinEnum.card ι + 1).choose 2` reaches `|F|` the bound is at least `1`.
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

/-- Over `ZMod 3`, among four challenge elements two are equal. Five free equality queries compare
every pair but the last, and the last two elements are equal if no other pair is. The adversary
returns the difference of the unit vectors of the first equal pair, which is a relation, so it wins
with probability exactly `1` with no group operation. The bound of
`DiscreteLogRelation.plainExperiment_ofGeneric_le` is `11 / 3` here. Hence no bound in `q` and
`|F|` alone that is below `1` at `q = 0` and `|F| = 3` holds at `ι := Fin 4`: the bound must depend
on `FinEnum.card ι`. This fails if equality queries stop comparing the entries the handles read, or
if `DiscreteLogRelation.Adversary.ofGeneric` stops placing challenge `i` at handle `i`. -/
theorem relation_generic_zmod_three :
    let A : OracleComp (genSpec (ZMod 3) groupSig) (Fin 4 → ZMod 3) := do
      let b₀₁ : Bool ← (genSpec (ZMod 3) groupSig).query (.inl (.eq () 0 1))
      let b₀₂ : Bool ← (genSpec (ZMod 3) groupSig).query (.inl (.eq () 0 2))
      let b₀₃ : Bool ← (genSpec (ZMod 3) groupSig).query (.inl (.eq () 0 3))
      let b₁₂ : Bool ← (genSpec (ZMod 3) groupSig).query (.inl (.eq () 1 2))
      let b₁₃ : Bool ← (genSpec (ZMod 3) groupSig).query (.inl (.eq () 1 3))
      pure (if b₀₁ then ![1, -1, 0, 0] else if b₀₂ then ![1, 0, -1, 0]
        else if b₀₃ then ![1, 0, 0, -1] else if b₁₂ then ![0, 1, -1, 0]
        else if b₁₃ then ![0, 1, 0, -1] else ![0, 0, 1, -1])
    IsQueryBoundP A (fun i => isGroupOp i = true) 0 ∧
      Pr{let b ← (DiscreteLogRelation.plainExperiment (1 : ZMod 3)
        (DiscreteLogRelation.Adversary.ofGeneric A))}[b = true] = 1 := by
  intro A
  refine ⟨?_, ?_⟩
  · rw [OracleComp.isQueryBoundP_def]
    exact ⟨.inl nofun, fun _ => ⟨.inl nofun, fun _ => ⟨.inl nofun, fun _ => ⟨.inl nofun, fun _ =>
      ⟨.inl nofun, fun _ => trivial⟩⟩⟩⟩⟩
  · have hrun (x : Fin 4 → ZMod 3) :
        DiscreteLogRelation.Adversary.ofGeneric (G := ZMod 3) A (fun i => x i • 1) =
          pure (if decide (x 0 = x 1) then ![1, -1, 0, 0]
            else if decide (x 0 = x 2) then ![1, 0, -1, 0]
            else if decide (x 0 = x 3) then ![1, 0, 0, -1]
            else if decide (x 1 = x 2) then ![0, 1, -1, 0]
            else if decide (x 1 = x 3) then ![0, 1, 0, -1] else ![0, 0, 1, -1]) := by
      have ht : List.ofFn ((fun i => x i • (1 : ZMod 3)) ∘ FinEnum.equiv.symm) =
          [x 0, x 1, x 2, x 3] := by
        revert x; decide
      simp only [DiscreteLogRelation.Adversary.ofGeneric, ht]
      rfl
    have hwin : ∀ b ∈ support (DiscreteLogRelation.plainExperiment (1 : ZMod 3)
        (DiscreteLogRelation.Adversary.ofGeneric A)), b = true := by
      simp only [DiscreteLogRelation.plainExperiment, DiscreteLogRelation.experiment,
        DiscreteLogRelation.plainAdversary, StateT.run'_eq, DiscreteLogRelation.map_run_plainImpl,
        hrun, map_pure, bind_pure_comp, support_map]
      rintro _ ⟨x, -, rfl⟩
      revert x
      decide
    exact prEvent_eq_one_of_forall_mem_support _ _ hwin

/-- At deployed sizes the direct relation bound is small: over a field with at least `2 ^ 254`
elements, a generic adversary given at most `2 ^ 32` elements and making at most `2 ^ 64` group
operations finds a relation with probability below `2 ^ (-126)`. As in
`DiscreteLogRelation.plainExperiment_ofGeneric_le`, the generator `g` is nonzero. With
`N = q + FinEnum.card ι + 1 ≤ 2 ^ 64 + 2 ^ 32 + 1`, the numerator `N.choose 2 + 1` is below
`2 ^ 128`. This evaluates the direct bound, from the master bound T3 without a reduction cost
certificate. This fails if the numerator of the bound of
`DiscreteLogRelation.plainExperiment_ofGeneric_le` at these sizes reaches `2 ^ 128`, for example
if its collision term doubles. -/
theorem relation_generic_lt_inv_two_pow_126 {F G ι : Type} [FinEnum ι]
    [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
    [AddCommGroup G] [Module F G] [DecidableEq G]
    (hF : 2 ^ 254 ≤ Fintype.card F) (hι : FinEnum.card ι ≤ 2 ^ 32) (g : G) (hg : g ≠ 0)
    (A : OracleComp (genSpec F groupSig) (ι → F)) (q : ℕ) (hq₀ : q ≤ 2 ^ 64)
    (hq : IsQueryBoundP A (fun i => isGroupOp i = true) q) :
    Pr{let b ← (DiscreteLogRelation.plainExperiment g
      (DiscreteLogRelation.Adversary.ofGeneric (G := G) A))}[b = true] <
      (2 ^ 126 : ℝ≥0∞)⁻¹ := by
  have hN : (q + FinEnum.card ι + 1).choose 2 + 1 < 2 ^ 128 :=
    (Nat.succ_le_succ (Nat.choose_le_choose 2
      (by omega : q + FinEnum.card ι + 1 ≤ 2 ^ 64 + 2 ^ 32 + 1))).trans_lt
      (by norm_num [Nat.choose_two_right])
  refine (DiscreteLogRelation.plainExperiment_ofGeneric_le g hg A q hq).trans_lt
    (ENNReal.div_lt_of_lt_mul' ?_)
  rw [← div_eq_mul_inv, ENNReal.lt_div_iff_mul_lt (by simp) (by simp)]
  exact_mod_cast (by omega :
    ((q + FinEnum.card ι + 1).choose 2 + 1) * 2 ^ 126 < Fintype.card F)

/-- The boundary of `GroupModel.relation_generic_lt_inv_two_pow_126`: once
`(q + FinEnum.card ι + 1).choose 2` reaches `|F|`, the expression
`((q + FinEnum.card ι + 1).choose 2 + 1) / |F|` bounding
`DiscreteLogRelation.plainExperiment_ofGeneric_le` is at least `1`, so the bound says nothing
there. It checks this boundary case of the bound on its expression. -/
theorem one_le_relation_generic_bound {F ι : Type} [Fintype F] [FinEnum ι] (q : ℕ)
    (h : Fintype.card F ≤ (q + FinEnum.card ι + 1).choose 2) :
    1 ≤ (((q + FinEnum.card ι + 1).choose 2 + 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), one_mul]
  exact_mod_cast h.trans (Nat.le_succ _)

end GroupModel
