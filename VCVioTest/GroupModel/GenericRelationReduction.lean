/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module
public import VCVio.CryptoFoundations.GroupModel.GenericRelationReduction

/-!
# Generic discrete-log relation bound through DLog at deployed sizes

Over a field with at least `2 ^ 254` elements, a generic relation adversary given at most `2 ^ 32`
elements and making at most `2 ^ 64` group operations succeeds with probability below
`2 ^ (-126)` by `DiscreteLogRelation.plainExperiment_ofGeneric_le_transfer`.

The trivial adversary that the bound must not exclude is `GroupModel.relation_generic_zmod_three`
in `VCVioTest.GroupModel.GenericRelation`: over `ZMod 3` it finds a relation among four given
elements with probability `1` and no group operation, which this bound allows, since
`((0 + 3 * 4 + 4).choose 2 + 2) / 3` is above `1`.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace GroupModel

/-- At deployed sizes the transferred relation bound is small: over a field with at least
`2 ^ 254` elements, a generic relation adversary in one group (`groupSig`) given at most `2 ^ 32`
elements and making at most `2 ^ 64` group operations succeeds with probability below
`2 ^ (-126)`, since
`N = q + 3 * FinEnum.card ι + 4 ≤ 2 ^ 64 + 3 * 2 ^ 32 + 4` gives `N.choose 2 + 2 < 2 ^ 128`. This
fails if the numerator of the bound of `DiscreteLogRelation.plainExperiment_ofGeneric_le_transfer`
reaches `2 ^ 128` at these sizes, for example if its collision term doubles. -/
theorem relation_generic_transfer_lt_inv_two_pow_126 {F G ι : Type} [FinEnum ι] [Field F]
    [Fintype F] [DecidableEq F] [SampleableType F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (hF : 2 ^ 254 ≤ Fintype.card F) (hn : FinEnum.card ι ≤ 2 ^ 32) (g : G) (hg : g ≠ 0)
    (A : OracleComp (genSpec F groupSig) (ι → F)) (q : ℕ) (hq : q ≤ 2 ^ 64)
    (hA : IsQueryBoundP A (fun i => isGroupOp i = true) q) :
    Pr{let b ← (DiscreteLogRelation.plainExperiment g
      (DiscreteLogRelation.Adversary.ofGeneric (G := G) A))}[b = true] < (2 ^ 126 : ℝ≥0∞)⁻¹ := by
  have hc : (q + 3 * FinEnum.card ι + 4).choose 2 ≤ (2 ^ 64 + 3 * 2 ^ 32 + 4).choose 2 :=
    Nat.choose_le_choose 2 (by omega)
  have hN : (2 ^ 64 + 3 * 2 ^ 32 + 4).choose 2 + 2 < 2 ^ 128 := by
    norm_num [Nat.choose_two_right]
  refine (DiscreteLogRelation.plainExperiment_ofGeneric_le_transfer g hg A q hA).trans_lt
    (ENNReal.div_lt_of_lt_mul' ?_)
  rw [← div_eq_mul_inv, ENNReal.lt_div_iff_mul_lt (by simp) (by simp)]
  exact_mod_cast (by omega :
    ((q + 3 * FinEnum.card ι + 4).choose 2 + 2) * 2 ^ 126 < Fintype.card F)

end GroupModel
