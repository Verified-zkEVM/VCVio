/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import VCVio.OracleComp.Constructions.SampleableType.Hybrid
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Checks for hybrid arguments on Boolean games

Checks of the telescopes and the partition hybrid of
`VCVio/OracleComp/Constructions/SampleableType/Hybrid.lean`. Each bound holds with equality at an
instance, and the empty set of tags is checked. A hypothesis of the partition hybrid holds while
its bound is not zero. The distance telescope is also checked in `OptionT ProbComp`, and the
partition hybrid with tags in `Type 1`.
-/

public section

open MeasureTheory ProbComp.PartitionHybrid
open scoped ENNReal

namespace VCVioTest.SampleableTypeHybrid

/-! ## Telescopes

The two bounds are attained at a sequence of games `H` starting `pure true`, `$ᵗ Bool`,
`pure false`, so neither the sum nor the factor `2` can be lowered. Each example proves one
inequality by its lemma and the reverse inequality by computing both sides. It stops building if
the lemma gains a hypothesis or states a larger bound. The bias example applies the `OracleComp`
statement in `ProbComp`. The distance telescope is also used once in `OptionT ProbComp`, whose
computations can lose mass. This is the generality its docstring states, which no caller of the
library exercises: the telescope needs no total mass one. -/

/-- The telescope is attained at `N = 2`: the end games are at distance `1`, and each of the two
steps is at distance `1 / 2`. -/
example (H : ℕ → ProbComp Bool) (h₀ : H 0 = pure true) (h₁ : H 1 = $ᵗ Bool)
    (h₂ : H 2 = pure false) :
    𝒟[H 0].boolDist 𝒟[H 2] = ∑ k ∈ Finset.range 2, 𝒟[H k].boolDist 𝒟[H (k + 1)] := by
  have half : ENNReal.absDiff 1 2⁻¹ = 2⁻¹ := by
    rw [ENNReal.absDiff, ENNReal.one_sub_inv_two, tsub_eq_zero_of_le (by norm_num), add_zero]
  refine le_antisymm (boolDist_evalDist_le_sum_range H 2) ?_
  simp [h₀, h₁, h₂, Finset.sum_range_succ, Measure.boolDist, half, ENNReal.inv_two_add_inv_two]

/-- The bias telescope is attained at `N = 1`. The bias of `pure true` is `1`, the bias of
`$ᵗ Bool` is `0` and their distance is `1 / 2`, so the factor `2` cannot be lowered. -/
example (H : ℕ → ProbComp Bool) (h₀ : H 0 = pure true) (h₁ : H 1 = $ᵗ Bool) :
    𝒟[H 0].boolBias =
      𝒟[H 1].boolBias + 2 * ∑ k ∈ Finset.range 1, 𝒟[H k].boolDist 𝒟[H (k + 1)] := by
  have half : ENNReal.absDiff 1 2⁻¹ = 2⁻¹ := by
    rw [ENNReal.absDiff, ENNReal.one_sub_inv_two, tsub_eq_zero_of_le (by norm_num), add_zero]
  refine le_antisymm (OracleComp.boolBias_evalDist_le_add_two_mul_sum_range H 1) ?_
  simp [h₀, h₁, Measure.boolBias, Measure.boolDist, half,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- The distance telescope in `OptionT ProbComp`. -/
example (H : ℕ → OptionT ProbComp Bool) (N : ℕ) :
    𝒟[H 0].boolDist 𝒟[H N] ≤ ∑ k ∈ Finset.range N, 𝒟[H k].boolDist 𝒟[H (k + 1)] :=
  boolDist_evalDist_le_sum_range H N

/-! ## Partition hybrid

The games `pure true` and `pure false` after a trivial first phase, tagged by `()`. On the set
`{()}` both partition hybrids have the output measure of the fair coin, so the hypothesis of
`ProbComp.PartitionHybrid.boolDist_bind_le_sum_of_evalDist_hybrid_eq` holds, unfolding `hybrid`
through an ordinary import. Its bound is `1`, the distance of the two games. These checks fail if
`hybrid` or `hybridOnly` stops unfolding, or computes another game. The last check, with tags in
`Type 1`, fails if the tag type is tied to `Type`. -/

/-- The partition hybrids on `{()}` have the same output measure. -/
example : 𝒟[hybrid (pure () : ProbComp Unit) (fun _ ↦ ()) (fun _ ↦ pure true) {()}] =
    𝒟[hybrid (pure () : ProbComp Unit) (fun _ ↦ ()) (fun _ ↦ pure false) {()}] := by
  simp [hybrid]

/-- The bound of the partition hybrid is attained, and it is not zero. -/
example : 𝒟[(pure () : ProbComp Unit) >>= fun _ ↦ pure true].boolDist
      𝒟[(pure () : ProbComp Unit) >>= fun _ ↦ pure false] =
    ∑ t ∈ ({()} : Finset Unit),
      𝒟[hybridOnly (pure () : ProbComp Unit) (fun _ ↦ ()) (fun _ ↦ pure true) t].boolDist
        𝒟[hybridOnly (pure () : ProbComp Unit) (fun _ ↦ ()) (fun _ ↦ pure false) t] := by
  simp [hybridOnly, Measure.boolDist]

/-- With no tags, the partition hybrid is the game itself (`hybrid_empty` as a `simp` lemma):
the hypothesis is the equality of the two output measures, and the bound is `0`. -/
example (run₀ run₁ : ProbComp ℕ) (out₀ out₁ : ℕ → ProbComp Bool)
    (h : 𝒟[run₀ >>= out₀] = 𝒟[run₁ >>= out₁]) :
    𝒟[run₀ >>= out₀].boolDist 𝒟[run₁ >>= out₁] = 0 := by
  simpa using boolDist_bind_le_sum_of_evalDist_hybrid_eq run₀ (fun _ ↦ ()) out₀ run₁
    (fun _ ↦ ()) out₁ ∅ (by simpa using h)

/-- The same boundary case with tags in `ULift.{1} Unit`, a type in `Type 1`: the tag type is
universe polymorphic. -/
example (run₀ run₁ : ProbComp ℕ) (out₀ out₁ : ℕ → ProbComp Bool)
    (h : 𝒟[run₀ >>= out₀] = 𝒟[run₁ >>= out₁]) :
    𝒟[run₀ >>= out₀].boolDist 𝒟[run₁ >>= out₁] = 0 := by
  simpa using boolDist_bind_le_sum_of_evalDist_hybrid_eq run₀
    (fun _ ↦ (ULift.up () : ULift.{1} Unit)) out₀ run₁ (fun _ ↦ ULift.up ()) out₁ ∅
    (by simpa using h)

end VCVioTest.SampleableTypeHybrid
