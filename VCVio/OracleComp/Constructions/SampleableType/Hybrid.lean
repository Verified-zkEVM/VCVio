/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import VCVio.OracleComp.Constructions.SampleableType.Basic
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Hybrid arguments for Boolean games

Bounds on the Boolean distance `MeasureTheory.Measure.boolDist` (the absolute difference of the
probabilities of returning `true`) and the Boolean bias `MeasureTheory.Measure.boolBias` of
`Bool`-valued games, through a chain of intermediate games.

In the partition hybrid, two games `run₀ >>= out₀` and `run₁ >>= out₁` tag the result of their
first phase with a value in `τ`. On a finite set `S` of tags, the game
`ProbComp.PartitionHybrid.hybrid` returns a fair coin `$ᵗ Bool` instead of the output when the
tag is in `S`. The single-tag game `ProbComp.PartitionHybrid.hybridOnly` at a tag `t` keeps the
output only when the tag is `t`. The argument adds one tag at a time with
`ProbComp.boolDist_le_of_select_eq`.

The distance telescope `boolDist_evalDist_le_sum_range` holds in any monad with a measure
semantics. The bias telescope holds in `OracleComp spec` with answer measures
(`OracleSpec.AnswerMeasure spec`), where every computation has total mass one. The partition
hybrid is stated in `ProbComp`, whose queries are answered uniformly (`unifSpec`).

## Main statements

* `boolDist_evalDist_le_sum_range`: the distance between the end games `H 0` and `H N` of a
  sequence is at most the sum of the distances between adjacent games. It is
  `MeasureTheory.Measure.boolDist_le_sum_range` at the output measures.
* `OracleComp.boolBias_evalDist_le_add_two_mul_sum_range`: the bias of `H 0` is at most the bias
  of `H N` plus twice that sum.
* `ProbComp.PartitionHybrid.boolDist_bind_le_sum_of_evalDist_hybrid_eq`: suppose that the
  partition hybrids of the two games on a finite set `T` have the same output measure. Then the
  distance between the two games is at most the sum over `t ∈ T` of the distances between their
  single-tag games at `t`.
* `ProbComp.boolDist_le_of_select_eq`: the step of the partition hybrid. For `i = 0, 1`, suppose
  that choosing with a fair bit between `xᵢ` and a fair coin has the output measure of choosing
  between `yᵢ` and `zᵢ`. Then the distance between `x₀` and `x₁` is at most the distance between
  `y₀` and `y₁` plus that between `z₀` and `z₁`.

The statements adapt boolDist_hybrid_le_sum_range, boolBias_hybrid_le_add_two_mul_sum_range,
gameKill, gameOnlyTag, gameKill_empty, evalDist_select_gameKill_insert, gameKill_boolDist_insert,
gameKill_boolDist_union_le and boolDist_le_sum_finset_of_gameKill in Google DeepMind's
code-verification repository at `808b4b7` (`Computational/Proofs/GameHop/GlobalHybrid.lean`).
DeepMind's gameKill and gameOnlyTag are `ProbComp.PartitionHybrid.hybrid` and
`ProbComp.PartitionHybrid.hybridOnly`. DeepMind states both telescopes for `ProbComp`. Here the
distance telescope holds in any monad with a measure semantics, and the bias telescope in
`OracleComp spec` with answer measures. The tag type is universe polymorphic, and the insertion
and union bounds need no hypothesis that the added tags lie outside `S`.
-/

public section

open MeasureTheory OracleComp
open scoped ENNReal

universe u v

/-! ## Telescopes -/

/-- **Hybrid telescope.** Let `m` be a monad with a measure semantics. The Boolean distance between
the output measures of `H 0` and `H N` is at most the sum of the distances between `H k` and
`H (k + 1)` for `k < N`. -/
theorem boolDist_evalDist_le_sum_range {m : Type → Type v} [EvalDistSemantics m]
    (H : ℕ → m Bool) (N : ℕ) :
    𝒟[H 0].boolDist 𝒟[H N] ≤ ∑ k ∈ Finset.range N, 𝒟[H k].boolDist 𝒟[H (k + 1)] :=
  Measure.boolDist_le_sum_range (fun k ↦ 𝒟[H k]) N

namespace OracleComp

/-- **Hybrid telescope for the bias.** Let `H` be a sequence of computations in `OracleComp spec`
with answer measures. The Boolean bias of `H 0` is at most the bias of `H N` plus twice the sum of
the Boolean distances between `H k` and `H (k + 1)` for `k < N`. -/
theorem boolBias_evalDist_le_add_two_mul_sum_range {ι : Type u} {spec : OracleSpec.{u, 0} ι}
    [OracleSpec.AnswerMeasure spec] (H : ℕ → OracleComp spec Bool) (N : ℕ) :
    𝒟[H 0].boolBias ≤
      𝒟[H N].boolBias + 2 * ∑ k ∈ Finset.range N, 𝒟[H k].boolDist 𝒟[H (k + 1)] := by
  have (mx : OracleComp spec Bool) : IsProbabilityMeasure 𝒟[mx] :=
    ⟨evalDist_apply_univ_eq_one mx⟩
  calc 𝒟[H 0].boolBias ≤ 𝒟[H N].boolBias + 2 * 𝒟[H 0].boolDist 𝒟[H N] :=
        Measure.boolBias_le_add_two_mul_boolDist _ _
    _ ≤ _ := by
        gcongr
        exact boolDist_evalDist_le_sum_range H N

end OracleComp

namespace ProbComp

/-! ## Partition hybrid -/

/-- Suppose that choosing with a fair bit between `x` and a fair coin `$ᵗ Bool` has the output
measure of choosing between `y` and `z`. Then the masses of `true` under `x` and under the coin
add up to those under `y` and `z`. -/
private lemma apply_true_add_eq_of_select_eq {x y z : ProbComp Bool}
    (h : 𝒟[do let b ← ($ᵗ Bool); if b then x else $ᵗ Bool] =
      𝒟[do let b ← ($ᵗ Bool); if b then y else z]) :
    𝒟[x] {true} + 𝒟[($ᵗ Bool : ProbComp Bool)] {true} = 𝒟[y] {true} + 𝒟[z] {true} := by
  have h' : 𝒟[do let b ← ($ᵗ Bool); if b then x else $ᵗ Bool] {true} =
      𝒟[do let b ← ($ᵗ Bool); if b then y else z] {true} := by rw [h]
  rw [evalDist_uniformBool_ite_apply _ _ (measurableSet_singleton true),
    evalDist_uniformBool_ite_apply _ _ (measurableSet_singleton true)] at h'
  calc _ = (𝒟[x] {true} + 𝒟[($ᵗ Bool : ProbComp Bool)] {true}) / 2 * 2 :=
        (ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ = (𝒟[y] {true} + 𝒟[z] {true}) / 2 * 2 := by rw [h']
    _ = _ := ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- One side of `boolDist_le_of_select_eq`: the mass of `true` under `x₀` exceeds that under `x₁`
by at most the two distances. -/
private lemma apply_true_le_of_select_eq {x₀ x₁ y₀ y₁ z₀ z₁ : ProbComp Bool}
    (h₀ : 𝒟[do let b ← ($ᵗ Bool); if b then x₀ else $ᵗ Bool] =
      𝒟[do let b ← ($ᵗ Bool); if b then y₀ else z₀])
    (h₁ : 𝒟[do let b ← ($ᵗ Bool); if b then x₁ else $ᵗ Bool] =
      𝒟[do let b ← ($ᵗ Bool); if b then y₁ else z₁]) :
    𝒟[x₀] {true} ≤ 𝒟[x₁] {true} + (𝒟[y₀].boolDist 𝒟[y₁] + 𝒟[z₀].boolDist 𝒟[z₁]) := by
  refine (ENNReal.add_le_add_iff_right
    (measure_ne_top 𝒟[($ᵗ Bool : ProbComp Bool)] {true})).1 ?_
  rw [apply_true_add_eq_of_select_eq h₀, add_right_comm, apply_true_add_eq_of_select_eq h₁]
  calc 𝒟[y₀] {true} + 𝒟[z₀] {true}
      ≤ (𝒟[y₁] {true} + 𝒟[y₀].boolDist 𝒟[y₁]) + (𝒟[z₁] {true} + 𝒟[z₀].boolDist 𝒟[z₁]) :=
        add_le_add (Measure.apply_true_le_add_boolDist _ _)
          (Measure.apply_true_le_add_boolDist _ _)
    _ = _ := add_add_add_comm _ _ _ _

/-- **Splitting a distance through a fair selection bit.** Suppose that, for `i = 0, 1`, choosing
between `xᵢ` and a fair coin `$ᵗ Bool` with a fair bit has the output measure of choosing
between `yᵢ` and `zᵢ` with a fair bit. Then the Boolean distance between `x₀` and `x₁` is at
most the distance between `y₀` and `y₁` plus the distance between `z₀` and `z₁`.

This adapts `boolDist_le_of_select_eq` in Google DeepMind's code-verification repository at
`808b4b7` (`Computational/Proofs/GameHop/Advantage.lean`). -/
theorem boolDist_le_of_select_eq (x₀ x₁ y₀ y₁ z₀ z₁ : ProbComp Bool)
    (h₀ : 𝒟[do let b ← ($ᵗ Bool); if b then x₀ else $ᵗ Bool] =
      𝒟[do let b ← ($ᵗ Bool); if b then y₀ else z₀])
    (h₁ : 𝒟[do let b ← ($ᵗ Bool); if b then x₁ else $ᵗ Bool] =
      𝒟[do let b ← ($ᵗ Bool); if b then y₁ else z₁]) :
    𝒟[x₀].boolDist 𝒟[x₁] ≤ 𝒟[y₀].boolDist 𝒟[y₁] + 𝒟[z₀].boolDist 𝒟[z₁] := by
  refine Measure.boolDist_le_iff.2 ⟨apply_true_le_of_select_eq h₀ h₁, ?_⟩
  rw [Measure.boolDist_comm 𝒟[y₀], Measure.boolDist_comm 𝒟[z₀]]
  exact apply_true_le_of_select_eq h₁ h₀

namespace PartitionHybrid

variable {α β : Type} {τ : Type*} [DecidableEq τ]

/-- The partition hybrid on a finite set `S` of tags. It runs `run` to get `a`, then returns a
fair coin `$ᵗ Bool` if the tag `tag a` is in `S`, and runs `out a` otherwise. -/
@[expose]
def hybrid (run : ProbComp α) (tag : α → τ) (out : α → ProbComp Bool) (S : Finset τ) :
    ProbComp Bool := do
  let a ← run
  if tag a ∈ S then $ᵗ Bool else out a

/-- The single-tag game at a tag `t`: run `run` to get `a`, then run `out a` if the tag `tag a`
is `t`, and return a fair coin `$ᵗ Bool` otherwise. -/
@[expose]
def hybridOnly (run : ProbComp α) (tag : α → τ) (out : α → ProbComp Bool) (t : τ) :
    ProbComp Bool := do
  let a ← run
  if tag a = t then out a else $ᵗ Bool

/-- The partition hybrid on no tags is the game `run >>= out`. -/
@[simp]
theorem hybrid_empty (run : ProbComp α) (tag : α → τ) (out : α → ProbComp Bool) :
    hybrid run tag out ∅ = run >>= out := by
  simp [hybrid]

/-- Two binds on the same `run` give a set the same total mass as two others when, at every
result of `run`, the continuations give it the same total mass. -/
private lemma evalDist_bind_apply_add_eq {run : ProbComp α} {f g f' g' : α → ProbComp Bool}
    {s : Set Bool} (hs : MeasurableSet s)
    (h : ∀ a, 𝒟[f a] s + 𝒟[g a] s = 𝒟[f' a] s + 𝒟[g' a] s) :
    𝒟[run >>= f] s + 𝒟[run >>= g] s = 𝒟[run >>= f'] s + 𝒟[run >>= g'] s := by
  let : MeasurableSpace α := ⊤
  simp only [evalDist_bind_of_discrete, Measure.bind_apply hs Measurable.of_discrete.aemeasurable]
  rw [← lintegral_add_left (f := fun a ↦ 𝒟[f a] s) Measurable.of_discrete,
    ← lintegral_add_left (f := fun a ↦ 𝒟[f' a] s) Measurable.of_discrete]
  exact lintegral_congr h

/-- **Adding one tag.** Let `t` be a tag outside `S`, and choose with a fair bit. Choosing between
the partition hybrid on `S` and a fair coin has the output measure of choosing between the
partition hybrid on `insert t S` and the single-tag game at `t`. -/
theorem evalDist_select_hybrid_insert (run : ProbComp α) (tag : α → τ)
    (out : α → ProbComp Bool) {S : Finset τ} {t : τ} (ht : t ∉ S) :
    𝒟[do let b ← ($ᵗ Bool); if b then hybrid run tag out S else $ᵗ Bool] =
      𝒟[do
        let b ← ($ᵗ Bool)
        if b then hybrid run tag out (insert t S) else hybridOnly run tag out t] := by
  ext s hs
  rw [evalDist_uniformBool_ite_apply _ _ hs, evalDist_uniformBool_ite_apply _ _ hs]
  congr 1
  rw [← evalDist_bind_const run ($ᵗ Bool)]
  refine evalDist_bind_apply_add_eq hs fun a ↦ ?_
  by_cases hS : tag a ∈ S
  · have hne : tag a ≠ t := fun h ↦ ht (h ▸ hS)
    simp [hS, hne]
  · by_cases hta : tag a = t
    · simp [hta, ht, add_comm]
    · simp [hS, hta]

variable (run₀ : ProbComp α) (tag₀ : α → τ) (out₀ : α → ProbComp Bool)
  (run₁ : ProbComp β) (tag₁ : β → τ) (out₁ : β → ProbComp Bool)

/-- **Adding one tag to both games.** The Boolean distance between the partition hybrids of two
games on `S` is at most their distance on `insert t S` plus the distance between their single-tag
games at `t`. -/
theorem boolDist_hybrid_le_insert_add (S : Finset τ) (t : τ) :
    𝒟[hybrid run₀ tag₀ out₀ S].boolDist 𝒟[hybrid run₁ tag₁ out₁ S] ≤
      𝒟[hybrid run₀ tag₀ out₀ (insert t S)].boolDist
          𝒟[hybrid run₁ tag₁ out₁ (insert t S)] +
        𝒟[hybridOnly run₀ tag₀ out₀ t].boolDist 𝒟[hybridOnly run₁ tag₁ out₁ t] := by
  by_cases ht : t ∈ S
  · rw [Finset.insert_eq_of_mem ht]
    exact le_self_add
  · exact boolDist_le_of_select_eq _ _ _ _ _ _ (evalDist_select_hybrid_insert run₀ tag₀ out₀ ht)
      (evalDist_select_hybrid_insert run₁ tag₁ out₁ ht)

/-- **Adding a set of tags to both games.** Let `S` and `T` be finite sets of tags. The Boolean
distance between the partition hybrids of two games on `S` is at most their distance on `S ∪ T`
plus a sum over `t ∈ T`. Each term of the sum is the distance between their single-tag games at
`t`. -/
theorem boolDist_hybrid_le_union_add_sum (S T : Finset τ) :
    𝒟[hybrid run₀ tag₀ out₀ S].boolDist 𝒟[hybrid run₁ tag₁ out₁ S] ≤
      𝒟[hybrid run₀ tag₀ out₀ (S ∪ T)].boolDist 𝒟[hybrid run₁ tag₁ out₁ (S ∪ T)] +
        ∑ t ∈ T, 𝒟[hybridOnly run₀ tag₀ out₀ t].boolDist 𝒟[hybridOnly run₁ tag₁ out₁ t] := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert t T htT ih =>
    calc _ ≤ _ := ih
      _ ≤ _ := add_le_add
          (boolDist_hybrid_le_insert_add run₀ tag₀ out₀ run₁ tag₁ out₁ (S ∪ T) t) le_rfl
      _ = _ := by rw [Finset.union_insert, Finset.sum_insert htT, add_assoc]

/-- **Partition hybrid.** Let two games `run₀ >>= out₀` and `run₁ >>= out₁` tag the result of
their first phase in `τ`. Suppose that their partition hybrids on a finite set `T` of tags have
the same output measure. Then the Boolean distance between the two games is at most the sum over
`t ∈ T` of the distances between their single-tag games at `t`. When every result of each first
phase has its tag in `T`, both partition hybrids on `T` have the output measure of the fair coin,
so the hypothesis holds. -/
theorem boolDist_bind_le_sum_of_evalDist_hybrid_eq (T : Finset τ)
    (hT : 𝒟[hybrid run₀ tag₀ out₀ T] = 𝒟[hybrid run₁ tag₁ out₁ T]) :
    𝒟[run₀ >>= out₀].boolDist 𝒟[run₁ >>= out₁] ≤
      ∑ t ∈ T, 𝒟[hybridOnly run₀ tag₀ out₀ t].boolDist 𝒟[hybridOnly run₁ tag₁ out₁ t] := by
  simpa [hT] using boolDist_hybrid_le_union_add_sum run₀ tag₀ out₀ run₁ tag₁ out₁ ∅ T

end PartitionHybrid

end ProbComp
