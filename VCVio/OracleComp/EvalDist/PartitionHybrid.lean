/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import VCVio.OracleComp.EvalDist.Measure
public import ToMathlib.MeasureTheory.Measure.Bool

/-!
# The partition hybrid for Boolean games

Two games `run₀ >>= out₀` and `run₁ >>= out₁` return a `Bool` and tag the result of their first
phase with a value in `τ`. On a finite set `S` of tags, `OracleComp.PartitionHybrid.hybrid` runs a
fixed game `fallback` instead of the output when the tag is in `S`. The single-tag game
`OracleComp.PartitionHybrid.hybridOnly` at a tag `t` keeps the output only when the tag is `t`.
The distance of the two games is at most the sum over the tags of the distances of their
single-tag games, where the distance is `MeasureTheory.Measure.boolDist`, the absolute difference
of the probabilities of returning `true`.

The bounds hold for every `fallback`, because every computation in `OracleComp spec` with answer
measures has total mass one. The choice of `fallback` decides how a reduction answers a tag that it
does not handle: with a fair coin, such a tag gives no advantage.

## Main statements

* `OracleComp.PartitionHybrid.boolDist_bind_le_sum_of_forall_mem`: the bound when every tag of the
  two first phases lies in a finite set `T`.
* `OracleComp.PartitionHybrid.boolDist_bind_le_sum_of_evalDist_hybrid_eq`: the bound when the
  partition hybrids of the two games on `T` have the same output measure.
* `OracleComp.PartitionHybrid.evalDist_hybrid_add_eq`: the step of the argument. Adding a tag `t`
  to the set moves the outputs with that tag from the partition hybrid to the single-tag game.

The statements adapt gameKill, gameOnlyTag, gameKill_empty, gameKill_boolDist_insert,
gameKill_boolDist_union_le and boolDist_le_sum_finset_of_gameKill in Google DeepMind's
code-verification repository at `808b4b7` (`Computational/Proofs/GameHop/GlobalHybrid.lean`).
DeepMind's gameKill and gameOnlyTag are `OracleComp.PartitionHybrid.hybrid` and
`OracleComp.PartitionHybrid.hybridOnly` in `ProbComp`, with the fair coin as `fallback`.
-/

public section

open MeasureTheory
open scoped ENNReal

universe u

namespace OracleComp.PartitionHybrid

variable {ι : Type u} {spec : OracleSpec.{u, 0} ι} {α β : Type} {τ : Type*} [DecidableEq τ]

/-- The partition hybrid on a finite set `S` of tags. It runs `run` to get `a`, then runs
`fallback` if the tag `tag a` is in `S`, and `out a` otherwise. -/
@[expose]
def hybrid (fallback : OracleComp spec Bool) (run : OracleComp spec α) (tag : α → τ)
    (out : α → OracleComp spec Bool) (S : Finset τ) : OracleComp spec Bool := do
  let a ← run
  if tag a ∈ S then fallback else out a

/-- The single-tag game at a tag `t`: run `run` to get `a`, then run `out a` if the tag `tag a`
is `t`, and `fallback` otherwise. -/
@[expose]
def hybridOnly (fallback : OracleComp spec Bool) (run : OracleComp spec α) (tag : α → τ)
    (out : α → OracleComp spec Bool) (t : τ) : OracleComp spec Bool := do
  let a ← run
  if tag a = t then out a else fallback

variable (fallback : OracleComp spec Bool)

/-- The partition hybrid on no tags is the game `run >>= out`. -/
@[simp]
theorem hybrid_empty (run : OracleComp spec α) (tag : α → τ) (out : α → OracleComp spec Bool) :
    hybrid fallback run tag out ∅ = run >>= out := by
  simp [hybrid]

variable [OracleSpec.AnswerMeasure spec]

/-- When every result of `run` has its tag in `T`, the partition hybrid on `T` has the output
measure of `fallback`. -/
theorem evalDist_hybrid_eq_of_forall_mem (run : OracleComp spec α) (tag : α → τ)
    (out : α → OracleComp spec Bool) {T : Finset τ} (h : ∀ a ∈ support run, tag a ∈ T) :
    𝒟[hybrid fallback run tag out T] = 𝒟[fallback] := by
  rw [← evalDist_bind_const run fallback]
  exact evalDist_bind_congr_of_support _ _ _ fun a ha ↦ by simp [h a ha]

/-- **Adding one tag.** Let `t` be a tag outside `S`. The partition hybrid on `S` and `fallback`
together give each event the same mass as the partition hybrid on `insert t S` and the single-tag
game at `t` together. -/
theorem evalDist_hybrid_add_eq (run : OracleComp spec α) (tag : α → τ)
    (out : α → OracleComp spec Bool) {S : Finset τ} {t : τ} (ht : t ∉ S) :
    𝒟[hybrid fallback run tag out S] + 𝒟[fallback] =
      𝒟[hybrid fallback run tag out (insert t S)] + 𝒟[hybridOnly fallback run tag out t] := by
  let : MeasurableSpace α := ⊤
  ext s hs
  rw [← evalDist_bind_const run fallback]
  simp only [hybrid, hybridOnly, add_apply, evalDist_bind_of_discrete,
    Measure.bind_apply hs Measurable.of_discrete.aemeasurable]
  rw [← lintegral_add_left .of_discrete, ← lintegral_add_left .of_discrete]
  refine lintegral_congr fun a ↦ ?_
  by_cases hta : tag a = t
  · simp [hta, ht, add_comm]
  · simp [hta]

variable (run₀ : OracleComp spec α) (tag₀ : α → τ) (out₀ : α → OracleComp spec Bool)
  (run₁ : OracleComp spec β) (tag₁ : β → τ) (out₁ : β → OracleComp spec Bool)

/-- **Adding one tag to both games.** The Boolean distance between the partition hybrids of two
games on `S` is at most their distance on `insert t S` plus the distance between their single-tag
games at `t`. -/
theorem boolDist_hybrid_le_insert_add (S : Finset τ) (t : τ) :
    𝒟[hybrid fallback run₀ tag₀ out₀ S].boolDist 𝒟[hybrid fallback run₁ tag₁ out₁ S] ≤
      𝒟[hybrid fallback run₀ tag₀ out₀ (insert t S)].boolDist
          𝒟[hybrid fallback run₁ tag₁ out₁ (insert t S)] +
        𝒟[hybridOnly fallback run₀ tag₀ out₀ t].boolDist
          𝒟[hybridOnly fallback run₁ tag₁ out₁ t] := by
  by_cases ht : t ∈ S
  · rw [Finset.insert_eq_of_mem ht]
    exact le_self_add
  have : IsProbabilityMeasure 𝒟[fallback] := ⟨evalDist_apply_univ_eq_one fallback⟩
  calc 𝒟[hybrid fallback run₀ tag₀ out₀ S].boolDist 𝒟[hybrid fallback run₁ tag₁ out₁ S]
      = (𝒟[hybrid fallback run₀ tag₀ out₀ S] + 𝒟[fallback]).boolDist
          (𝒟[hybrid fallback run₁ tag₁ out₁ S] + 𝒟[fallback]) := by
        simp only [Measure.boolDist, ENNReal.absDiff, add_apply,
          ENNReal.add_sub_add_eq_sub_right (measure_ne_top 𝒟[fallback] {true})]
    _ ≤ _ := by
        rw [evalDist_hybrid_add_eq _ run₀ tag₀ out₀ ht, evalDist_hybrid_add_eq _ run₁ tag₁ out₁ ht]
        exact ENNReal.absDiff_add_add_le _ _ _ _

/-- **Adding a set of tags to both games.** Let `S` and `T` be finite sets of tags. The Boolean
distance between the partition hybrids of two games on `S` is at most their distance on `S ∪ T`
plus a sum over `t ∈ T`. Each term of the sum is the distance between their single-tag games at
`t`. -/
theorem boolDist_hybrid_le_union_add_sum (S T : Finset τ) :
    𝒟[hybrid fallback run₀ tag₀ out₀ S].boolDist 𝒟[hybrid fallback run₁ tag₁ out₁ S] ≤
      𝒟[hybrid fallback run₀ tag₀ out₀ (S ∪ T)].boolDist
          𝒟[hybrid fallback run₁ tag₁ out₁ (S ∪ T)] +
        ∑ t ∈ T, 𝒟[hybridOnly fallback run₀ tag₀ out₀ t].boolDist
          𝒟[hybridOnly fallback run₁ tag₁ out₁ t] := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert t T htT ih =>
    grw [ih, boolDist_hybrid_le_insert_add fallback run₀ tag₀ out₀ run₁ tag₁ out₁ (S ∪ T) t,
      Finset.union_insert, Finset.sum_insert htT, add_assoc]

/-- **Partition hybrid.** Let two games `run₀ >>= out₀` and `run₁ >>= out₁` tag the result of
their first phase in `τ`. Suppose that their partition hybrids on a finite set `T` of tags have
the same output measure. Then the Boolean distance between the two games is at most the sum over
`t ∈ T` of the distances between their single-tag games at `t`. -/
theorem boolDist_bind_le_sum_of_evalDist_hybrid_eq (T : Finset τ)
    (hT : 𝒟[hybrid fallback run₀ tag₀ out₀ T] = 𝒟[hybrid fallback run₁ tag₁ out₁ T]) :
    𝒟[run₀ >>= out₀].boolDist 𝒟[run₁ >>= out₁] ≤
      ∑ t ∈ T, 𝒟[hybridOnly fallback run₀ tag₀ out₀ t].boolDist
        𝒟[hybridOnly fallback run₁ tag₁ out₁ t] := by
  simpa [hT] using
    boolDist_hybrid_le_union_add_sum fallback run₀ tag₀ out₀ run₁ tag₁ out₁ ∅ T

/-- **Partition hybrid over all tags.** Let every result of the first phases `run₀` and `run₁` have
its tag in a finite set `T`. Then the Boolean distance between the games `run₀ >>= out₀` and
`run₁ >>= out₁` is at most the sum over `t ∈ T` of the distances between their single-tag games at
`t`. -/
theorem boolDist_bind_le_sum_of_forall_mem (T : Finset τ) (h₀ : ∀ a ∈ support run₀, tag₀ a ∈ T)
    (h₁ : ∀ a ∈ support run₁, tag₁ a ∈ T) :
    𝒟[run₀ >>= out₀].boolDist 𝒟[run₁ >>= out₁] ≤
      ∑ t ∈ T, 𝒟[hybridOnly fallback run₀ tag₀ out₀ t].boolDist
        𝒟[hybridOnly fallback run₁ tag₁ out₁ t] :=
  boolDist_bind_le_sum_of_evalDist_hybrid_eq fallback run₀ tag₀ out₀ run₁ tag₁ out₁ T <|
    (evalDist_hybrid_eq_of_forall_mem fallback run₀ tag₀ out₀ h₀).trans
      (evalDist_hybrid_eq_of_forall_mem fallback run₁ tag₁ out₁ h₁).symm

end OracleComp.PartitionHybrid
