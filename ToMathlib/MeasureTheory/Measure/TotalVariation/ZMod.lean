/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Probability.UniformOn
public import ToMathlib.MeasureTheory.Measure.TotalVariation
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.ZMod.Basic
import ToCslib.Probability.UniformOn
import ToMathlib.MeasureTheory.Measure.Coupling.Maximal

/-!
# Statistical distance of a uniform residue modulo `n`

Reducing a uniform element of `Fin N` modulo `n` gives a distribution on `ZMod n`. It is uniform
exactly when `n` divides `N`. With `R = N % n`, each of the residues below `R` has one more
preimage than the others. The statistical distance to the uniform distribution on `ZMod n` is
exactly `R * (n - R) / (n * N)`.

The statement adapts `measureETVDist_sampleRandom64_liftChalTo64` in Google DeepMind's
code-verification repository (commit `808b4b7`,
`Computational/Proofs/SignalPqxdh/XeddsaRom/ForkingReduction.lean`). That lemma compares the dual
lift form, a uniform residue lifted to a uniform preimage, with uniform `Fin (2 ^ 512)`. There
`n = l25519`, and its bound `deltaWide` is the same value.
-/

public section

open ENNReal ProbabilityTheory

namespace MeasureTheory.Measure

/-- The elements of `Fin N` whose cast to `ZMod n` is `r` number `N / n`, plus one if the
representative of `r` is below `N % n`. -/
private theorem card_filter_natCast_eq (N n : ℕ) [NeZero n] (r : ZMod n) :
    (Finset.univ.filter fun x : Fin N => (x.val : ZMod n) = r).card =
      N / n + if r.val < N % n then 1 else 0 := by
  have hcount := Nat.count_modEq_card N (Nat.pos_of_neZero n) r.val
  rw [Nat.mod_eq_of_lt (ZMod.val_lt r), Nat.count_eq_card_filter_range] at hcount
  rw [← hcount, Finset.card_filter, Finset.card_filter]
  rw [← Fin.sum_univ_eq_sum_range (fun i => if i ≡ r.val [MOD n] then 1 else 0) N]
  refine Finset.sum_congr rfl fun x _ => if_congr ?_ rfl rfl
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]

/-- Summing `N - n * c` over the residues, where `c` is the class size of
`card_filter_natCast_eq`, gives `(N % n) * (n - N % n)`. -/
private theorem sum_sub_mul_count_eq (N n : ℕ) [NeZero n] :
    ∑ r : ZMod n, (N - n * (N / n + if r.val < N % n then 1 else 0)) =
      N % n * (n - N % n) := by
  have hR : N % n < n := Nat.mod_lt N (Nat.pos_of_neZero n)
  have hterm : ∀ i : ℕ, N - n * (N / n + if i < N % n then 1 else 0) =
      if i < N % n then 0 else N % n := by
    intro i
    have hdiv := Nat.div_add_mod N n
    split_ifs <;> rw [Nat.mul_add] <;> omega
  have hbij : Function.Bijective fun i : Fin n => (i.val : ZMod n) := by
    rw [Fintype.bijective_iff_injective_and_card, ZMod.card, Fintype.card_fin]
    refine ⟨fun i j hij => Fin.ext ?_, rfl⟩
    have := congrArg ZMod.val hij
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt,
      Nat.mod_eq_of_lt j.isLt] at this
  rw [← Fintype.sum_bijective _ hbij (fun i : Fin n => if i.val < N % n then 0 else N % n) _
    fun i => by rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, hterm]]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < N % n then 0 else N % n) n,
    show Finset.range n = Finset.range (N % n + (n - N % n)) by rw [Nat.add_sub_cancel' hR.le],
    Finset.sum_range_add]
  have h1 : ∑ i ∈ Finset.range (N % n), (if i < N % n then 0 else N % n) = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [Finset.mem_range.mp hi]
  have h2 : ∑ i ∈ Finset.range (n - N % n), (if N % n + i < N % n then 0 else N % n) =
      (n - N % n) * (N % n) := by
    simp
  rw [h1, h2, zero_add, Nat.mul_comm]

/-- Reducing a uniform element of `Fin N` modulo `n` gives a distribution at statistical distance
exactly `(N % n) * (n - N % n) / (n * N)` from the uniform distribution on `ZMod n`. This holds
for all positive `N` and `n`: the distance is zero when `n` divides `N`, and `1 - N / n` in
`ℝ≥0∞` when `N < n`. -/
theorem statEDist_map_natCast_uniformOn_zmod (N n : ℕ) [NeZero N] [NeZero n]
    [MeasurableSpace (ZMod n)] [MeasurableSingletonClass (ZMod n)] :
    ((uniformOn Set.univ : Measure (Fin N)).map fun x => (x.val : ZMod n)).statEDist
        (uniformOn Set.univ) =
      ((N % n * (n - N % n) : ℕ) : ℝ≥0∞) / (n * N) := by
  classical
  have hf : Measurable fun x : Fin N => (x.val : ZMod n) := Measurable.of_discrete
  have : IsProbabilityMeasure
      ((uniformOn Set.univ : Measure (Fin N)).map fun x => (x.val : ZMod n)) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hN : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hn : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hinv : (n : ℝ≥0∞)⁻¹ = N / (n * N) := by
    rw [← one_div, ← ENNReal.mul_div_mul_right 1 n hN (natCast_ne_top N), one_mul]
  have hpoint : ∀ r : ZMod n, (uniformOn Set.univ : Measure (ZMod n)) {r} -
      ((uniformOn Set.univ : Measure (Fin N)).map fun x => (x.val : ZMod n)) {r} =
      ((N - n * (N / n + if r.val < N % n then 1 else 0) : ℕ) : ℝ≥0∞) / (n * N) := by
    intro r
    have hpre : (fun x : Fin N => (x.val : ZMod n)) ⁻¹' {r} =
        ↑(Finset.univ.filter fun x : Fin N => (x.val : ZMod n) = r) := by
      ext x
      simp
    rw [uniformOn_univ_apply_singleton, Measure.map_apply hf (measurableSet_singleton r), hpre,
      uniformOn_univ, Measure.count_apply_finset, card_filter_natCast_eq, ZMod.card,
      Fintype.card_fin, hinv, ← ENNReal.mul_div_mul_left _ (N : ℝ≥0∞) hn (natCast_ne_top n),
      ← ENNReal.sub_div fun _ _ => mul_ne_zero hn hN, ← Nat.cast_mul, ← ENNReal.natCast_sub]
  rw [statEDist_comm, statEDist_eq_sum_tsub (F := Finset.univ) (by simp) (by simp),
    Finset.sum_congr rfl fun r _ => hpoint r, ← ENNReal.sum_div, ← Nat.cast_sum,
    sum_sub_mul_count_eq]

end MeasureTheory.Measure
