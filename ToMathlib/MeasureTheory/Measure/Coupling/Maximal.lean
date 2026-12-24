/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import ToCslib.MeasureTheory.Measure.Coupling
public import ToMathlib.MeasureTheory.Measure.TotalVariation
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Sub

/-!
# Maximal couplings of finitely supported measures

Two probability measures concentrated on a common finite set `F` overlap by
`∑ a ∈ F, min (μ {a}) (ν {a})`, and their statistical distance is one minus this overlap. No
coupling puts more than the overlap `min (μ {a}) (ν {a})` on a diagonal point, and
`maximalCoupling`, which puts the overlap on the diagonal and spreads the residual masses
independently, attains it.

Singleton domination by a measure concentrated on a finite set gives measure domination.
-/

public section

noncomputable section

open ENNReal

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- A measure concentrated on a finite set gives each event the mass of its points in that set. -/
theorem apply_eq_sum_indicator_of_compl_eq_zero {μ : Measure α} {F : Finset α}
    (hF : μ (↑F)ᶜ = 0) (s : Set α) : μ s = ∑ a ∈ F, s.indicator (fun a => μ {a}) a := by
  classical
  rw [Finset.sum_indicator_eq_sum_filter, sum_measure_singleton, Finset.coe_filter,
    ← measure_inter_conull hF, Set.inter_comm]
  rfl

/-- Measures concentrated on a common finite set agree when they agree on its points. -/
theorem ext_of_compl_eq_zero {μ ν : Measure α} {F : Finset α} (hμ : μ (↑F)ᶜ = 0)
    (hν : ν (↑F)ᶜ = 0) (h : ∀ a ∈ F, μ {a} = ν {a}) : μ = ν :=
  ext fun s _ => by
    rw [apply_eq_sum_indicator_of_compl_eq_zero hμ, apply_eq_sum_indicator_of_compl_eq_zero hν]
    refine Finset.sum_congr rfl fun a ha => ?_
    by_cases has : a ∈ s <;> simp [has, h a ha]

/-- A probability measure concentrated on a finite set has point masses summing to one. -/
theorem sum_apply_singleton_eq_one {μ : Measure α} [IsProbabilityMeasure μ] {F : Finset α}
    (hF : μ (↑F)ᶜ = 0) : ∑ a ∈ F, μ {a} = 1 := by
  rwa [sum_measure_singleton, ← prob_compl_eq_zero_iff F.measurableSet]

/-- Truncated subtraction distributes over a finite sum with a finite subtrahend. -/
private theorem sum_tsub_distrib_of_le {ι : Type*} (s : Finset ι) {f g : ι → ℝ≥0∞}
    (hg : ∑ i ∈ s, g i ≠ ⊤) (h : ∀ i ∈ s, g i ≤ f i) :
    ∑ i ∈ s, (f i - g i) = ∑ i ∈ s, f i - ∑ i ∈ s, g i := by
  refine ENNReal.eq_sub_of_add_eq hg ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => tsub_add_cancel_of_le (h i hi)

/-- Spreading a mass against weights normalized by their total returns the mass, whenever the
total is finite and vanishes only together with the mass. -/
private theorem sum_mul_div_self {ι : Type*} {F : Finset ι} {p : ι → ℝ≥0∞}
    (htop : ∑ i ∈ F, p i ≠ ⊤) (x : ℝ≥0∞) (hx : ∑ i ∈ F, p i = 0 → x = 0) :
    ∑ i ∈ F, p i * x / ∑ j ∈ F, p j = x := by
  simp_rw [mul_div_assoc, ← Finset.sum_mul]
  exact ENNReal.mul_div_cancel' hx (absurd · htop)

/-- Point masses of a probability measure over a finite set have a finite sum. -/
private theorem sum_apply_singleton_ne_top (μ : Measure α) [IsProbabilityMeasure μ]
    (s : Finset α) : ∑ a ∈ s, μ {a} ≠ ⊤ :=
  sum_measure_singleton.trans_ne (measure_ne_top μ _)

section overlap

variable {μ ν : Measure α} {F : Finset α}

/-- One minus the overlap is the total excess of the first measure over the second. -/
theorem one_sub_sum_min_eq_sum_tsub [IsProbabilityMeasure μ] (hμ : μ (↑F)ᶜ = 0) :
    1 - ∑ a ∈ F, min (μ {a}) (ν {a}) = ∑ a ∈ F, (μ {a} - ν {a}) := by
  have hfin : ∑ a ∈ F, min (μ {a}) (ν {a}) ≠ ⊤ :=
    ne_top_of_le_ne_top (sum_apply_singleton_ne_top μ F)
      (Finset.sum_le_sum fun a _ => min_le_left _ _)
  rw [← sum_apply_singleton_eq_one hμ,
    ← sum_tsub_distrib_of_le _ hfin fun a _ => min_le_left _ _]
  exact Finset.sum_congr rfl fun a _ => tsub_min

/-- The total excesses of each measure over the other agree. -/
theorem sum_tsub_comm [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (↑F)ᶜ = 0) (hν : ν (↑F)ᶜ = 0) :
    ∑ a ∈ F, (ν {a} - μ {a}) = ∑ a ∈ F, (μ {a} - ν {a}) := by
  rw [← one_sub_sum_min_eq_sum_tsub hν, ← one_sub_sum_min_eq_sum_tsub hμ]
  simp only [min_comm]

/-- The statistical distance between measures concentrated on a common finite set is the total
excess of the first over the second. -/
theorem statEDist_eq_sum_tsub [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (↑F)ᶜ = 0) (hν : ν (↑F)ᶜ = 0) :
    μ.statEDist ν = ∑ a ∈ F, (μ {a} - ν {a}) := by
  classical
  have hexcess {μ ν : Measure α} (hμ : μ (↑F)ᶜ = 0) (hν : ν (↑F)ᶜ = 0) (s : Set α) :
      μ s ≤ ν s + ∑ a ∈ F, (μ {a} - ν {a}) := by
    rw [apply_eq_sum_indicator_of_compl_eq_zero hμ, apply_eq_sum_indicator_of_compl_eq_zero hν,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases ha : a ∈ s <;> simp [ha, le_add_tsub]
  apply le_antisymm
  · exact iSup_le fun s => ENNReal.absDiff_le_iff.2
      ⟨hexcess hμ hν s, sum_tsub_comm hμ hν ▸ hexcess hν hμ s⟩
  · let t : Finset α := F.filter fun a => ν {a} < μ {a}
    calc ∑ a ∈ F, (μ {a} - ν {a}) = ∑ a ∈ t, (μ {a} - ν {a}) :=
          (Finset.sum_filter_of_ne fun a _ h => tsub_pos_iff_lt.1 (pos_iff_ne_zero.2 h)).symm
      _ = μ ↑t - ν ↑t := by
          rw [sum_tsub_distrib_of_le _ (sum_apply_singleton_ne_top ν t)
            fun a ha => (Finset.mem_filter.1 ha).2.le, sum_measure_singleton, sum_measure_singleton]
      _ ≤ μ.statEDist ν := le_self_add.trans (absDiff_apply_le_statEDist μ ν t.measurableSet)

/-- The statistical distance between measures concentrated on a common finite set is one minus
their overlap. -/
theorem statEDist_eq_one_sub_sum_min [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (↑F)ᶜ = 0) (hν : ν (↑F)ᶜ = 0) :
    μ.statEDist ν = 1 - ∑ a ∈ F, min (μ {a}) (ν {a}) := by
  rw [statEDist_eq_sum_tsub hμ hν, one_sub_sum_min_eq_sum_tsub hμ]

end overlap

/-- A measure concentrated on a finite set integrates a function as a finite sum. -/
theorem lintegral_eq_sum_of_compl_eq_zero {μ : Measure α} {F : Finset α} (hF : μ (↑F)ᶜ = 0)
    (f : α → ℝ≥0∞) : ∫⁻ x, f x ∂μ = ∑ x ∈ F, f x * μ {x} := by
  rw [← lintegral_finset, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hF)]

/-- No coupling puts more than the overlap on a diagonal point. -/
theorem IsCoupling.apply_diag_le {μ ν : Measure α} {c : Measure (α × α)}
    (hc : IsCoupling c μ ν) (a : α) : c {(a, a)} ≤ min (μ {a}) (ν {a}) := by
  have ha := measurableSet_singleton a
  rw [← hc.fst_eq, ← hc.snd_eq, Measure.fst_apply ha, Measure.snd_apply ha]
  exact le_min (measure_mono (by simp)) (measure_mono (by simp))

/-- The maximal coupling of two measures on a finite set: the overlap `min (μ {a}) (ν {a})` sits
on the diagonal, and the residual masses are spread independently. -/
def maximalCoupling (F : Finset α) (μ ν : Measure α) : Measure (α × α) :=
  (∑ a ∈ F, min (μ {a}) (ν {a}) • dirac (a, a)) +
    ∑ a ∈ F, ∑ b ∈ F,
      ((μ {a} - ν {a}) * (ν {b} - μ {b}) / ∑ c ∈ F, (μ {c} - ν {c})) • dirac (a, b)

section maximal

variable {μ ν : Measure α} {F : Finset α}

/-- The maximal coupling of two probability measures concentrated on a finite set is a
coupling. -/
theorem isCoupling_maximalCoupling [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (↑F)ᶜ = 0) (hν : ν (↑F)ᶜ = 0) :
    IsCoupling (maximalCoupling F μ ν) μ ν := by
  classical
  have hsymm := sum_tsub_comm hμ hν
  have htop : ∑ c ∈ F, (μ {c} - ν {c}) ≠ ⊤ :=
    ne_top_of_le_ne_top (sum_apply_singleton_ne_top μ F)
      (Finset.sum_le_sum fun _ _ => tsub_le_self)
  have htop' : ∑ c ∈ F, (ν {c} - μ {c}) ≠ ⊤ := hsymm ▸ htop
  constructor
  · ext s hs
    rw [Measure.fst_apply hs, apply_eq_sum_indicator_of_compl_eq_zero hμ s, maximalCoupling]
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ (measurable_fst hs)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    by_cases has : a ∈ s
    · simp only [Set.indicator, Set.mem_preimage, has, ↓reduceIte, Pi.one_apply, mul_one]
      simp_rw [mul_comm (μ {a} - ν {a})]
      rw [← hsymm, sum_mul_div_self htop' (μ {a} - ν {a}) fun h0 =>
          (Finset.sum_eq_zero_iff.1 (hsymm ▸ h0)) a ha]
      exact (add_comm _ _).trans tsub_add_min
    · simp [Set.indicator, has]
  · ext s hs
    rw [Measure.snd_apply hs, apply_eq_sum_indicator_of_compl_eq_zero hν s, maximalCoupling]
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ (measurable_snd hs)]
    rw [Finset.sum_comm (s := F) (t := F), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    by_cases hbs : b ∈ s
    · simp only [Set.indicator, Set.mem_preimage, hbs, ↓reduceIte, Pi.one_apply, mul_one]
      rw [sum_mul_div_self htop (ν {b} - μ {b}) fun h0 =>
          (Finset.sum_eq_zero_iff.1 (hsymm.trans h0)) b hb, min_comm]
      exact (add_comm _ _).trans tsub_add_min
    · simp [Set.indicator, hbs]

/-- The maximal coupling puts at least the overlap on each diagonal point of the set. -/
theorem min_le_maximalCoupling_apply_diag {a : α} (ha : a ∈ F) :
    min (μ {a}) (ν {a}) ≤ maximalCoupling F μ ν {(a, a)} := by
  rw [maximalCoupling, add_apply]
  refine le_add_right ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) ha)
  simp

end maximal

/-- Singleton domination by a measure concentrated on a finite set gives measure domination. -/
theorem le_of_singleton_le_of_compl_null {μ ν : Measure α} (F : Finset α)
    (hF : μ (↑F)ᶜ = 0) (h : ∀ x ∈ F, μ {x} ≤ ν {x}) : μ ≤ ν := by
  classical
  refine Measure.le_iff.mpr fun T hT => ?_
  rw [apply_eq_sum_indicator_of_compl_eq_zero hF T, Finset.sum_indicator_eq_sum_filter]
  calc
    _ ≤ ∑ x ∈ F with x ∈ T, ν {x} :=
      Finset.sum_le_sum fun x hx => h x (Finset.mem_filter.mp hx).1
    _ = ν ↑(F.filter (· ∈ T)) := sum_measure_singleton
    _ ≤ ν T := measure_mono fun x hx => (Finset.mem_filter.mp hx).2

end MeasureTheory.Measure
