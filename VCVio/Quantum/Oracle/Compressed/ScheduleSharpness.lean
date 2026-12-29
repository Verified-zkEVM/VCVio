/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.ScheduleSearch

/-!
# Optimal width schedule multiplier

At price 4/N per lane the ratio of final success to price tends to the
square of the sum of square roots of the widths. The same coefficient
bounds every finite experiment whose widths are smaller than N.
-/

public section
namespace Quantum.ScheduleSearch
open Real Filter
open scoped Topology
noncomputable section

/-- Sum of the square roots of all scheduled widths. -/
@[expose] def roots (ks : List ℕ) := (ks.map fun k : ℕ => √(k : ℝ)).sum

/-- Sum of the half angles contributed by the scheduled batches. -/
@[expose] def total (ks : List ℕ) (N : ℕ) := (ks.map (theta N)).sum

theorem theta_tendsto_zero (k : ℕ) : Tendsto (fun N => theta N k) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => (k : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa [Function.comp_def, theta] using
    (continuous_arcsin.tendsto _).comp (continuous_sqrt.continuousAt.tendsto.comp h)

theorem sinc_mul (x : ℝ) : sinc x * x = sin x := by
  by_cases h : x = 0
  · simp [h]
  rw [sinc_of_ne_zero h, div_mul_cancel₀ _ h]

theorem scaled_angle (k : ℕ) :
    Tendsto (fun N : ℕ => √(N : ℝ) * theta N k) atTop (𝓝 (√(k : ℝ))) := by
  have t : Tendsto (fun N => sinc (theta N k)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_sinc.tendsto _).comp (theta_tendsto_zero k)
  have a : Tendsto (fun N => √(k : ℝ) / sinc (theta N k)) atTop (𝓝 (√(k : ℝ))) := by
    simpa using! (tendsto_const_nhds (x := √(k : ℝ))).div t one_ne_zero
  apply a.congr'
  filter_upwards [eventually_gt_atTop k, t.eventually_ne one_ne_zero] with N hk hn
  have hp : 0 < N := Nat.zero_lt_of_lt hk
  rw [div_eq_iff hn, mul_assoc, mul_comm (theta N k), sinc_mul, sin_theta hk,
    sqrt_div (by positivity), mul_div_cancel₀ _ (by positivity : √(N : ℝ) ≠ 0)]

theorem total_limit (ks : List ℕ) :
    Tendsto (total ks) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => √(N : ℝ) * total ks N) atTop (𝓝 (roots ks)) := by
  induction ks with
  | nil => unfold total; simp [roots]
  | cons k ks ih =>
    constructor
    · unfold total; simpa [total] using (theta_tendsto_zero k).add ih.1
    · simpa [total, roots, mul_add] using (scaled_angle k).add ih.2

/-- As the alphabet grows, acceptance divided by `4 / N` tends to the square of the sum of square
roots of the scheduled widths. -/
theorem ratio_limit (ks : List ℕ) :
    Tendsto (fun N => sin (2 * total ks N) ^ 2 / (4 / (N : ℝ))) atTop (𝓝 (roots ks ^ 2)) := by
  obtain ⟨ht,hs⟩ := total_limit ks
  have t : Tendsto (fun N => sinc (2 * total ks N)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_sinc.tendsto _).comp (ht.const_mul 2)
  have eq (N : ℕ) : sin (2 * total ks N) ^ 2 / (4 / (N : ℝ)) =
      (sinc (2 * total ks N) * (√(N : ℝ) * total ks N)) ^ 2 := by
    rw [div_div_eq_mul_div, ← sinc_mul, mul_pow, mul_pow, mul_pow, mul_pow, sq_sqrt (by positivity)]
    ring
  simp_rw [eq]
  simpa using (t.mul hs).pow 2

/-- For each valid schedule, acceptance is at most `4 / N` times the square of the sum of the
width square roots. -/
theorem accept_run_le {N : ℕ} (ks : List ℕ) (hn : 1 < N) (valid : ∀ k ∈ ks, k < N) (g : Fin N) :
    accept (run ks g) ≤ roots ks ^ 2 * (4 / (N : ℝ)) := by
  have h : |sin (total ks N)| ≤ roots ks / √(N : ℝ) := by
    induction ks with
    | nil => simp [total, roots]
    | cons k ks ih =>
      change |sin (theta N k + total ks N)| ≤ (√(k : ℝ) + roots ks) / √(N : ℝ)
      rw [add_div]
      refine (abs_sin_add_le _ _).trans (add_le_add ?_ (ih (fun i hi => valid i (by simp [hi]))))
      rw [sin_theta (valid k (by simp)), sqrt_div (by positivity), abs_of_nonneg (by positivity)]
  rw [accept_run_eq ks hn valid, two_mul]
  have ht := pow_le_pow_left₀ (abs_nonneg _) ((abs_sin_add_le _ _).trans (add_le_add h h)) 2
  rw [sq_abs, ← two_mul (roots ks / √(N : ℝ)), mul_pow, div_pow, sq_sqrt (by positivity)] at ht
  exact ht.trans_eq (by ring)

/-- For a fixed schedule ks, the bound 4K/N holds for every hidden label at all sufficiently
large sizes N exactly when K is at least the squared sum of the square roots of the widths. -/
theorem eventually_accept_run_le_iff (ks : List ℕ) (K : ℝ) :
    (∀ᶠ N : ℕ in atTop, ∀ g : Fin N, accept (run ks g) ≤ K * (4 / (N : ℝ))) ↔
      roots ks ^ 2 ≤ K := by
  have valid : ∀ᶠ N : ℕ in atTop, ∀ k ∈ ks, k < N := by
    filter_upwards [eventually_gt_atTop (ks.toFinset.sup id)] with N h k hk
    exact lt_of_le_of_lt (Finset.le_sup (f := id) (List.mem_toFinset.mpr hk)) h
  constructor
  · intro bound
    apply le_of_tendsto (ratio_limit ks)
    filter_upwards [eventually_gt_atTop 1, valid, bound] with N hn hv h
    have b := h ⟨0,by omega⟩
    rw [accept_run_eq ks hn hv] at b
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 4 / N)).mpr b
  · intro h
    filter_upwards [eventually_gt_atTop 1, valid] with N hn hv g
    exact (accept_run_le ks hn hv g).trans (mul_le_mul_of_nonneg_right h (by positivity))

/-- On a fixed schedule this coefficient never exceeds depth times work. -/
theorem roots_sq_le (ks : List ℕ) :
    roots ks ^ 2 ≤ (ks.length : ℝ) * ks.sum := by
  let f := fun i : Fin ks.length => √((ks.get i : ℕ) : ℝ)
  have eq : roots ks = ∑ i, f i := by
    rw [← List.sum_ofFn]
    have he : List.ofFn f = ks.map (fun k : ℕ => √(k : ℝ)) := by
      apply List.ext_getElem
      · simp only [List.length_ofFn, List.length_map]
      · intro i h1 h2
        rw [List.getElem_ofFn, List.getElem_map]
        rfl
    rw [he, roots]
  have totalSq : ∑ i, f i ^ 2 = (ks.sum : ℝ) := by
    simp only [f, sq_sqrt (Nat.cast_nonneg _)]
    rw [← Nat.cast_sum, ← List.sum_ofFn]
    simp
  rw [eq, ← totalSq]
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) f

end
end Quantum.ScheduleSearch
