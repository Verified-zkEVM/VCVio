/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.ScheduleAlignment
public import VCVio.Quantum.Oracle.Compressed.TaggedSearch

/-!
# Search with different widths in different rounds

A query places a uniform hidden label in a superposition of permutations.
Lane j marks position j. The response register is in the minus state,
so the batch changes the sign exactly on permutations placing the label
in the first k positions. Public reflections align successive profiles.
-/

public section
namespace Quantum.ScheduleSearch
open Real Matrix AllowedTable AllowedTable.Parallel AllowedTable.Parallel.TaggedDepth
open scoped RealInnerProductSpace
noncomputable section

variable {N k : ℕ}

/-- A lane tests whether the distinguished label is at its position. -/
@[expose] def answers (g : Fin N) (_ : Empty → Unit) (p : Equiv.Perm (Fin N)) : Bits k :=
  fun j => if (p g).val = j.val then 1 else 0

/-- Each lane of the hidden-position test admits batch price `4 / N` for widths at most `N`. -/
theorem batchPrice_answers (N k : ℕ) [NeZero N] (hk : k ≤ N) :
    BatchPrice (fun _ : Empty => (∅ : Finset Unit)) (fun _ : Unit => k)
      (fun (_ : Unit) _ _ (_ : Equiv.Perm (Fin N)) _ => (0 : ZMod 2))
      (fun _ _ (g : Unit → Fin N) => answers (g ())) (4 * (1 / N : ℝ)) := by
  rw [← add_zero (4 * _), ← mul_zero (8 : ℝ)]
  refine batchPrice_of_tags _ _ _ (fun _ _ _ _ => .inr ())
    _ id (fun _ _ _ _ => ()) (fun _ _ _ z p j => decide ((p z).val = j.val))
    (fun c => nomatch c) (fun _ _ _ _ _ _ => rfl) Function.injective_id ?_
    (by positivity) ?_ (by intros; simp [laneLoss])
  · intro _ _ g p j hg f
    have h : (p (g ())).val ≠ j.val := by simpa using hg () rfl
    simp [answers, h]
  · intro _ _ p j _ _
    have e : (Finset.univ.filter fun z : Fin N => (p z).val = j.val) =
        {p.symm (j.castLE hk)} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [← p.apply_eq_iff_eq, Equiv.apply_symm_apply, Fin.ext_iff]
      rfl
    simp [e]

/-- Phase induced by a batch on the permutation amplitudes. -/
@[expose] def flip (k : ℕ) (g : Fin N) (v : Space N) : Space N :=
  WithLp.toLp 2 fun p => if (p g).val < k then -v p else v p

/-- Attach a uniform sign register. Its common normalization is suppressed. -/
@[expose] def signed (k : ℕ) (v : Space N) :
    EuclideanSpace ℂ ((Equiv.Perm (Fin N) × Bits k) × (Empty → Unit)) :=
  WithLp.toLp 2 fun i => (v i.1.1 : ℂ) * sign i.1.2

/-- The response register converts the bit query into a phase flip of the permutation amplitudes. -/
theorem tableOracle_signed (k : ℕ) (g : Fin N) (v : Space N) :
    tableOracle (answers g) •ᵥ signed k v = signed k (flip k g v) := by
  ext ⟨⟨p,b⟩,f⟩
  rw [ofLp_applyVec, tableOracle_mulVec]
  change (v p : ℂ) * sign (b - answers g f p) =
    ((if (p g).val < k then -v p else v p : ℝ) : ℂ) * sign b
  by_cases h : (p g).val < k
  · let j : Fin k := ⟨_,h⟩
    have he : answers g f p = read ((0 : Addr 0),j) f 0 := by
      ext i
      simp [answers, TaggedDepth.read, Fin.ext_iff, j]
    rw [he, read_sign]
    simp [h]
  · have he : answers g f p = (0 : Bits k) := by
      ext i
      simp [answers, show (p g).val ≠ i.val by omega]
    simp [he, h]

/-- Half the rotation angle contributed by width k. -/
@[expose] def theta (N k : ℕ) := arcsin (√((k : ℝ) / N))

theorem sin_theta (hk : k < N) : sin (theta N k) = √((k : ℝ) / N) := by
  have h : (k : ℝ) < N := by exact_mod_cast hk
  have hn := Nat.zero_lt_of_lt hk
  rw [theta, sin_arcsin (by linarith [sqrt_nonneg ((k : ℝ) / N)])
    (by rw [sqrt_le_iff]; exact ⟨by norm_num, by
      rw [one_pow, div_le_iff₀ (by positivity)]; simpa using h.le⟩)]

/-- Squared sine and cosine give the fractions inside and outside the prefix. -/
theorem theta_sq_counts (hk : k < N) :
    (N : ℝ) * sin (theta N k) ^ 2 = k ∧
    (N : ℝ) * cos (theta N k) ^ 2 = N - (k : ℝ) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hk
  have h : (N : ℝ) * sin (theta N k) ^ 2 = k := by
    rw [sin_theta hk, sq_sqrt (by positivity), mul_div_cancel₀ _ hn.ne']
  exact ⟨h, by linear_combination (N : ℝ) * sin_sq_add_cos_sq (theta N k) - h⟩

/-- Normalized centered indicator of a prefix of positions. -/
@[expose] def profile (N k : ℕ) (i : Fin N) : ℝ :=
  if i.val < k then cos (theta N k) / sin (theta N k)
  else -(sin (theta N k) / cos (theta N k))

/-- A centered position profile with unit mean square. -/
@[expose] def Good (f : Fin N → ℝ) := (∑ i, f i = 0) ∧ ∑ i, f i ^ 2 = (N : ℝ)

theorem sin_cos_theta_ne_zero (h : 0 < k) (hk : k < N) :
    sin (theta N k) ≠ 0 ∧ cos (theta N k) ≠ 0 := by
  obtain ⟨a,b⟩ := theta_sq_counts hk
  constructor <;> intro e
  · rw [e] at a
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at a
    exact (show (0 : ℝ) < k by positivity).ne a
  · rw [e] at b
    linarith [show (k : ℝ) < N by exact_mod_cast hk]

/-- A nonempty proper prefix gives a centred profile of unit mean square. -/
theorem good_profile (h : 0 < k) (hk : k < N) : Good (profile N k) := by
  have sum (a b : ℝ) : (∑ i : Fin N, if i.val < k then a else b) =
      k * a + ((N : ℝ) - k) * b := by
    have e : (Finset.univ.filter fun i : Fin N => i.val < k) = Finset.Iio ⟨k,hk⟩ := by
      ext i; simp [Fin.lt_def]
    have eq (i : Fin N) : (if i.val < k then a else b) =
        (if i.val < k then a - b else 0) + b := by split <;> simp
    simp_rw [eq, Finset.sum_add_distrib, ← Finset.sum_filter, e]
    simp [Fin.card_Iio]
    ring
  obtain ⟨hs,hc⟩ := sin_cos_theta_ne_zero h hk
  obtain ⟨a,b⟩ := theta_sq_counts hk
  constructor
  · unfold profile
    rw [sum, ← b, ← a]
    field_simp
    ring
  · simp only [profile, ite_pow, neg_sq]
    rw [sum, ← b, ← a]
    field_simp
    nlinarith [sin_sq_add_cos_sq (theta N k)]

/-- Uniform initial state in the convention of mean-square amplitudes. -/
@[expose] def flat (N : ℕ) : Space N := WithLp.toLp 2 fun _ => 1

/-- Angular coordinates in the plane of the uniform and hidden directions. -/
@[expose] def waveAt (f : Fin N → ℝ) (g : Fin N) (x : ℝ) :=
  cos x • flat N + sin x • vec f g

/-- Alignment preserves the angle when it moves a state between two normalized profile planes. -/
theorem align_waveAt {f b : Fin N → ℝ} (hf : Good f) (hb : Good b) (g : Fin N) (x : ℝ) :
    align f b (waveAt f g x) = waveAt b g x := by
  have fix : align f b (flat N) = flat N := by
    apply align_fixed
    intro i
    rw [inner_sub_left]
    simp [vec, flat, PiLp.inner_apply, sum_profile_eq_zero f i hf.1, sum_profile_eq_zero b i hb.1]
  rw [waveAt, map_add, map_smul, map_smul, fix,
    align_vec f b g hf.1 hb.1 (hf.2.trans hb.2.symm)]
  rfl

theorem wave_apply (h : 0 < k) (hk : k < N) (g : Fin N) (x : ℝ) (p : Equiv.Perm (Fin N)) :
    waveAt (profile N k) g x p =
      if (p g).val < k then sin (theta N k + x) / sin (theta N k)
      else cos (theta N k + x) / cos (theta N k) := by
  obtain ⟨hs,hc⟩ := sin_cos_theta_ne_zero h hk
  simp [waveAt, flat, vec, profile, sin_add, cos_add]
  split <;> field_simp; ring

theorem flip_wave (h : 0 < k) (hk : k < N) (g : Fin N) (x : ℝ) :
    flip k g (waveAt (profile N k) g x) =
      waveAt (profile N k) g (-(2 * theta N k + x)) := by
  ext p
  have e : theta N k + -(2 * theta N k + x) = -(theta N k + x) := by ring
  simp only [flip, wave_apply h hk, e, Real.sin_neg, Real.cos_neg, neg_div]
  split <;> simp_all only

/-- Encode the current direction into the width-k plane, query once, and
return to the common plane with the orthogonal direction reversed. -/
@[expose] def step (k : ℕ) (g : Fin N) (v : Space N) : Space N :=
  if k = 0 then v else
    align (profile N k) (-(profile N 1)) (flip k g (align (profile N 1) (profile N k) v))

theorem step_wave (hn : 1 < N) (hk : k < N) (g : Fin N) (x : ℝ) :
    step k g (waveAt (profile N 1) g x) = waveAt (profile N 1) g (2 * theta N k + x) := by
  by_cases he : k = 0
  · simp [he, step, theta]
  have h := Nat.pos_of_ne_zero he
  have hb := good_profile Nat.one_pos hn
  have neg : Good (-profile N 1) := by
    simp [Good, Finset.sum_neg_distrib, hb.1, hb.2]
  rw [step, ite_eq_right he, align_waveAt hb (good_profile h hk), flip_wave h hk,
    align_waveAt (good_profile h hk) neg]
  ext p
  simp [waveAt, vec, -neg_add_rev]

/-- Successive public changes of basis use the same hidden point throughout. -/
@[expose] def run (ks : List ℕ) (g : Fin N) := ks.foldl (fun v k => step k g v) (flat N)

theorem run_eq (ks : List ℕ) (hn : 1 < N) (valid : ∀ k ∈ ks, k < N) (g : Fin N) :
    run ks g = waveAt (profile N 1) g (2 * (ks.map (theta N)).sum) := by
  suffices ∀ x, ks.foldl (fun v k => step k g v) (waveAt (profile N 1) g x) =
      waveAt (profile N 1) g (2 * (ks.map (theta N)).sum + x) by
    simpa [run, show waveAt (profile N 1) g 0 = flat N by simp [waveAt]] using this 0
  induction ks with
  | nil => simp
  | cons k ks ih =>
    intro x
    rw [List.foldl_cons, step_wave hn (valid k (by simp)),
      ih (fun j hj => valid j (by simp [hj])), List.map_cons, List.sum_cons]
    congr 1
    ring

/-- Probability outside the uniform subspace for a mean-square unit vector. -/
@[expose] def accept (v : Space N) : ℝ :=
  1 - ((∑ p, v p) / Fintype.card (Equiv.Perm (Fin N))) ^ 2

theorem accept_wave {f : Fin N → ℝ} (hf : Good f) (g : Fin N) (x : ℝ) :
    accept (waveAt f g x) = sin x ^ 2 := by
  have hc : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) ≠ 0 := by positivity
  unfold accept
  simp only [waveAt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec, flat,
    mul_one, Finset.sum_add_distrib, ← Finset.mul_sum, sum_profile_eq_zero f g hf.1,
    mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hc]
  linarith [sin_sq_add_cos_sq x]

/-- Acceptance equals the squared sine of twice the sum of the scheduled half angles. -/
theorem accept_run_eq (ks : List ℕ) (hn : 1 < N) (valid : ∀ k ∈ ks, k < N) (g : Fin N) :
    accept (run ks g) = sin (2 * (ks.map (theta N)).sum) ^ 2 := by
  rw [run_eq ks hn valid, accept_wave (good_profile Nat.one_pos hn)]

/-- The amplitude convention gives unit mean square on every reachable plane. -/
theorem waveAt_mean_sq {f : Fin N → ℝ} (hf : Good f) (g : Fin N) (x : ℝ) :
    ∑ p, (waveAt f g x p) ^ 2 = (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
  have hs := sum_profile_eq_zero (fun i => f i ^ 2 - 1) g (by
    rw [Finset.sum_sub_distrib, hf.2]; simp)
  rw [Finset.sum_sub_distrib, sub_eq_zero, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hs
  simp only [waveAt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec, flat, mul_one,
    add_sq, mul_pow, Finset.sum_add_distrib, ← Finset.mul_sum, sum_profile_eq_zero f g hf.1, hs,
    mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linear_combination (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * sin_sq_add_cos_sq x

/-- The two public reflections with the phase query omitted. -/
@[expose] def idle (N k : ℕ) (v : Space N) : Space N :=
  if k = 0 then v else
    align (profile N k) (-(profile N 1)) (align (profile N 1) (profile N k) v)

/-- With the phase queries omitted, every valid schedule preserves the uniform initial state. -/
theorem foldl_idle_flat (ks : List ℕ) (hn : 1 < N) (valid : ∀ k ∈ ks, k < N) :
    ks.foldl (fun v k => idle N k v) (flat N) = flat N := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.foldl_cons]
    have fix : idle N k (flat N) = flat N := by
      by_cases he : k = 0
      · simp [idle, he]
      have hk := good_profile (Nat.pos_of_ne_zero he) (valid k (by simp))
      have hb := good_profile Nat.one_pos hn
      have neg : Good (-profile N 1) := by
        simp [Good, Finset.sum_neg_distrib, hb.1, hb.2]
      have e {f b : Fin N → ℝ} (a : Good f) (c : Good b) :
          align f b (flat N) = flat N := by
        simpa [waveAt] using align_waveAt a c (⟨0,by omega⟩ : Fin N) 0
      rw [idle, ite_eq_right he, e hb hk, e hk neg]
    rw [fix, ih (fun j hj => valid j (by simp [hj]))]

theorem reject_flat (N : ℕ) : accept (flat N) = 0 := by
  have h : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) ≠ 0 := by positivity
  simp [accept, flat, h]

end
end Quantum.ScheduleSearch
