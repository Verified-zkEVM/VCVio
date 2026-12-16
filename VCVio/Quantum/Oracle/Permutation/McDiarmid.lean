/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import VCVio.Quantum.Oracle.Permutation.McDiarmidHoeffding
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

/-!
# McDiarmid's inequality on a finite product, by boxes

Let `ι` be a finite index type and `α i` a finite, nonempty type for each `i : ι`. For
`F : (Π i, α i) → ℝ` with bounded differences (`F x` and `F y` differ by at most `c i` when `x`
and `y` agree off coordinate `i`), `Quantum.McDiarmid.mcdiarmid` bounds the fraction of `x` with
`F x` at least `ε` above the mean by `exp (-2 ε² / Σ (c i)²)`.

The proof follows `ε7.8` of Aria Naraghi's *Post-quantum soundness of leanVM*
(`https://github.com/aryaethn/leanvm-pq-soundness`, draft v0.10), by boxes instead of conditional
expectation.

* `box_exp_moment`: for a box `Fintype.piFinset C` (full range on `S : Finset ι`, a single point
  off it) and `M` with `Σ_{box} F = M * |box|`, `Σ_{box} exp (lam (F - M)) ≤ |box| exp (lam² (Σ_S
  c²) / 8)`. Proved by `Finset.induction_on S`: adding one coordinate `i` to `S` splits the box by
  its value `v` at `i` (`sum_box_eq_sum_update`), and the sub-box means `M_v` (one for each `v`)
  are themselves bounded-difference by `c i` (`reindex_update`, pairing the sub-boxes for `v` and
  `v'` by changing only coordinate `i`), so `McDiarmid.finite_hoeffding` bounds their contribution.
* `mcdiarmid`: the case `S = Finset.univ` of `box_exp_moment` gives the moment-generating function
  bound for the whole of `F`; Markov's inequality (Chernoff's method) at
  `lam = 4 ε / Σ (c i)²` finishes it.

## References

* C. McDiarmid, *On the method of bounded differences*, 1989.
-/

public section

namespace Quantum

namespace McDiarmid

variable {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type} [∀ i, Fintype (α i)]
  [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)] {F : (Π i, α i) → ℝ} {c : ι → ℝ}
  (hc : ∀ i (x y : Π i, α i), (∀ j, j ≠ i → x j = y j) → |F x - F y| ≤ c i)

/-! ## Splitting a box by one coordinate's value -/

omit [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)] in
/-- A box splits, by the value at one coordinate, into the boxes with that coordinate fixed. -/
theorem sum_box_eq_sum_update (C : Π i, Finset (α i)) (i : ι) (G : (Π i, α i) → ℝ) :
    ∑ y ∈ Fintype.piFinset C, G y =
      ∑ v ∈ C i, ∑ y ∈ Fintype.piFinset (Function.update C i {v}), G y := by
  classical
  have hzero : ∀ v ∈ (Finset.univ : Finset (α i)), v ∉ C i →
      (∑ y ∈ (Fintype.piFinset C).filter (fun y ↦ y i = v), G y) = 0 := by
    intro v _ hv
    have hempty : (Fintype.piFinset C).filter (fun y ↦ y i = v) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro y hy hcontra
      apply hv
      rw [← hcontra]
      exact Fintype.mem_piFinset.mp hy i
    rw [hempty, Finset.sum_empty]
  calc ∑ y ∈ Fintype.piFinset C, G y
      = ∑ v : α i, ∑ y ∈ (Fintype.piFinset C).filter (fun y ↦ y i = v), G y :=
        (Finset.sum_fiberwise (Fintype.piFinset C) (fun y ↦ y i) G).symm
    _ = ∑ v ∈ C i, ∑ y ∈ (Fintype.piFinset C).filter (fun y ↦ y i = v), G y :=
        (Finset.sum_subset (Finset.subset_univ (C i)) hzero).symm
    _ = ∑ v ∈ C i, ∑ y ∈ Fintype.piFinset (Function.update C i {v}), G y := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [Fintype.piFinset_update_eq_filter_piFinset_mem C i
          (Finset.singleton_subset_iff.mpr hv)]
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext y; simp

omit [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)] in
/-- Changing a box's fixed coordinate `i` from `v` to `v'` reindexes its sum, by pairing each
point with the point that agrees with it except at `i`. -/
theorem reindex_update (C : Π i, Finset (α i)) (i : ι) (v v' : α i) (G : (Π i, α i) → ℝ) :
    ∑ y ∈ Fintype.piFinset (Function.update C i {v}), G (Function.update y i v') =
      ∑ y' ∈ Fintype.piFinset (Function.update C i {v'}), G y' := by
  classical
  apply Finset.sum_nbij' (fun y ↦ Function.update y i v') (fun y' ↦ Function.update y' i v)
  · intro y hy
    rw [Fintype.mem_piFinset] at hy ⊢
    intro j
    by_cases hj : j = i
    · subst hj; simp
    · simp only [Function.update_of_ne hj]
      have := hy j
      rwa [Function.update_of_ne hj] at this
  · intro y hy
    rw [Fintype.mem_piFinset] at hy ⊢
    intro j
    by_cases hj : j = i
    · subst hj; simp
    · simp only [Function.update_of_ne hj]
      have := hy j
      rwa [Function.update_of_ne hj] at this
  · intro y hy
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Fintype.mem_piFinset] at hy
      have hv := hy j
      simp only [Function.update_self, Finset.mem_singleton] at hv
      simp [hv]
    · simp [Function.update_of_ne hj]
  · intro y' hy'
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Fintype.mem_piFinset] at hy'
      have hv := hy' j
      simp only [Function.update_self, Finset.mem_singleton] at hv
      simp [hv]
    · simp [Function.update_of_ne hj]
  · intro y _; rfl

/-! ## The moment bound, by boxes -/

include hc in
omit [∀ i, DecidableEq (α i)] in
/-- **The exponential moment of `F`, on a box.** Let `C` be a box, full range on `S` and a single
point off it, with `Σ F = M |box|`. Then `Σ exp (lam (F - M)) ≤ |box| exp (lam² (Σ_S c²) / 8)`. -/
theorem box_exp_moment (S : Finset ι) :
    ∀ (C : Π i, Finset (α i)), (∀ i ∈ S, C i = Finset.univ) → (∀ i ∉ S, (C i).card = 1) →
      ∀ (M : ℝ), (∑ y ∈ Fintype.piFinset C, F y = M * (Fintype.piFinset C).card) →
        ∀ lam : ℝ, ∑ y ∈ Fintype.piFinset C, Real.exp (lam * (F y - M)) ≤
          (Fintype.piFinset C).card * Real.exp (lam ^ 2 * (∑ i ∈ S, (c i) ^ 2) / 8) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro C _ hCS' M hM lam
    have hcard1 : (Fintype.piFinset C).card = 1 := by
      rw [Fintype.card_piFinset]
      exact Finset.prod_eq_one fun i _ ↦ hCS' i (by simp)
    obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp hcard1
    rw [hx0] at hM ⊢
    simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, mul_one,
      Finset.sum_empty, mul_zero, zero_div] at hM ⊢
    rw [hM, sub_self, mul_zero, Real.exp_zero]
    norm_num
  | insert i S' hiS' ih =>
    intro C hCS hCS' M hM lam
    have hCi : C i = Finset.univ := hCS i (Finset.mem_insert_self i S')
    have hCjNonempty : ∀ j, (C j).Nonempty := by
      intro j
      by_cases hj : j ∈ insert i S'
      · rw [hCS j hj]; exact Finset.univ_nonempty
      · exact Finset.card_pos.mp (by rw [hCS' j hj]; norm_num)
    set v0 : α i := Classical.arbitrary (α i) with hv0
    set numS' : ℕ := (Fintype.piFinset (Function.update C i {v0})).card with hnumS'def
    have hcardeq : ∀ v : α i, (Fintype.piFinset (Function.update C i {v})).card = numS' := by
      intro v
      rw [hnumS'def, Fintype.card_piFinset, Fintype.card_piFinset]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    have hcardCeq : (Fintype.piFinset C).card = Fintype.card (α i) * numS' := by
      rw [Fintype.card_piFinset, hnumS'def, Fintype.card_piFinset]
      have h1 : (C i).card = Fintype.card (α i) := by rw [hCi]; simp
      have h2 : ∏ x ∈ Finset.univ.erase i, (C x).card =
          ∏ x ∈ Finset.univ.erase i, (Function.update C i {v0} x).card :=
        Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have h3 : (Function.update C i {v0} i).card = 1 := by simp
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (C j).card) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ (Function.update C i {v0} j).card)
          (Finset.mem_univ i), h1, h2, h3, one_mul]
    have hnumS'pos : (0 : ℝ) < numS' := by
      have hne : (Fintype.piFinset (Function.update C i {v0})).Nonempty := by
        rw [Fintype.piFinset_nonempty]
        intro j
        by_cases hj : j = i
        · subst hj; simp
        · rw [Function.update_of_ne hj]; exact hCjNonempty j
      rw [hnumS'def]
      exact_mod_cast Finset.card_pos.mpr hne
    have hMv_exists : ∀ v : α i, ∃ Mv : ℝ,
        ∑ y ∈ Fintype.piFinset (Function.update C i {v}), F y = Mv * numS' :=
      fun v ↦ ⟨(∑ y ∈ Fintype.piFinset (Function.update C i {v}), F y) / numS',
        (div_mul_cancel₀ _ hnumS'pos.ne').symm⟩
    choose Mv hMv using hMv_exists
    have hCv_univ : ∀ v (j : ι), j ∈ S' → Function.update C i {v} j = Finset.univ := by
      intro v j hj
      have hji : j ≠ i := by rintro rfl; exact hiS' hj
      rw [Function.update_of_ne hji]
      exact hCS j (Finset.mem_insert_of_mem hj)
    have hCv_card1 : ∀ v (j : ι), j ∉ S' → (Function.update C i {v} j).card = 1 := by
      intro v j hj
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji]
        exact hCS' j (fun h ↦ (Finset.mem_insert.mp h).elim hji hj)
    have hstep : ∀ v : α i, ∑ y ∈ Fintype.piFinset (Function.update C i {v}),
        Real.exp (lam * (F y - Mv v)) ≤
          (numS' : ℝ) * Real.exp (lam ^ 2 * (∑ j ∈ S', (c j) ^ 2) / 8) := by
      intro v
      rw [← hcardeq v]
      refine ih (Function.update C i {v}) (hCv_univ v) (hCv_card1 v) (Mv v) ?_ lam
      rw [hcardeq v]
      exact hMv v
    have hMvsum : (numS' : ℝ) * ∑ v : α i, Mv v = M * (Fintype.piFinset C).card := by
      calc (numS' : ℝ) * ∑ v : α i, Mv v
          = ∑ v : α i, (numS' : ℝ) * Mv v := by rw [Finset.mul_sum]
        _ = ∑ v : α i, ∑ y ∈ Fintype.piFinset (Function.update C i {v}), F y := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [mul_comm, hMv v]
        _ = ∑ y ∈ Fintype.piFinset C, F y := by
            rw [sum_box_eq_sum_update C i F, hCi]
        _ = M * (Fintype.piFinset C).card := hM
    have hMvsum' : ∑ v : α i, Mv v = M * (Fintype.card (α i) : ℝ) := by
      have h1 : (numS' : ℝ) * ∑ v : α i, Mv v = (numS' : ℝ) * (M * (Fintype.card (α i) : ℝ)) := by
        rw [hMvsum, hcardCeq]; push_cast; ring
      exact mul_left_cancel₀ hnumS'pos.ne' h1
    have hMvmean : ∑ v : α i, (Mv v - M) = 0 := by
      rw [Finset.sum_sub_distrib, hMvsum', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    have hMv_diff : ∀ v w : α i, |Mv v - Mv w| ≤ c i := by
      intro v w
      have hre := reindex_update C i v w F
      have hdiffsum : (Mv v - Mv w) * numS' =
          ∑ y ∈ Fintype.piFinset (Function.update C i {v}), (F y - F (Function.update y i w)) :=
        by rw [Finset.sum_sub_distrib, hre, hMv v, hMv w]; ring
      have hbound : |∑ y ∈ Fintype.piFinset (Function.update C i {v}),
            (F y - F (Function.update y i w))| ≤ (numS' : ℝ) * c i := by
        calc |∑ y ∈ Fintype.piFinset (Function.update C i {v}),
              (F y - F (Function.update y i w))|
            ≤ ∑ y ∈ Fintype.piFinset (Function.update C i {v}),
                |F y - F (Function.update y i w)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _y ∈ Fintype.piFinset (Function.update C i {v}), c i :=
              Finset.sum_le_sum fun y _ ↦ hc i y (Function.update y i w)
                (fun j hj ↦ by simp [Function.update_of_ne hj])
          _ = (numS' : ℝ) * c i := by rw [Finset.sum_const, hcardeq v, nsmul_eq_mul]
      have habs : |(Mv v - Mv w) * numS'| ≤ (numS' : ℝ) * c i := hdiffsum ▸ hbound
      rw [abs_mul, abs_of_pos hnumS'pos, mul_comm] at habs
      exact le_of_mul_le_mul_left habs hnumS'pos
    have hhoeff := finite_hoeffding (β := α i) (fun v ↦ Mv v - M) (c i)
      (fun v w ↦ by simpa using hMv_diff v w) hMvmean lam
    calc ∑ y ∈ Fintype.piFinset C, Real.exp (lam * (F y - M))
        = ∑ v : α i, ∑ y ∈ Fintype.piFinset (Function.update C i {v}),
            Real.exp (lam * (F y - M)) := by
          rw [sum_box_eq_sum_update C i (fun y ↦ Real.exp (lam * (F y - M))), hCi]
      _ = ∑ v : α i, ∑ y ∈ Fintype.piFinset (Function.update C i {v}),
            Real.exp (lam * (Mv v - M)) * Real.exp (lam * (F y - Mv v)) := by
          refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Real.exp_add]; congr 1; ring
      _ = ∑ v : α i, Real.exp (lam * (Mv v - M)) * ∑ y ∈ Fintype.piFinset
            (Function.update C i {v}), Real.exp (lam * (F y - Mv v)) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.mul_sum]
      _ ≤ ∑ v : α i, Real.exp (lam * (Mv v - M)) *
            ((numS' : ℝ) * Real.exp (lam ^ 2 * (∑ j ∈ S', (c j) ^ 2) / 8)) :=
          Finset.sum_le_sum fun v _ ↦
            mul_le_mul_of_nonneg_left (hstep v) (Real.exp_pos _).le
      _ = (numS' : ℝ) * Real.exp (lam ^ 2 * (∑ j ∈ S', (c j) ^ 2) / 8) *
            ∑ v : α i, Real.exp (lam * (Mv v - M)) := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ (numS' : ℝ) * Real.exp (lam ^ 2 * (∑ j ∈ S', (c j) ^ 2) / 8) *
            ((Fintype.card (α i) : ℝ) * Real.exp (lam ^ 2 * (c i) ^ 2 / 8)) := by
          apply mul_le_mul_of_nonneg_left hhoeff
          positivity
      _ = (Fintype.piFinset C).card *
            Real.exp (lam ^ 2 * (∑ j ∈ insert i S', (c j) ^ 2) / 8) := by
          have hsum_insert : ∑ j ∈ insert i S', (c j) ^ 2 = (c i) ^ 2 + ∑ j ∈ S', (c j) ^ 2 :=
            Finset.sum_insert hiS'
          rw [hsum_insert, hcardCeq]
          have hexp_split : Real.exp (lam ^ 2 * ((c i) ^ 2 + ∑ j ∈ S', (c j) ^ 2) / 8) =
              Real.exp (lam ^ 2 * (c i) ^ 2 / 8) *
                Real.exp (lam ^ 2 * (∑ j ∈ S', (c j) ^ 2) / 8) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp_split]
          push_cast
          ring

/-! ## McDiarmid's inequality -/

include hc in
omit [∀ i, DecidableEq (α i)] in
/-- **McDiarmid's inequality**, by boxes. For `ε ≥ 0`, the fraction of `x` with `F x` at least
`ε` above the mean is at most `exp (-2 ε² / Σ (c i)²)`. Chernoff's method, at
`lam = 4 ε / Σ (c i)²`, applied to the moment bound `box_exp_moment S = Finset.univ`. -/
theorem mcdiarmid {ε : ℝ} (hε : 0 ≤ ε) :
    ((Finset.univ.filter fun x : Π i, α i ↦
        ε ≤ F x - (∑ y, F y) / (Fintype.card (Π i, α i) : ℝ)).card : ℝ) /
      (Fintype.card (Π i, α i) : ℝ) ≤ Real.exp (-2 * ε ^ 2 / ∑ i, (c i) ^ 2) := by
  classical
  set N : ℕ := Fintype.card (Π i, α i) with hN
  have hNpos : (0 : ℝ) < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set Mean : ℝ := (∑ y, F y) / N with hMean
  set C : ℝ := ∑ i, (c i) ^ 2 with hC
  have hCnn : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hM : ∑ y : Π i, α i, F y = Mean * N := by rw [hMean, div_mul_cancel₀ _ hNpos.ne']
  have hmoment : ∀ lam : ℝ, ∑ y : Π i, α i, Real.exp (lam * (F y - Mean)) ≤
      (N : ℝ) * Real.exp (lam ^ 2 * C / 8) := by
    intro lam
    have h := box_exp_moment hc Finset.univ (fun _ ↦ Finset.univ) (fun i _ ↦ rfl)
      (fun i hi ↦ absurd (Finset.mem_univ i) hi) Mean (by
        rw [Fintype.piFinset_univ, Finset.card_univ]; exact hM) lam
    rwa [Fintype.piFinset_univ, Finset.card_univ] at h
  have hmarkov : ∀ lam : ℝ, 0 ≤ lam →
      Real.exp (lam * ε) * ((Finset.univ.filter fun x : Π i, α i ↦ ε ≤ F x - Mean).card : ℝ) ≤
        (N : ℝ) * Real.exp (lam ^ 2 * C / 8) := by
    intro lam hlam
    calc Real.exp (lam * ε) *
          ((Finset.univ.filter fun x : Π i, α i ↦ ε ≤ F x - Mean).card : ℝ)
        = ∑ _x ∈ Finset.univ.filter fun x : Π i, α i ↦ ε ≤ F x - Mean, Real.exp (lam * ε) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ Finset.univ.filter fun x : Π i, α i ↦ ε ≤ F x - Mean,
            Real.exp (lam * (F x - Mean)) :=
          Finset.sum_le_sum fun x hx ↦ Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hx).2 hlam)
      _ ≤ ∑ x : Π i, α i, Real.exp (lam * (F x - Mean)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun x _ _ ↦ (Real.exp_pos _).le)
      _ ≤ (N : ℝ) * Real.exp (lam ^ 2 * C / 8) := hmoment lam
  have hchernoff : ∀ lam : ℝ, 0 ≤ lam →
      ((Finset.univ.filter fun x : Π i, α i ↦ ε ≤ F x - Mean).card : ℝ) ≤
        (N : ℝ) * Real.exp (lam ^ 2 * C / 8 - lam * ε) := by
    intro lam hlam
    have hdiv : ((Finset.univ.filter fun x : Π i, α i ↦ ε ≤ F x - Mean).card : ℝ) ≤
        (N : ℝ) * Real.exp (lam ^ 2 * C / 8) / Real.exp (lam * ε) := by
      rw [le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact hmarkov lam hlam
    have heq : (N : ℝ) * Real.exp (lam ^ 2 * C / 8) / Real.exp (lam * ε) =
        (N : ℝ) * Real.exp (lam ^ 2 * C / 8 - lam * ε) := by rw [Real.exp_sub]; ring
    rwa [heq] at hdiv
  set lam : ℝ := 4 * ε / C with hlamdef
  have hlamnn : 0 ≤ lam := by rw [hlamdef]; exact div_nonneg (by linarith) hCnn
  have hexpid : lam ^ 2 * C / 8 - lam * ε = -2 * ε ^ 2 / C := by
    rcases eq_or_lt_of_le hCnn with hC0 | hCpos
    · simp [hlamdef, ← hC0, div_zero]
    · rw [hlamdef]; field_simp; ring
  have hfin := hchernoff lam hlamnn
  rw [hexpid] at hfin
  rw [div_le_iff₀ hNpos, mul_comm]
  exact hfin

end McDiarmid

end Quantum
