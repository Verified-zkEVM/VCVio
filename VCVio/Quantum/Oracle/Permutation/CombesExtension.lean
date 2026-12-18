/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import VCVio.Quantum.Oracle.Permutation.McDiarmid

/-!
# Combes's extension of McDiarmid's inequality

Combes's Theorem 2.1 relaxes McDiarmid's inequality (`McDiarmid.lean`) to functions with a
Lipschitz bound only on a subset `Y` of a finite product `Π i, α i`, at the cost of the density
`p` of the complement of `Y`.

* `wdist`: the weighted Hamming distance `wdist c x y := Σ i, if x i = y i then 0 else c i`.
* `fbar`: the McShane–Whitney extension of `f` from `Y` to the whole product,
  `fbar f Y c x := min_{y ∈ Y} (f y + wdist c x y)`.
  * `fbar_eq_on_Y`: `fbar = f` on `Y`, when `f` is `c`-Lipschitz on `Y` in the weighted-Hamming
    metric.
  * `fbar_bdd_diff`: `fbar` itself has `c`-bounded differences everywhere (the McShane–Whitney
    extension lemma): changing one coordinate `i` of `x` moves `wdist c x ·` by at most `c i`,
    and `fbar` inherits this via the triangle inequality for `wdist`.
  * `fbar_avg_le`: the average of `fbar` over the whole product is at most the average of `f`
    over `Y` plus `p · Σ c`, `p` the density of the complement of `Y`.
* `combes` (**Combes's Theorem 2.1**, one function): with `p` the density of the complement of
  `Y`, `Pr_x[f x - avg_Y f ≥ ε] ≤ p + exp (-2 (max (ε - p Σ c, 0))² / Σ c²)`. Apply `mcdiarmid` to
  `fbar`, using `fbar_avg_le` to relate its mean to `avg_Y f`.
* `combes_union`: the same bound, uniformly over a finite family `f b`, each `c`-Lipschitz on the
  same `Y`, with the complement's density `p` counted once: `Pr_x[∃ b, f b x - avg_Y (f b) ≥ ε] ≤
  p + |B| exp (-2 (max (ε - p Σ c, 0))² / Σ c²)`.

## References

* R. Combes, *An extension of McDiarmid's inequality*, arXiv:1511.05240, Theorem 2.1.
-/

public section

namespace Quantum

namespace McDiarmid

variable {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type} [∀ i, Fintype (α i)]
  [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]

/-! ## The weighted Hamming distance -/

/-- The weighted Hamming distance: `wdist c x y = Σ_{i : x i ≠ y i} c i`. -/
@[expose]
noncomputable def wdist (c : ι → ℝ) (x y : Π i, α i) : ℝ :=
  ∑ i, if x i = y i then (0 : ℝ) else c i

omit [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] in
theorem wdist_self (c : ι → ℝ) (x : Π i, α i) : wdist c x x = 0 := by simp [wdist]

omit [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] in
theorem wdist_comm (c : ι → ℝ) (x y : Π i, α i) : wdist c x y = wdist c y x := by
  unfold wdist
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : x i = y i
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

omit [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] in
theorem wdist_le_single {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (i : ι) {x y : Π i, α i}
    (h : ∀ j, j ≠ i → x j = y j) : wdist c x y ≤ c i := by
  unfold wdist
  calc ∑ j, (if x j = y j then (0 : ℝ) else c j) ≤ ∑ j, (if j = i then c i else 0) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hj : j = i
        · subst hj
          simp only [if_true]
          split_ifs with hh
          · exact hc j
          · exact le_refl _
        · rw [h j hj, if_pos rfl, if_neg hj]
    _ = c i := by simp

omit [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] in
theorem wdist_le_sum {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (x y : Π i, α i) :
    wdist c x y ≤ ∑ i, c i := by
  unfold wdist
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with h
  · exact hc i
  · exact le_refl _

omit [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] in
theorem wdist_triangle {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (x y z : Π i, α i) :
    wdist c x z ≤ wdist c x y + wdist c y z := by
  unfold wdist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hxy : x i = y i <;> by_cases hyz : y i = z i <;> by_cases hxz : x i = z i <;>
    simp_all

/-! ## The McShane–Whitney extension -/

/-- The McShane–Whitney extension of `f` from `Y` to the whole product: `fbar x` is the minimum,
over `y ∈ Y`, of `f y` plus the weighted Hamming distance from `x` to `y`. -/
noncomputable def fbar (f : (Π i, α i) → ℝ) {Y : Finset (Π i, α i)} (hY : Y.Nonempty) (c : ι → ℝ)
    (x : Π i, α i) : ℝ :=
  Y.inf' hY (fun y ↦ f y + wdist c x y)

theorem fbar_le (f : (Π i, α i) → ℝ) {Y : Finset (Π i, α i)} (hY : Y.Nonempty) (c : ι → ℝ)
    (x : Π i, α i) {y : Π i, α i} (hy : y ∈ Y) : fbar f hY c x ≤ f y + wdist c x y :=
  Finset.inf'_le _ hy

theorem le_fbar (f : (Π i, α i) → ℝ) {Y : Finset (Π i, α i)} (hY : Y.Nonempty) (c : ι → ℝ)
    (x : Π i, α i) {a : ℝ} (h : ∀ y ∈ Y, a ≤ f y + wdist c x y) : a ≤ fbar f hY c x :=
  Finset.le_inf' hY (fun y ↦ f y + wdist c x y) h

/-- **`fbar` agrees with `f` on `Y`**, when `f` is `c`-Lipschitz on `Y` for the weighted Hamming
distance: `|f x - f y| ≤ wdist c x y` for `x, y ∈ Y`. -/
theorem fbar_eq_on_Y (f : (Π i, α i) → ℝ) {Y : Finset (Π i, α i)} (hY : Y.Nonempty) (c : ι → ℝ)
    (hLip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ wdist c x y) {x : Π i, α i} (hx : x ∈ Y) :
    fbar f hY c x = f x := by
  refine le_antisymm ?_ (le_fbar f hY c x fun y hy ↦ by
    have := hLip x hx y hy; rw [abs_le] at this; linarith [this.1])
  have := fbar_le f hY c x hx
  rwa [wdist_self, add_zero] at this

/-- **`fbar` itself has `c`-bounded differences everywhere** (the McShane–Whitney extension
lemma): no Lipschitz hypothesis on `f` off `Y` is needed, only the triangle inequality for
`wdist`. -/
theorem fbar_bdd_diff (f : (Π i, α i) → ℝ) {Y : Finset (Π i, α i)} (hY : Y.Nonempty) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (i : ι) {x x' : Π i, α i} (h : ∀ j, j ≠ i → x j = x' j) :
    |fbar f hY c x - fbar f hY c x'| ≤ c i := by
  have hxx' : wdist c x x' ≤ c i := wdist_le_single hc i h
  have hx'x : wdist c x' x ≤ c i := (wdist_comm c x' x) ▸ hxx'
  have h1 : fbar f hY c x ≤ fbar f hY c x' + c i := by
    obtain ⟨y0, hy0, hy0eq⟩ := Finset.exists_mem_eq_inf' hY (fun y ↦ f y + wdist c x' y)
    have hy0eq' : fbar f hY c x' = f y0 + wdist c x' y0 := hy0eq
    calc fbar f hY c x ≤ f y0 + wdist c x y0 := fbar_le f hY c x hy0
      _ ≤ f y0 + (wdist c x x' + wdist c x' y0) := by
          gcongr; exact wdist_triangle hc x x' y0
      _ = (f y0 + wdist c x' y0) + wdist c x x' := by ring
      _ = fbar f hY c x' + wdist c x x' := by rw [hy0eq']
      _ ≤ fbar f hY c x' + c i := by linarith
  have h2 : fbar f hY c x' ≤ fbar f hY c x + c i := by
    obtain ⟨y0, hy0, hy0eq⟩ := Finset.exists_mem_eq_inf' hY (fun y ↦ f y + wdist c x y)
    have hy0eq' : fbar f hY c x = f y0 + wdist c x y0 := hy0eq
    calc fbar f hY c x' ≤ f y0 + wdist c x' y0 := fbar_le f hY c x' hy0
      _ ≤ f y0 + (wdist c x' x + wdist c x y0) := by
          gcongr; exact wdist_triangle hc x' x y0
      _ = (f y0 + wdist c x y0) + wdist c x' x := by ring
      _ = fbar f hY c x + wdist c x' x := by rw [hy0eq']
      _ ≤ fbar f hY c x + c i := by linarith [hx'x]
  rw [abs_le]; constructor <;> linarith

/-- **The average of `fbar` is close to the average of `f` over `Y`.** With `p` the density of
the complement of `Y`, the average of `fbar` over the whole product is at most the average of
`f` over `Y` plus `p · Σ c`. -/
theorem fbar_avg_le (f : (Π i, α i) → ℝ) {Y : Finset (Π i, α i)} (hY : Y.Nonempty) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hLip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ wdist c x y) :
    (∑ x, fbar f hY c x) / (Fintype.card (Π i, α i) : ℝ) ≤
      (∑ y ∈ Y, f y) / (Y.card : ℝ) +
        (1 - (Y.card : ℝ) / (Fintype.card (Π i, α i) : ℝ)) * ∑ i, c i := by
  classical
  have hYcardpos : (0 : ℝ) < Y.card := by exact_mod_cast hY.card_pos
  have hNpos : (0 : ℝ) < (Fintype.card (Π i, α i) : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨ystar, hystar, hystar_min⟩ := Finset.exists_min_image Y f hY
  have hmin_le_avg : f ystar ≤ (∑ y ∈ Y, f y) / (Y.card : ℝ) := by
    rw [le_div_iff₀ hYcardpos]
    calc f ystar * (Y.card : ℝ) = ∑ _y ∈ Y, f ystar := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ Y, f y := Finset.sum_le_sum fun y hy ↦ hystar_min y hy
  have hpt : ∀ x, fbar f hY c x ≤ (∑ y ∈ Y, f y) / (Y.card : ℝ) + ∑ i, c i := fun x ↦ by
    calc fbar f hY c x ≤ f ystar + wdist c x ystar := fbar_le f hY c x hystar
      _ ≤ f ystar + ∑ i, c i := by linarith [wdist_le_sum hc x ystar]
      _ ≤ (∑ y ∈ Y, f y) / (Y.card : ℝ) + ∑ i, c i := by linarith [hmin_le_avg]
  have heqY : ∑ x ∈ Y, fbar f hY c x = ∑ y ∈ Y, f y :=
    Finset.sum_congr rfl fun x hx ↦ fbar_eq_on_Y f hY c hLip hx
  have hleYc : ∑ x ∈ Yᶜ, fbar f hY c x ≤
      (Yᶜ.card : ℝ) * ((∑ y ∈ Y, f y) / (Y.card : ℝ) + ∑ i, c i) := by
    calc ∑ x ∈ Yᶜ, fbar f hY c x ≤
          ∑ _x ∈ Yᶜ, ((∑ y ∈ Y, f y) / (Y.card : ℝ) + ∑ i, c i) :=
          Finset.sum_le_sum fun x _ ↦ hpt x
      _ = (Yᶜ.card : ℝ) * ((∑ y ∈ Y, f y) / (Y.card : ℝ) + ∑ i, c i) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hsplit : ∑ x, fbar f hY c x = ∑ x ∈ Y, fbar f hY c x + ∑ x ∈ Yᶜ, fbar f hY c x :=
    (Finset.sum_add_sum_compl Y (fbar f hY c)).symm
  have hYccard : (Yᶜ.card : ℝ) = (Fintype.card (Π i, α i) : ℝ) - (Y.card : ℝ) := by
    rw [Finset.card_compl]
    have hle : Y.card ≤ Fintype.card (Π i, α i) := Finset.card_le_univ Y
    push_cast [Nat.cast_sub hle]
    ring
  rw [div_le_iff₀ hNpos]
  calc ∑ x, fbar f hY c x = ∑ x ∈ Y, fbar f hY c x + ∑ x ∈ Yᶜ, fbar f hY c x := hsplit
    _ ≤ ∑ y ∈ Y, f y + (Yᶜ.card : ℝ) * ((∑ y ∈ Y, f y) / (Y.card : ℝ) + ∑ i, c i) := by
        rw [heqY]; linarith [hleYc]
    _ = ((∑ y ∈ Y, f y) / (Y.card : ℝ) +
          (1 - (Y.card : ℝ) / (Fintype.card (Π i, α i) : ℝ)) * ∑ i, c i) *
          (Fintype.card (Π i, α i) : ℝ) := by
        rw [hYccard]
        field_simp [hYcardpos.ne', hNpos.ne']
        ring

/-! ## Combes's Theorem 2.1 -/

/-- **Combes's Theorem 2.1, one function.** `f` is `c`-Lipschitz on `Y` only, for the weighted
Hamming distance (`hLip`; `c ≥ 0`, `hcnn`); `p` is the density of the complement of `Y`. For
`ε ≥ 0`, `Pr_x[f x - avg_Y f ≥ ε] ≤ p + exp (-2 (max (ε - p Σ c, 0))² / Σ c²)`. -/
theorem combes {F : (Π i, α i) → ℝ} {c : ι → ℝ} (hcnn : ∀ i, 0 ≤ c i)
    {Y : Finset (Π i, α i)} (hY : Y.Nonempty)
    (hLip : ∀ x ∈ Y, ∀ y ∈ Y, |F x - F y| ≤ wdist (fun i ↦ c i) x y) {ε : ℝ} (hε : 0 ≤ ε) :
    ((Finset.univ.filter fun x : Π i, α i ↦
        ε ≤ F x - (∑ y ∈ Y, F y) / (Y.card : ℝ)).card : ℝ) /
      (Fintype.card (Π i, α i) : ℝ) ≤
      (1 - (Y.card : ℝ) / (Fintype.card (Π i, α i) : ℝ)) +
        Real.exp (-2 * (max (ε - (1 - (Y.card : ℝ) / (Fintype.card (Π i, α i) : ℝ)) *
          ∑ i, c i) 0) ^ 2 / ∑ i, (c i) ^ 2) := by
  classical
  set p : ℝ := 1 - (Y.card : ℝ) / (Fintype.card (Π i, α i) : ℝ) with hpdef
  set avgY : ℝ := (∑ y ∈ Y, F y) / (Y.card : ℝ) with havgY
  have hNpos : (0 : ℝ) < (Fintype.card (Π i, α i) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hpnn : 0 ≤ p := by
    rw [hpdef, sub_nonneg, div_le_one hNpos]
    exact_mod_cast Finset.card_le_univ Y
  -- the complement's contribution
  have hYc_card : ((Yᶜ : Finset (Π i, α i)).card : ℝ) / (Fintype.card (Π i, α i) : ℝ) = p := by
    rw [Finset.card_compl, hpdef]
    have hle : Y.card ≤ Fintype.card (Π i, α i) := Finset.card_le_univ Y
    rw [Nat.cast_sub hle]
    field_simp
  have hsplit : (Finset.univ.filter fun x : Π i, α i ↦ ε ≤ F x - avgY) ⊆
      Yᶜ ∪ (Y.filter fun x ↦ ε ≤ F x - avgY) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hxY : x ∈ Y
    · exact Or.inr ⟨hxY, (Finset.mem_filter.mp hx).2⟩
    · exact Or.inl hxY
  have hcardsplit : ((Finset.univ.filter fun x : Π i, α i ↦ ε ≤ F x - avgY).card : ℝ) ≤
      (Yᶜ.card : ℝ) + ((Y.filter fun x ↦ ε ≤ F x - avgY).card : ℝ) := by
    have hle1 := Finset.card_le_card hsplit
    have hun := Finset.card_union_le (Yᶜ : Finset (Π i, α i))
      (Y.filter fun x ↦ ε ≤ F x - avgY)
    calc ((Finset.univ.filter fun x : Π i, α i ↦ ε ≤ F x - avgY).card : ℝ) ≤
          ((Yᶜ ∪ (Y.filter fun x ↦ ε ≤ F x - avgY)).card : ℝ) := by exact_mod_cast hle1
      _ ≤ (Yᶜ.card : ℝ) + ((Y.filter fun x ↦ ε ≤ F x - avgY).card : ℝ) := by exact_mod_cast hun
  -- the Y-part, via fbar and mcdiarmid
  set g : (Π i, α i) → ℝ := fbar F hY c with hgdef
  have hgbdd : ∀ i (x y : Π i, α i), (∀ j, j ≠ i → x j = y j) → |g x - g y| ≤ c i :=
    fun i x y h ↦ fbar_bdd_diff F hY c hcnn i h
  have hgavg : (∑ x, g x) / (Fintype.card (Π i, α i) : ℝ) ≤ avgY + p * ∑ i, c i :=
    fbar_avg_le F hY c hcnn hLip
  have hYsub : (Y.filter fun x ↦ ε ≤ F x - avgY) =
      (Y.filter fun x ↦ ε ≤ g x - avgY) := by
    refine Finset.filter_congr fun x hx ↦ ?_
    have heq : g x = F x := by rw [hgdef]; exact fbar_eq_on_Y F hY c hLip hx
    rw [heq]
  rcases le_total (ε - p * ∑ i, c i) 0 with hcase | hcase
  · -- `ε ≤ p Σ c`: the bound is trivial, since the left side is at most `1`.
    have hmax0 : max (ε - p * ∑ i, c i) 0 = 0 := max_eq_right hcase
    rw [hmax0]
    have h1 : ((Finset.univ.filter fun x : Π i, α i ↦ ε ≤ F x - avgY).card : ℝ) ≤
        (Fintype.card (Π i, α i) : ℝ) := by exact_mod_cast Finset.card_le_univ _
    rw [div_le_iff₀ hNpos]
    have hexp0 : Real.exp (-2 * (0:ℝ) ^ 2 / ∑ i, (c i) ^ 2) = 1 := by simp
    nlinarith [h1, hpnn, hNpos, hexp0]
  · -- `ε > p Σ c`: `mcdiarmid` applied to `fbar F`, at the exact threshold `ε - p Σ c`.
    have hmax : max (ε - p * ∑ i, c i) 0 = ε - p * ∑ i, c i := max_eq_left hcase
    rw [hmax]
    have hε'nn : 0 ≤ ε - p * ∑ i, c i := hcase
    have hmcd := McDiarmid.mcdiarmid hgbdd hε'nn
    have hkey : (Y.filter fun x ↦ ε ≤ g x - avgY) ⊆
        Finset.univ.filter fun x ↦ ε - p * ∑ i, c i ≤
          g x - (∑ x, g x) / (Fintype.card (Π i, α i) : ℝ) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hxmem := (Finset.mem_filter.mp hx).2
      linarith [hgavg]
    have hcardY : ((Y.filter fun x ↦ ε ≤ F x - avgY).card : ℝ) ≤
        (Fintype.card (Π i, α i) : ℝ) *
          Real.exp (-2 * (ε - p * ∑ i, c i) ^ 2 / ∑ i, (c i) ^ 2) := by
      have h1 : (Y.filter fun x ↦ ε ≤ F x - avgY).card ≤
          (Finset.univ.filter fun x : Π i, α i ↦ ε - p * ∑ i, c i ≤
            g x - (∑ x, g x) / (Fintype.card (Π i, α i) : ℝ)).card := by
        rw [hYsub]; exact Finset.card_le_card hkey
      have h2 := hmcd
      rw [div_le_iff₀ hNpos] at h2
      calc ((Y.filter fun x ↦ ε ≤ F x - avgY).card : ℝ) ≤
            ((Finset.univ.filter fun x : Π i, α i ↦ ε - p * ∑ i, c i ≤
              g x - (∑ x, g x) / (Fintype.card (Π i, α i) : ℝ)).card : ℝ) := by
            exact_mod_cast h1
        _ ≤ Real.exp (-2 * (ε - p * ∑ i, c i) ^ 2 / ∑ i, (c i) ^ 2) *
              (Fintype.card (Π i, α i) : ℝ) := h2
        _ = (Fintype.card (Π i, α i) : ℝ) *
              Real.exp (-2 * (ε - p * ∑ i, c i) ^ 2 / ∑ i, (c i) ^ 2) := by ring
    rw [div_le_iff₀ hNpos]
    calc ((Finset.univ.filter fun x : Π i, α i ↦ ε ≤ F x - avgY).card : ℝ)
        ≤ (Yᶜ.card : ℝ) + ((Y.filter fun x ↦ ε ≤ F x - avgY).card : ℝ) := hcardsplit
      _ ≤ (Yᶜ.card : ℝ) + (Fintype.card (Π i, α i) : ℝ) *
            Real.exp (-2 * (ε - p * ∑ i, c i) ^ 2 / ∑ i, (c i) ^ 2) := by linarith [hcardY]
      _ = (p + Real.exp (-2 * (ε - p * ∑ i, c i) ^ 2 / ∑ i, (c i) ^ 2)) *
            (Fintype.card (Π i, α i) : ℝ) := by
          rw [← hYc_card]; field_simp

/-- **Combes's Theorem 2.1, union form.** A finite family `F b`, each `c`-Lipschitz on the same
`Y` only (`c ≥ 0`, `hcnn`); the density `p` of the complement of `Y` is counted once, not once
per `b`: `Pr_x[∃ b, F b x - avg_Y (F b) ≥ ε] ≤ p + |B| exp (-2 (max (ε - p Σ c, 0))² / Σ c²)`. -/
theorem combes_union {B : Type} [Fintype B] [Nonempty B] {F : B → (Π i, α i) → ℝ} {c : ι → ℝ}
    (hcnn : ∀ i, 0 ≤ c i)
    {Y : Finset (Π i, α i)} (hY : Y.Nonempty)
    (hLip : ∀ b, ∀ x ∈ Y, ∀ y ∈ Y, |F b x - F b y| ≤ wdist (fun i ↦ c i) x y) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ((Finset.univ.filter fun x : Π i, α i ↦
        ∃ b, ε ≤ F b x - (∑ y ∈ Y, F b y) / (Y.card : ℝ)).card : ℝ) /
      (Fintype.card (Π i, α i) : ℝ) ≤
      (1 - (Y.card : ℝ) / (Fintype.card (Π i, α i) : ℝ)) +
        (Fintype.card B : ℝ) * Real.exp (-2 * (max (ε -
          (1 - (Y.card : ℝ) / (Fintype.card (Π i, α i) : ℝ)) * ∑ i, c i) 0) ^ 2 /
            ∑ i, (c i) ^ 2) := by
  classical
  set p : ℝ := 1 - (Y.card : ℝ) / (Fintype.card (Π i, α i) : ℝ) with hpdef
  have hNpos : (0 : ℝ) < (Fintype.card (Π i, α i) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hpnn : 0 ≤ p := by
    rw [hpdef, sub_nonneg, div_le_one hNpos]
    exact_mod_cast Finset.card_le_univ Y
  have hYc_card : ((Yᶜ : Finset (Π i, α i)).card : ℝ) / (Fintype.card (Π i, α i) : ℝ) = p := by
    rw [Finset.card_compl, hpdef]
    have hle : Y.card ≤ Fintype.card (Π i, α i) := Finset.card_le_univ Y
    rw [Nat.cast_sub hle]
    field_simp
  -- the `b`-th function's average and extension
  set avgY : B → ℝ := fun b ↦ (∑ y ∈ Y, F b y) / (Y.card : ℝ) with havgY
  set g : B → (Π i, α i) → ℝ := fun b ↦ fbar (F b) hY c with hgdef
  have hgbdd : ∀ b i (x y : Π i, α i), (∀ j, j ≠ i → x j = y j) → |g b x - g b y| ≤ c i :=
    fun b i x y h ↦ fbar_bdd_diff (F b) hY c hcnn i h
  have hgavg : ∀ b, (∑ x, g b x) / (Fintype.card (Π i, α i) : ℝ) ≤
      avgY b + p * ∑ i, c i := fun b ↦ fbar_avg_le (F b) hY c hcnn (hLip b)
  have hYsub : ∀ b, (Y.filter fun x ↦ ε ≤ F b x - avgY b) =
      (Y.filter fun x ↦ ε ≤ g b x - avgY b) := fun b ↦ by
    refine Finset.filter_congr fun x hx ↦ ?_
    have heq : g b x = F b x := by rw [hgdef]; exact fbar_eq_on_Y (F b) hY c (hLip b) hx
    rw [heq]
  -- the union over `b` splits the whole event
  have hEunion : (Finset.univ.filter fun x : Π i, α i ↦ ∃ b, ε ≤ F b x - avgY b) ⊆
      Yᶜ ∪ Finset.univ.biUnion (fun b ↦ Y.filter fun x ↦ ε ≤ F b x - avgY b) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hxY : x ∈ Y
    · obtain ⟨b, hb⟩ := hx
      exact Or.inr ⟨b, hxY, hb⟩
    · exact Or.inl hxY
  have hcardsplit : ((Finset.univ.filter fun x : Π i, α i ↦
      ∃ b, ε ≤ F b x - avgY b).card : ℝ) ≤
      (Yᶜ.card : ℝ) + ∑ b : B, ((Y.filter fun x ↦ ε ≤ F b x - avgY b).card : ℝ) := by
    have hle1 := Finset.card_le_card hEunion
    have hun := Finset.card_union_le (Yᶜ : Finset (Π i, α i))
      (Finset.univ.biUnion (fun b ↦ Y.filter fun x ↦ ε ≤ F b x - avgY b))
    have hbUnion := Finset.card_biUnion_le (s := (Finset.univ : Finset B))
      (t := fun b ↦ Y.filter fun x ↦ ε ≤ F b x - avgY b)
    calc ((Finset.univ.filter fun x : Π i, α i ↦ ∃ b, ε ≤ F b x - avgY b).card : ℝ) ≤
          ((Yᶜ ∪ Finset.univ.biUnion
            (fun b ↦ Y.filter fun x ↦ ε ≤ F b x - avgY b)).card : ℝ) := by exact_mod_cast hle1
      _ ≤ (Yᶜ.card : ℝ) + ((Finset.univ.biUnion
            (fun b ↦ Y.filter fun x ↦ ε ≤ F b x - avgY b)).card : ℝ) := by exact_mod_cast hun
      _ ≤ (Yᶜ.card : ℝ) + ∑ b : B, ((Y.filter fun x ↦ ε ≤ F b x - avgY b).card : ℝ) := by
          have : ((Finset.univ.biUnion
              (fun b ↦ Y.filter fun x ↦ ε ≤ F b x - avgY b)).card : ℝ) ≤
              (∑ b : B, (Y.filter fun x ↦ ε ≤ F b x - avgY b).card : ℕ) := by exact_mod_cast hbUnion
          push_cast at this
          linarith
  rcases le_total (ε - p * ∑ i, c i) 0 with hcase | hcase
  · -- `ε ≤ p Σ c`: trivial, since the left side is at most `1`.
    have hmax0 : max (ε - p * ∑ i, c i) 0 = 0 := max_eq_right hcase
    rw [hmax0]
    have h1 : ((Finset.univ.filter fun x : Π i, α i ↦
        ∃ b, ε ≤ F b x - avgY b).card : ℝ) ≤ (Fintype.card (Π i, α i) : ℝ) := by
      exact_mod_cast Finset.card_le_univ _
    rw [div_le_iff₀ hNpos]
    have hexp0 : Real.exp (-2 * (0 : ℝ) ^ 2 / ∑ i, (c i) ^ 2) = 1 := by simp
    have hB1 : (1 : ℕ) ≤ Fintype.card B := Fintype.card_pos
    have hB1' : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast hB1
    nlinarith [h1, hpnn, hNpos, hexp0, mul_le_mul_of_nonneg_right hB1' hNpos.le]
  · -- `ε > p Σ c`: `mcdiarmid` applied to each `fbar (F b)`.
    have hmax : max (ε - p * ∑ i, c i) 0 = ε - p * ∑ i, c i := max_eq_left hcase
    rw [hmax]
    have hε'nn : 0 ≤ ε - p * ∑ i, c i := hcase
    have hcardYb : ∀ b, ((Y.filter fun x ↦ ε ≤ F b x - avgY b).card : ℝ) ≤
        (Fintype.card (Π i, α i) : ℝ) *
          Real.exp (-2 * (ε - p * ∑ i, c i) ^ 2 / ∑ i, (c i) ^ 2) := by
      intro b
      have hmcd := McDiarmid.mcdiarmid (hgbdd b) hε'nn
      have hkey : (Y.filter fun x ↦ ε ≤ g b x - avgY b) ⊆
          Finset.univ.filter fun x ↦ ε - p * ∑ i, c i ≤
            g b x - (∑ x, g b x) / (Fintype.card (Π i, α i) : ℝ) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hxmem := (Finset.mem_filter.mp hx).2
        linarith [hgavg b]
      have h1 : (Y.filter fun x ↦ ε ≤ F b x - avgY b).card ≤
          (Finset.univ.filter fun x : Π i, α i ↦ ε - p * ∑ i, c i ≤
            g b x - (∑ x, g b x) / (Fintype.card (Π i, α i) : ℝ)).card := by
        rw [hYsub b]; exact Finset.card_le_card hkey
      have h2 := hmcd
      rw [div_le_iff₀ hNpos] at h2
      calc ((Y.filter fun x ↦ ε ≤ F b x - avgY b).card : ℝ) ≤
            ((Finset.univ.filter fun x : Π i, α i ↦ ε - p * ∑ i, c i ≤
              g b x - (∑ x, g b x) / (Fintype.card (Π i, α i) : ℝ)).card : ℝ) := by
            exact_mod_cast h1
        _ ≤ Real.exp (-2 * (ε - p * ∑ i, c i) ^ 2 / ∑ i, (c i) ^ 2) *
              (Fintype.card (Π i, α i) : ℝ) := h2
        _ = (Fintype.card (Π i, α i) : ℝ) *
              Real.exp (-2 * (ε - p * ∑ i, c i) ^ 2 / ∑ i, (c i) ^ 2) := by ring
    rw [div_le_iff₀ hNpos]
    calc ((Finset.univ.filter fun x : Π i, α i ↦ ∃ b, ε ≤ F b x - avgY b).card : ℝ)
        ≤ (Yᶜ.card : ℝ) + ∑ b : B, ((Y.filter fun x ↦ ε ≤ F b x - avgY b).card : ℝ) :=
          hcardsplit
      _ ≤ (Yᶜ.card : ℝ) + ∑ _b : B, (Fintype.card (Π i, α i) : ℝ) *
            Real.exp (-2 * (ε - p * ∑ i, c i) ^ 2 / ∑ i, (c i) ^ 2) := by
          gcongr with b
          exact hcardYb b
      _ = (Yᶜ.card : ℝ) + (Fintype.card B : ℝ) * ((Fintype.card (Π i, α i) : ℝ) *
            Real.exp (-2 * (ε - p * ∑ i, c i) ^ 2 / ∑ i, (c i) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ = (p + (Fintype.card B : ℝ) *
            Real.exp (-2 * (ε - p * ∑ i, c i) ^ 2 / ∑ i, (c i) ^ 2)) *
            (Fintype.card (Π i, α i) : ℝ) := by
          rw [← hYc_card]; field_simp

/-- **`combes_union`, indexed by a `Finset` of a plain type instead of a `Fintype` subtype.**
Lets a caller's family be given as `F : κ → (Π i, α i) → ℝ` together with a `Finset κ`, rather
than as a dependent family `F : B → ...` over a `Fintype`/`Nonempty` type `B`; this keeps a
complicated `F` (such as one built from a `Finset.filter` and `Fin.cons`) from ever meeting the
`↥B` subtype coercion inside `combes_union`'s own elaboration, which is what made that
application time out at the call site this lemma was extracted for (see
`lemmaC_concentration`). Proved by instantiating `combes_union` at the subtype `↥B` and
`F' := fun b : ↥B ↦ F b.1`, then translating `Fintype.card ↥B = B.card` (`Fintype.card_coe`) and
`∃ b : ↥B, P b.1 ↔ ∃ b ∈ B, P b` (`Subtype.exists`). -/
theorem combes_union_fun {κ : Type} (B : Finset κ) (hB : B.Nonempty) {c : ι → ℝ}
    (hcnn : ∀ i, 0 ≤ c i) {Y : Finset (Π i, α i)} (hY : Y.Nonempty) (F : κ → (Π i, α i) → ℝ)
    (hLip : ∀ b ∈ B, ∀ x ∈ Y, ∀ y ∈ Y, |F b x - F b y| ≤ wdist (fun i ↦ c i) x y) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ((Finset.univ.filter fun x : Π i, α i ↦
        ∃ b ∈ B, ε ≤ F b x - (∑ y ∈ Y, F b y) / (Y.card : ℝ)).card : ℝ) /
      (Fintype.card (Π i, α i) : ℝ) ≤
      (1 - (Y.card : ℝ) / (Fintype.card (Π i, α i) : ℝ)) +
        (B.card : ℝ) * Real.exp (-2 * (max (ε -
          (1 - (Y.card : ℝ) / (Fintype.card (Π i, α i) : ℝ)) * ∑ i, c i) 0) ^ 2 /
            ∑ i, (c i) ^ 2) := by
  classical
  have : Nonempty (↥B) := hB.to_subtype
  have key := combes_union (B := (↥B : Type _)) (F := fun b : ↥B ↦ F b.1) hcnn hY
    (fun b x hx y hy ↦ hLip b.1 b.2 x hx y hy) hε
  rw [Fintype.card_coe] at key
  have hset : (Finset.univ.filter fun x : Π i, α i ↦
      ∃ b : ↥B, ε ≤ F b.1 x - (∑ y ∈ Y, F b.1 y) / (Y.card : ℝ)) =
      Finset.univ.filter fun x : Π i, α i ↦
        ∃ b ∈ B, ε ≤ F b x - (∑ y ∈ Y, F b y) / (Y.card : ℝ) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists, exists_prop]
  rwa [hset] at key

end McDiarmid

end Quantum
