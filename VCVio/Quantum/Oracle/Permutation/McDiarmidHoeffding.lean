/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Hoeffding's lemma on a finite type, by elementary calculus

For a finite, nonempty `β` and `g : β → ℝ` with pairwise differences bounded by `c` and mean zero,
`Quantum.McDiarmid.finite_hoeffding` bounds `Σ exp (lam * g x)` by `|β| exp (lam² c² / 8)`
(Hoeffding's lemma, the single-coordinate step of McDiarmid's inequality, `McDiarmid.lean`).

The proof has two layers.

* **The two-point bound** (`exp_le_secant`): for `t ∈ [a, b]`, convexity of `exp` gives
  `exp (lam t) ≤ ((b-t)/(b-a)) exp (lam a) + ((t-a)/(b-a)) exp (lam b)`.
* **The core real-analysis fact** (`phi_le`, via `deriv2_bound_le`): for `p ∈ [0, 1]` and `h : ℝ`,
  `log ((1-p) + p eʰ) - ph ≤ h²/8`. Writing the sum of the two-point bound over `g` as
  `exp (lam a) ((1-p) + p eʰ)` with `p = -a/(b-a)` and `h = lam (b-a)` (using the mean-zero
  hypothesis to cancel the linear terms) reduces `finite_hoeffding` to this.
  `deriv2_bound_le` is a generic lemma: a function with `f 0 = 0`, `f' 0 = 0` and `f'' ≤ M`
  everywhere satisfies `f h ≤ M h²/2`. Its derivative `f' - M • id` is then globally antitone
  (`antitone_of_hasDerivAt_nonpos`), which places `f'` on the right side of the line `M • id` on
  each side of `0`; a second, local, monotonicity argument on each side
  (`antitoneOn_of_hasDerivWithinAt_nonpos`, `monotoneOn_of_hasDerivWithinAt_nonneg`) then bounds
  `f - (M/2) • id²` itself.

## References

* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, 1963.
-/

public section

namespace Quantum

namespace McDiarmid

/-! ## A function with bounded second derivative -/

/-- If `f 0 = 0`, `f' 0 = 0`, and `f''` is bounded above by `M` everywhere, then
`f h ≤ M h² / 2` for every `h`. -/
theorem deriv2_bound_le {f f' f'' : ℝ → ℝ} (hf' : ∀ x, HasDerivAt f (f' x) x)
    (hf'' : ∀ x, HasDerivAt f' (f'' x) x) (hf0 : f 0 = 0) (hf'0 : f' 0 = 0) {M : ℝ}
    (hM : ∀ x, f'' x ≤ M) (h : ℝ) : f h ≤ M * h ^ 2 / 2 := by
  set k : ℝ → ℝ := fun x ↦ f x - M * x ^ 2 / 2 with hk
  set k' : ℝ → ℝ := fun x ↦ f' x - M * x with hk'
  have hkd : ∀ x, HasDerivAt k (k' x) x := by
    intro x
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow (𝕜 := ℝ) 2 x
    have h1 : HasDerivAt (fun x : ℝ ↦ M * x ^ 2 / 2) (M * x) x := by
      have h3 := (h2.const_mul M).div_const 2
      convert h3 using 1; ring
    simpa [hk, hk'] using (hf' x).fun_sub h1
  have hk'd : ∀ x, HasDerivAt k' (f'' x - M) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ ↦ M * x) M x := by simpa using (hasDerivAt_id x).const_mul M
    simpa [hk'] using (hf'' x).fun_sub h1
  have hdiffk : Differentiable ℝ k := fun x ↦ (hkd x).differentiableAt
  have hcont : Continuous k := hdiffk.continuous
  have hk'0 : k' 0 = 0 := by simp [hk', hf'0]
  have hk0 : k 0 = 0 := by simp [hk, hf0]
  have hk'anti : Antitone k' :=
    antitone_of_hasDerivAt_nonpos hk'd (fun x ↦ show f'' x - M ≤ 0 by linarith [hM x])
  rcases le_total 0 h with hh | hh
  · have hle0 : ∀ x ∈ Set.Ici (0 : ℝ), k' x ≤ 0 := fun x hx ↦ by
      have h0x : (0 : ℝ) ≤ x := Set.mem_Ici.mp hx
      have hres := hk'anti h0x
      rwa [hk'0] at hres
    have hantik : AntitoneOn k (Set.Ici 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont.continuousOn
        (fun x _ ↦ (hkd x).hasDerivWithinAt) (fun x hx ↦ hle0 x (interior_subset hx))
    have hmem0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
    have hmem : h ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr hh
    have hfin := hantik hmem0 hmem hh
    rw [hk0] at hfin
    simpa [hk] using hfin
  · have hge0 : ∀ x ∈ Set.Iic (0 : ℝ), 0 ≤ k' x := fun x hx ↦ by
      have hx0 : x ≤ (0 : ℝ) := Set.mem_Iic.mp hx
      have hres := hk'anti hx0
      rwa [hk'0] at hres
    have hmonok : MonotoneOn k (Set.Iic 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0) hcont.continuousOn
        (fun x _ ↦ (hkd x).hasDerivWithinAt) (fun x hx ↦ hge0 x (interior_subset hx))
    have hmem0 : (0 : ℝ) ∈ Set.Iic (0 : ℝ) := Set.mem_Iic.mpr le_rfl
    have hmem : h ∈ Set.Iic (0 : ℝ) := Set.mem_Iic.mpr hh
    have hfin := hmonok hmem hmem0 hh
    rw [hk0] at hfin
    simpa [hk] using hfin

/-! ## The two-point convexity bound -/

/-- For `t ∈ [a, b]` (`a < b`) and any `lam`, `exp (lam t)` is below the secant line of
`exp (lam ·)` through `a` and `b`: `exp` is convex. -/
theorem exp_le_secant {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b) (lam : ℝ) :
    Real.exp (lam * t) ≤ ((b - t) / (b - a)) * Real.exp (lam * a) +
      ((t - a) / (b - a)) * Real.exp (lam * b) := by
  have hba : (0 : ℝ) < b - a := by linarith
  set p : ℝ := (b - t) / (b - a) with hp
  set q : ℝ := (t - a) / (b - a) with hq
  have hp0 : 0 ≤ p := div_nonneg (by linarith [ht.2]) hba.le
  have hq0 : 0 ≤ q := div_nonneg (by linarith [ht.1]) hba.le
  have hpq : p + q = 1 := by rw [hp, hq]; field_simp; ring
  have he : p * (lam * a) + q * (lam * b) = lam * t := by rw [hp, hq]; field_simp; ring
  have hconv := convexOn_exp.2 (Set.mem_univ (lam * a)) (Set.mem_univ (lam * b)) hp0 hq0 hpq
  simp only [smul_eq_mul] at hconv
  rwa [he] at hconv

/-! ## The core inequality -/

/-- `phi p h := log ((1-p) + p eʰ) - ph`. -/
noncomputable def phi (p h : ℝ) : ℝ := Real.log (1 - p + p * Real.exp h) - p * h

theorem phi_pos_arg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : ℝ) : 0 < 1 - p + p * Real.exp h := by
  rcases eq_or_lt_of_le hp0 with hp | hp
  · simp [← hp]
  · have : 0 < p * Real.exp h := mul_pos hp (Real.exp_pos h)
    linarith

theorem phi_zero (p : ℝ) : phi p 0 = 0 := by simp [phi]

theorem hasDerivAt_phi {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : ℝ) :
    HasDerivAt (phi p) (p * Real.exp h / (1 - p + p * Real.exp h) - p) h := by
  have hpos := phi_pos_arg hp0 hp1 h
  have h1 : HasDerivAt (fun h ↦ (1 : ℝ) - p + p * Real.exp h) (p * Real.exp h) h := by
    have h2 := (Real.hasDerivAt_exp h).const_mul p
    simpa using (hasDerivAt_const h ((1 : ℝ) - p)).fun_add h2
  have h2 : HasDerivAt (fun h ↦ Real.log (1 - p + p * Real.exp h))
      (p * Real.exp h / (1 - p + p * Real.exp h)) h := h1.log hpos.ne'
  change HasDerivAt (fun h ↦ Real.log (1 - p + p * Real.exp h) - p * h)
    (p * Real.exp h / (1 - p + p * Real.exp h) - p) h
  simpa using h2.fun_sub ((hasDerivAt_id h).const_mul p)

theorem hasDerivAt_phi' {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : ℝ) :
    HasDerivAt (fun h ↦ p * Real.exp h / (1 - p + p * Real.exp h) - p)
      ((1 - p) * (p * Real.exp h) / (1 - p + p * Real.exp h) ^ 2) h := by
  have hpos := phi_pos_arg hp0 hp1 h
  have hnum : HasDerivAt (fun h ↦ p * Real.exp h) (p * Real.exp h) h := by
    simpa using (Real.hasDerivAt_exp h).const_mul p
  have hden : HasDerivAt (fun h ↦ (1 : ℝ) - p + p * Real.exp h) (p * Real.exp h) h := by
    have h2 := (Real.hasDerivAt_exp h).const_mul p
    simpa using (hasDerivAt_const h ((1 : ℝ) - p)).fun_add h2
  have hquot := hnum.fun_div hden hpos.ne'
  have heq : (p * Real.exp h * (1 - p + p * Real.exp h) - p * Real.exp h *
      (p * Real.exp h)) / (1 - p + p * Real.exp h) ^ 2 =
      (1 - p) * (p * Real.exp h) / (1 - p + p * Real.exp h) ^ 2 := by field_simp; ring
  rw [heq] at hquot
  simpa using hquot.fun_sub (hasDerivAt_const h p)

/-- The core real-analysis fact behind Hoeffding's lemma: for `p ∈ [0, 1]`,
`phi p h = log ((1-p) + p eʰ) - ph ≤ h²/8`. -/
theorem phi_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : ℝ) : phi p h ≤ h ^ 2 / 8 := by
  have hf'0 : (p * Real.exp 0 / (1 - p + p * Real.exp 0) - p) = 0 := by
    have h1 : (1 : ℝ) - p + p * Real.exp 0 = 1 := by rw [Real.exp_zero]; ring
    rw [h1]; simp
  have hM : ∀ x, (1 - p) * (p * Real.exp x) / (1 - p + p * Real.exp x) ^ 2 ≤ (1 / 4 : ℝ) := by
    intro x
    have hpos := phi_pos_arg hp0 hp1 x
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((1 - p) - p * Real.exp x)]
  have hb := deriv2_bound_le (f := phi p)
    (f' := fun h ↦ p * Real.exp h / (1 - p + p * Real.exp h) - p)
    (f'' := fun h ↦ (1 - p) * (p * Real.exp h) / (1 - p + p * Real.exp h) ^ 2)
    (fun x ↦ hasDerivAt_phi hp0 hp1 x) (fun x ↦ hasDerivAt_phi' hp0 hp1 x)
    (phi_zero p) hf'0 (M := 1 / 4) hM h
  linarith [hb]

/-! ## Hoeffding's lemma on a finite type -/

/-- **Hoeffding's lemma.** For a nonempty finite `β` and `g : β → ℝ` with pairwise differences
bounded by `c ≥ 0` and `Σ g = 0`, `Σ exp (lam g) ≤ |β| exp (lam² c² / 8)`. -/
theorem finite_hoeffding {β : Type} [Fintype β] [Nonempty β] (g : β → ℝ) (c : ℝ)
    (hc : ∀ x y, |g x - g y| ≤ c) (hmean : ∑ x, g x = 0) (lam : ℝ) :
    ∑ x, Real.exp (lam * g x) ≤ (Fintype.card β : ℝ) * Real.exp (lam ^ 2 * c ^ 2 / 8) := by
  classical
  have hcnn : 0 ≤ c := by obtain ⟨x0⟩ := ‹Nonempty β›; have := hc x0 x0; simpa using this
  have hne : (Finset.univ : Finset β).Nonempty := Finset.univ_nonempty
  obtain ⟨xmin, -, hxmin⟩ := Finset.exists_min_image Finset.univ g hne
  obtain ⟨xmax, -, hxmax⟩ := Finset.exists_max_image Finset.univ g hne
  set a : ℝ := g xmin with ha
  set b : ℝ := g xmax with hb
  have hab : a ≤ b := hxmin xmax (Finset.mem_univ _)
  have hgab : ∀ x, g x ∈ Set.Icc a b :=
    fun x ↦ ⟨hxmin x (Finset.mem_univ _), hxmax x (Finset.mem_univ _)⟩
  have hbac : b - a ≤ c := by
    have hd := hc xmax xmin
    rw [abs_le] at hd
    linarith [hd.1]
  have hncard : 0 < (Fintype.card β : ℝ) := by exact_mod_cast Fintype.card_pos
  rcases eq_or_lt_of_le hab with heq | hlt
  · -- `a = b`: `g` is constant, forced to `0` by the mean.
    have hgconst : ∀ x, g x = a := fun x ↦ le_antisymm (heq ▸ (hgab x).2) (hgab x).1
    have ha0 : a = 0 := by
      have hsum_eq : ∑ x : β, g x = (Fintype.card β : ℝ) * a := by
        simp [hgconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      rw [hmean] at hsum_eq
      exact (mul_eq_zero.mp hsum_eq.symm).resolve_left hncard.ne'
    have hz : ∀ x, g x = 0 := fun x ↦ (hgconst x).trans ha0
    have hL : ∑ x, Real.exp (lam * g x) = (Fintype.card β : ℝ) := by
      simp [hz, mul_zero, Real.exp_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hL]
    have hge1 : (1 : ℝ) ≤ Real.exp (lam ^ 2 * c ^ 2 / 8) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by positivity)
    nlinarith [hge1, hncard]
  · -- `a < b`: the two-point bound, summed, then `phi_le`.
    have hba : (0 : ℝ) < b - a := by linarith
    have hsum : ∑ x, Real.exp (lam * g x) ≤
        (Real.exp (lam * a) / (b - a)) * ((Fintype.card β : ℝ) * b - 0) +
          (Real.exp (lam * b) / (b - a)) * (0 - (Fintype.card β : ℝ) * a) := by
      have hpt : ∀ x, Real.exp (lam * g x) ≤
          (Real.exp (lam * a) / (b - a)) * (b - g x) +
            (Real.exp (lam * b) / (b - a)) * (g x - a) := fun x ↦ by
        have hsec := exp_le_secant hlt (hgab x) lam
        calc Real.exp (lam * g x)
            ≤ ((b - g x) / (b - a)) * Real.exp (lam * a) +
                ((g x - a) / (b - a)) * Real.exp (lam * b) := hsec
          _ = (Real.exp (lam * a) / (b - a)) * (b - g x) +
                (Real.exp (lam * b) / (b - a)) * (g x - a) := by ring
      calc ∑ x, Real.exp (lam * g x)
          ≤ ∑ x, ((Real.exp (lam * a) / (b - a)) * (b - g x) +
              (Real.exp (lam * b) / (b - a)) * (g x - a)) := Finset.sum_le_sum fun x _ ↦ hpt x
        _ = (Real.exp (lam * a) / (b - a)) * (∑ x, (b - g x)) +
              (Real.exp (lam * b) / (b - a)) * (∑ x, (g x - a)) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ = (Real.exp (lam * a) / (b - a)) * ((Fintype.card β : ℝ) * b - 0) +
              (Real.exp (lam * b) / (b - a)) * (0 - (Fintype.card β : ℝ) * a) := by
            rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.sum_const, hmean]
            simp [Finset.card_univ, nsmul_eq_mul, mul_comm]
    have hp0 : 0 ≤ -a / (b - a) := by
      have ha_le0 : a ≤ 0 := by
        have h1 : (Fintype.card β : ℝ) * a ≤ ∑ x : β, g x := by
          have hle := Finset.sum_le_sum (s := (Finset.univ : Finset β)) (fun x _ ↦ (hgab x).1)
          simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hle
        rw [hmean] at h1
        nlinarith [hncard]
      exact div_nonneg (by linarith) hba.le
    have hp1 : -a / (b - a) ≤ 1 := by
      have hb_ge0 : 0 ≤ b := by
        have h1 : ∑ x : β, g x ≤ (Fintype.card β : ℝ) * b := by
          have hle := Finset.sum_le_sum (s := (Finset.univ : Finset β)) (fun x _ ↦ (hgab x).2)
          simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hle
        rw [hmean] at h1
        nlinarith [hncard]
      rw [div_le_one hba]
      linarith [hb_ge0]
    set η : ℝ := lam * (b - a) with hη
    have hexpb : Real.exp (lam * b) = Real.exp (lam * a) * Real.exp η := by
      rw [← Real.exp_add]; congr 1; rw [hη]; ring
    have hval : (Real.exp (lam * a) / (b - a)) * ((Fintype.card β : ℝ) * b - 0) +
        (Real.exp (lam * b) / (b - a)) * (0 - (Fintype.card β : ℝ) * a) =
        (Fintype.card β : ℝ) * (Real.exp (lam * a) *
          ((1 - (-a / (b - a))) + (-a / (b - a)) * Real.exp η)) := by
      rw [hexpb]; field_simp; ring
    have hpos : (0 : ℝ) < 1 - (-a / (b - a)) + (-a / (b - a)) * Real.exp η :=
      phi_pos_arg hp0 hp1 η
    have hlogeq : Real.log (1 - (-a / (b - a)) + (-a / (b - a)) * Real.exp η) =
        phi (-a / (b - a)) η + (-a / (b - a)) * η := by rw [phi]; ring
    have hexpeq : (1 - (-a / (b - a)) + (-a / (b - a)) * Real.exp η) =
        Real.exp (phi (-a / (b - a)) η + (-a / (b - a)) * η) := by
      rw [← hlogeq, Real.exp_log hpos]
    have hcancel : lam * a + (-a / (b - a)) * η = 0 := by rw [hη]; field_simp; ring
    have hexp_arg_eq : lam * a + (phi (-a / (b - a)) η + (-a / (b - a)) * η) =
        phi (-a / (b - a)) η := by linarith [hcancel]
    have hval2 : (Fintype.card β : ℝ) * (Real.exp (lam * a) *
          ((1 - (-a / (b - a))) + (-a / (b - a)) * Real.exp η)) =
        (Fintype.card β : ℝ) * Real.exp (phi (-a / (b - a)) η) := by
      rw [hexpeq, ← Real.exp_add, hexp_arg_eq]
    have hfin1 : ∑ x, Real.exp (lam * g x) ≤
        (Fintype.card β : ℝ) * Real.exp (phi (-a / (b - a)) η) := by
      calc ∑ x, Real.exp (lam * g x) ≤ _ := hsum
        _ = _ := hval
        _ = _ := hval2
    have hsq : (b - a) ^ 2 ≤ c ^ 2 := sq_le_sq' (by linarith [hcnn, hba]) hbac
    have hmul : lam ^ 2 * (b - a) ^ 2 ≤ lam ^ 2 * c ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (sq_nonneg lam)
    have hphibound : phi (-a / (b - a)) η ≤ lam ^ 2 * c ^ 2 / 8 := by
      have h1 := phi_le hp0 hp1 η
      have h2 : η ^ 2 = lam ^ 2 * (b - a) ^ 2 := by rw [hη]; ring
      rw [h2] at h1
      linarith [h1, hmul]
    calc ∑ x, Real.exp (lam * g x) ≤
        (Fintype.card β : ℝ) * Real.exp (phi (-a / (b - a)) η) := hfin1
      _ ≤ (Fintype.card β : ℝ) * Real.exp (lam ^ 2 * c ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hphibound) hncard.le

end McDiarmid

end Quantum
