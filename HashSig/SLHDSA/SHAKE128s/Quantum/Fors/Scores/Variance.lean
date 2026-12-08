/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Load
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Potential

/-!
# Variance of the ideal FORS ledger mean

After `n` independent raw digest reads from a ledger `d`, the zero-horizon mean candidate
potential is the fraction of uniform candidates covered by the final ledger. Its expectation
is the backward mean `meanCandidatePotential parse n d`. This file bounds its variance.

The mean is a sum over FORS instances of the per-instance products of disclosed-leaf counts.
Each read changes one instance only, and every per-instance term grows under disclosure, so
two terms at distinct instances are negatively correlated (`disclosureAverage_mul_le`). The
variance is therefore at most the expected sum of the squared per-instance terms, which a
twenty-eighth binomial moment bounds. For SHAKE-128s and at most `2⁶⁴` reads this gives
`Var ≤ T₂₈(2) / 2³⁹⁹ < 2⁻³¹⁵` with the Touchard value `T₂₈(2) = Σᵢ S(28, i) 2ⁱ`
(`ledgerMeanVariance_le_touchard`), hence `Var ≤ 2⁻²⁹⁴` (`ledgerMeanVariance_le`).
-/

public section

open scoped BigOperators

namespace SLHDSA.SHAKE128s.AdaptiveFors

open ForsCoverage

section Average

variable {Y : Type} [Fintype Y] (parse : Y → View)

/-! ## Linearity and monotonicity of the backward average -/

/-- One more independent read averages the backward average over its outcome. -/
theorem disclosureAverage_succ (f : Disclosures → ℝ) (n : ℕ) (d : Disclosures) :
    disclosureAverage parse f (n + 1) d =
      𝔼 y, disclosureAverage parse f n (disclose d (parse y)) := by
  rw [disclosureAverage]

/-- The backward average is additive in the terminal score. -/
theorem disclosureAverage_add (f g : Disclosures → ℝ) (n : ℕ) (d : Disclosures) :
    disclosureAverage parse (fun e => f e + g e) n d =
      disclosureAverage parse f n d + disclosureAverage parse g n d := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    simp only [disclosureAverage, ih]
    exact Finset.expect_add_distrib ..

/-- The backward average commutes with scaling the terminal score. -/
theorem disclosureAverage_const_mul (c : ℝ) (f : Disclosures → ℝ) (n : ℕ) (d : Disclosures) :
    disclosureAverage parse (fun e => c * f e) n d = c * disclosureAverage parse f n d := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    simp only [disclosureAverage, ih]
    exact (Finset.mul_expect ..).symm

/-- The backward average commutes with finite sums of terminal scores. -/
theorem disclosureAverage_sum {ι : Type} (s : Finset ι) (f : ι → Disclosures → ℝ) (n : ℕ)
    (d : Disclosures) :
    disclosureAverage parse (fun e => ∑ i ∈ s, f i e) n d =
      ∑ i ∈ s, disclosureAverage parse (f i) n d := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    simp only [disclosureAverage, ih]
    exact Finset.expect_sum_comm ..

/-- The backward average of a constant score is that constant. -/
theorem disclosureAverage_const [Nonempty Y] (c : ℝ) (n : ℕ) (d : Disclosures) :
    disclosureAverage parse (fun _ => c) n d = c := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => simp only [disclosureAverage, ih, Fintype.expect_const]

/-- The backward average is monotone in the terminal score. -/
theorem disclosureAverage_mono {f g : Disclosures → ℝ} (h : ∀ e, f e ≤ g e)
    (n : ℕ) (d : Disclosures) :
    disclosureAverage parse f n d ≤ disclosureAverage parse g n d := by
  induction n generalizing d with
  | zero => exact h d
  | succ n ih => exact Finset.expect_le_expect fun y _ => ih _

/-- The backward average of a nonnegative score is nonnegative. -/
theorem disclosureAverage_nonneg {f : Disclosures → ℝ} (h : ∀ e, 0 ≤ f e) (n : ℕ)
    (d : Disclosures) : 0 ≤ disclosureAverage parse f n d := by
  induction n generalizing d with
  | zero => exact h d
  | succ n ih => exact Finset.expect_nonneg fun y _ => ih _

/-- The backward mean candidate potential is the backward average of the zero-horizon mean. -/
theorem meanCandidatePotential_eq_disclosureAverage (n : ℕ) (d : Disclosures) :
    meanCandidatePotential parse n d =
      disclosureAverage parse (meanCandidatePotential parse 0) n d := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [meanCandidatePotential_succ]
    simp only [ih]
    rfl

/-- The backward average of a squared deviation from its own mean is the second moment minus
the squared mean. -/
theorem disclosureAverage_sq_sub [Nonempty Y] (f : Disclosures → ℝ) (n : ℕ) (d : Disclosures) :
    disclosureAverage parse (fun e => (f e - disclosureAverage parse f n d) ^ 2) n d =
      disclosureAverage parse (fun e => f e ^ 2) n d - disclosureAverage parse f n d ^ 2 := by
  set m := disclosureAverage parse f n d
  have expand (e : Disclosures) :
      (f e - m) ^ 2 = f e ^ 2 + ((-2 * m) * f e + m ^ 2) := by ring
  simp only [expand, disclosureAverage_add, disclosureAverage_const_mul, disclosureAverage_const]
  ring

/-- The squared backward average is at most the backward average of the square. -/
theorem disclosureAverage_sq_le [Nonempty Y] (f : Disclosures → ℝ) (n : ℕ) (d : Disclosures) :
    disclosureAverage parse f n d ^ 2 ≤ disclosureAverage parse (fun e => f e ^ 2) n d := by
  have h := disclosureAverage_nonneg parse
    (fun e => sq_nonneg (f e - disclosureAverage parse f n d)) n d
  rw [disclosureAverage_sq_sub] at h
  linarith

/-! ## Negative correlation across instances -/

/-- A ledger score depends on the disclosures at one instance only. -/
def DependsOnInstance (i : Instance) (f : Disclosures → ℝ) : Prop :=
  ∀ d e : Disclosures, d i = e i → f d = f e

/-- A disclosure only adds leaves. -/
theorem le_disclose (d : Disclosures) (v : View) : d ≤ disclose d v := by
  intro i j
  rw [disclose_apply]
  split_ifs
  · exact Finset.subset_insert ..
  · exact le_rfl

/-- Disclosing the same view preserves the inclusion order of ledgers. -/
theorem disclose_mono {d e : Disclosures} (h : d ≤ e) (v : View) :
    disclose d v ≤ disclose e v := by
  intro i j
  rw [disclose_apply, disclose_apply]
  split_ifs
  · exact Finset.insert_subset_insert _ (h i j)
  · exact h i j

/-- Backward averaging preserves dependence on a single instance. -/
theorem dependsOnInstance_disclosureAverage {i : Instance} {f : Disclosures → ℝ}
    (hf : DependsOnInstance i f) (n : ℕ) :
    DependsOnInstance i (disclosureAverage parse f n) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro d e hde
    refine Finset.expect_congr rfl fun y _ => ih _ _ ?_
    by_cases h : i = (parse y).1
    · funext j
      simp [disclose_apply, ← h, hde]
    · rw [disclose_apply_of_ne h, disclose_apply_of_ne h, hde]

/-- Backward averaging preserves monotonicity in the ledger. -/
theorem monotone_disclosureAverage {f : Disclosures → ℝ} (hf : Monotone f) (n : ℕ) :
    Monotone (disclosureAverage parse f n) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro d e hde
    exact Finset.expect_le_expect fun y _ => ih (disclose_mono hde _)

/-- Two monotone scores of distinct instances are negatively correlated under independent
reads: each read moves at most one of them, and neither decreases. -/
theorem disclosureAverage_mul_le [Nonempty Y] {i i' : Instance} (hii : i ≠ i')
    {f g : Disclosures → ℝ} (hf : DependsOnInstance i f) (hg : DependsOnInstance i' g)
    (mf : Monotone f) (mg : Monotone g) (n : ℕ) (d : Disclosures) :
    disclosureAverage parse (fun e => f e * g e) n d ≤
      disclosureAverage parse f n d * disclosureAverage parse g n d := by
  induction n generalizing d with
  | zero => exact le_rfl
  | succ n ih =>
    set F := disclosureAverage parse f n
    set G := disclosureAverage parse g n
    have dF := dependsOnInstance_disclosureAverage parse hf n
    have dG := dependsOnInstance_disclosureAverage parse hg n
    have upF (y : Y) : F d ≤ F (disclose d (parse y)) :=
      monotone_disclosureAverage parse mf n (le_disclose d _)
    have upG (y : Y) : G d ≤ G (disclose d (parse y)) :=
      monotone_disclosureAverage parse mg n (le_disclose d _)
    -- At most one of the two scores moves on each read.
    have split (y : Y) : F (disclose d (parse y)) * G (disclose d (parse y)) =
        F (disclose d (parse y)) * G d + F d * G (disclose d (parse y)) - F d * G d := by
      by_cases h : i = (parse y).1
      · have hG : G (disclose d (parse y)) = G d :=
          dG _ _ (disclose_apply_of_ne (h ▸ hii.symm) d)
        rw [hG]; ring
      · have hF : F (disclose d (parse y)) = F d := dF _ _ (disclose_apply_of_ne h d)
        rw [hF]; ring
    change (𝔼 y, disclosureAverage parse (fun e => f e * g e) n (disclose d (parse y))) ≤
      (𝔼 y, F (disclose d (parse y))) * (𝔼 y, G (disclose d (parse y)))
    refine (Finset.expect_le_expect fun y _ => (ih _).trans_eq (split y)).trans ?_
    rw [Finset.expect_sub_distrib, Finset.expect_add_distrib, ← Finset.expect_mul,
      ← Finset.mul_expect, Fintype.expect_const]
    have hEF : F d ≤ 𝔼 y, F (disclose d (parse y)) :=
      (Fintype.expect_const (F d)).symm.le.trans (Finset.expect_le_expect fun y _ => upF y)
    have hEG : G d ≤ 𝔼 y, G (disclose d (parse y)) :=
      (Fintype.expect_const (G d)).symm.le.trans (Finset.expect_le_expect fun y _ => upG y)
    nlinarith [mul_nonneg (sub_nonneg.mpr hEF) (sub_nonneg.mpr hEG)]

end Average

/-! ## The SHAKE-128s ledger -/

/-- The covered-candidate count of one instance, scaled by the number of candidates. -/
noncomputable def instanceMass (i : Instance) (d : Disclosures) : ℝ :=
  (∏ j, ((d i j).card : ℝ)) / 2 ^ 231

/-- An instance mass depends on its own instance only. -/
theorem dependsOnInstance_instanceMass (i : Instance) :
    DependsOnInstance i (instanceMass i) := by
  intro d e h
  simp only [instanceMass, h]

/-- An instance mass grows with the ledger. -/
theorem monotone_instanceMass (i : Instance) : Monotone (instanceMass i) := by
  intro d e h
  unfold instanceMass
  gcongr with j
  exact h i j

/-- An instance mass is nonnegative. -/
theorem instanceMass_nonneg (i : Instance) (d : Disclosures) : 0 ≤ instanceMass i d := by
  unfold instanceMass
  positivity

/-- The squared instance masses are bounded by twenty-eighth powers of per-instance loads. -/
theorem sum_instanceMass_sq_le (d : Disclosures) (k : Instance → ℕ)
    (hk : ∀ i j, (d i j).card ≤ k i) :
    ∑ i, instanceMass i d * instanceMass i d ≤ (∑ i, (k i : ℝ) ^ 28) / 2 ^ 462 := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have hp : (∏ j, ((d i j).card : ℝ)) ≤ (k i : ℝ) ^ 14 := by
    have h := Finset.prod_le_prod (s := (Finset.univ : Finset ForsCoverage.Tree))
      (fun j _ => hk i j)
    have hcard : (Finset.univ : Finset ForsCoverage.Tree).card = 14 := by
      rw [Finset.card_univ]; exact Fintype.card_fin _
    exact_mod_cast (by simpa only [Finset.prod_const, hcard] using h :
      (∏ j, (d i j).card) ≤ k i ^ 14)
  have h0 : 0 ≤ ∏ j, ((d i j).card : ℝ) := Finset.prod_nonneg fun j _ => Nat.cast_nonneg _
  have hsq := mul_le_mul hp hp h0 (by positivity)
  unfold instanceMass
  rw [div_mul_div_comm, ← pow_add, show (k i : ℝ) ^ 28 = (k i : ℝ) ^ 14 * (k i : ℝ) ^ 14 by ring]
  exact div_le_div_of_nonneg_right hsq (by positivity)

/-- The Touchard value `T₂₈(2) = Σᵢ S(28, i) 2ⁱ`, the twenty-eighth moment bound of a binomial
count with mean at most two. -/
def touchard28 : ℕ := ∑ i ∈ Finset.range 29, Nat.stirlingSecond 28 i * 2 ^ i

/-- The numerical value of `touchard28`. -/
theorem touchard28_eq : touchard28 = 17208434165059531880467902 := by
  decide

section Ledger

variable {Y : Type} [Fintype Y]

/-- The ledger mean is the sum of the instance masses. -/
theorem meanCandidatePotential_zero_eq_sum (enc : Y ≃ HashOutput)
    (d : Disclosures) :
    meanCandidatePotential (fun y => MessageDigest.parse (enc y)) 0 d =
      ∑ i, instanceMass i d := by
  rw [meanCandidatePotential_zero_eq, Finset.sum_div]
  rfl

/-- **Ideal ledger variance.** After at most `2⁶⁴` independent raw reads from the empty ledger,
the zero-horizon mean candidate potential deviates from its exact mean, the backward mean of
the empty ledger, with second moment at most `T₂₈(2) / 2³⁹⁹`. -/
theorem ledgerMeanVariance_le_touchard (enc : Y ≃ HashOutput) (n : ℕ)
    (hn : n ≤ 2 ^ 64) :
    let parse y := MessageDigest.parse (enc y)
    disclosureAverage parse
        (fun d => (meanCandidatePotential parse 0 d -
          meanCandidatePotential parse n (fun _ _ => ∅)) ^ 2) n (fun _ _ => ∅) ≤
      touchard28 / 2 ^ 399 := by
  intro parse
  have : Nonempty Y := ⟨enc.symm (Classical.arbitrary _)⟩
  set d₀ : Disclosures := fun _ _ => ∅
  have hmean : meanCandidatePotential parse 0 = fun d => ∑ i, instanceMass i d :=
    funext (meanCandidatePotential_zero_eq_sum enc)
  rw [meanCandidatePotential_eq_disclosureAverage parse n,
    disclosureAverage_sq_sub parse _ n d₀, hmean]
  simp only [sq, Finset.sum_mul_sum, disclosureAverage_sum, ← Finset.sum_sub_distrib]
  -- Cross-instance terms are nonpositive; diagonal terms are at most the second moment.
  have diag (i : Instance) : ∑ i', (disclosureAverage parse
      (fun e => instanceMass i e * instanceMass i' e) n d₀ -
        disclosureAverage parse (instanceMass i) n d₀ *
          disclosureAverage parse (instanceMass i') n d₀) ≤
      disclosureAverage parse (fun e => instanceMass i e * instanceMass i e) n d₀ := by
    calc _ ≤ ∑ i', if i' = i then
            disclosureAverage parse (fun e => instanceMass i e * instanceMass i e) n d₀ else 0 := by
          refine Finset.sum_le_sum fun i' _ => ?_
          split_ifs with h
          · subst h
            have := mul_nonneg (disclosureAverage_nonneg parse (instanceMass_nonneg i') n d₀)
              (disclosureAverage_nonneg parse (instanceMass_nonneg i') n d₀)
            linarith
          · exact sub_nonpos.mpr (disclosureAverage_mul_le parse (Ne.symm h)
              (dependsOnInstance_instanceMass i) (dependsOnInstance_instanceMass i')
              (monotone_instanceMass i) (monotone_instanceMass i') n d₀)
      _ = _ := by simp
  refine (Finset.sum_le_sum fun i _ => diag i).trans ?_
  rw [← disclosureAverage_sum]
  -- The twenty-eighth binomial moment bounds the second moment.
  have bound := le_bernoulliCountMean_of_load enc
    (disclosureAverage parse (fun e => ∑ i, instanceMass i e * instanceMass i e))
    (fun l => (l : ℝ) ^ 28) (2 ^ 462) (fun d k hk => sum_instanceMass_sq_le d k hk)
    (fun _ _ => rfl) n d₀ (fun _ => 0) (fun _ _ => Finset.card_empty.le)
  refine bound.trans ?_
  simp only [zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    show Fintype.card Instance = 2 ^ 63 from Fintype.card_fin _]
  have hm : bernoulliCountMean (1 / 2 ^ 63) n (fun t => (t : ℝ) ^ 28) ≤ touchard28 :=
    bernoulliCountMean_pow_le n 28 hn
  rw [Nat.cast_pow, Nat.cast_ofNat, show (2 : ℝ) ^ 462 = 2 ^ 63 * 2 ^ 399 by rw [← pow_add],
    mul_div_mul_left _ _ (by positivity)]
  exact div_le_div_of_nonneg_right (by simpa only [Nat.cast_id] using hm) (by positivity)

/-- The SHAKE-128s ideal ledger variance is below `2⁻²⁹⁴` for at most `2⁶⁴` reads. -/
theorem ledgerMeanVariance_le (enc : Y ≃ HashOutput) (n : ℕ)
    (hn : n ≤ 2 ^ 64) :
    let parse y := MessageDigest.parse (enc y)
    disclosureAverage parse
        (fun d => (meanCandidatePotential parse 0 d -
          meanCandidatePotential parse n (fun _ _ => ∅)) ^ 2) n (fun _ _ => ∅) ≤
      1 / 2 ^ 294 := by
  refine (ledgerMeanVariance_le_touchard enc n hn).trans ?_
  rw [touchard28_eq, show (2 : ℝ) ^ 399 = 2 ^ 105 * 2 ^ 294 by rw [← pow_add],
    ← div_div]
  gcongr
  rw [div_le_one (by positivity)]
  norm_num

end Ledger

end SLHDSA.SHAKE128s.AdaptiveFors
