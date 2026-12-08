/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Potential
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Potential
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Adaptive
import Mathlib.Combinatorics.Enumerative.Stirling

/-!
# Backward FORS coverage under a bound on disclosed leaves

An independent raw SHAKE digest selects a given FORS instance with probability
$2^{-63}$. At that instance it adds at most one leaf to each tree. A binomial
hit count therefore bounds the backward mean from a fixed disclosure ledger.
-/

public section

open scoped BigOperators

namespace SLHDSA.SHAKE128s.AdaptiveFors

open ForsCoverage Quantum

/-- Expectation of a function of the number of successes in independent Bernoulli trials. -/
noncomputable def bernoulliCountMean (θ : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | n + 1, f => (1 - θ) * bernoulliCountMean θ n f + θ * bernoulliCountMean θ n (fun k => f (k + 1))

private theorem bernoulliCountMean_add (θ : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    bernoulliCountMean θ n (fun k => f k + g k) =
      bernoulliCountMean θ n f + bernoulliCountMean θ n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [bernoulliCountMean, ih]; ring

private theorem bernoulliCountMean_mul (θ b : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    bernoulliCountMean θ n (fun k => b * f k) = b * bernoulliCountMean θ n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [bernoulliCountMean, ih]; ring

private theorem succ_descFactorial_succ_add (n k : ℕ) :
    (n + 1).descFactorial (k + 1) = n.descFactorial (k + 1) + (k + 1) * n.descFactorial k := by
  by_cases h : k ≤ n
  · rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ, ← Nat.add_mul]
    congr 1
    omega
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n + 1 < k + 1),
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n < k + 1),
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n < k)]
    simp

/-- The falling factorial moments of the binomial hit count. -/
theorem bernoulliCountMean_descFactorial (θ : ℝ) (n k : ℕ) :
    bernoulliCountMean θ n (fun j => (j.descFactorial k : ℝ)) =
      (n.descFactorial k : ℝ) * θ ^ k := by
  induction n generalizing k with
  | zero => cases k <;> simp [bernoulliCountMean]
  | succ n ih =>
    cases k with
    | zero =>
      have hz : bernoulliCountMean θ n (fun _ => 1) = 1 := by simpa using ih 0
      simp [bernoulliCountMean, hz]
    | succ k =>
      simp only [bernoulliCountMean, succ_descFactorial_succ_add, Nat.cast_add, Nat.cast_mul]
      rw [bernoulliCountMean_add, bernoulliCountMean_mul]
      simp only [ih, pow_succ]
      ring

private theorem expect_raw_view {Y : Type} [Fintype Y] (enc : Y ≃ HashOutput) (f : View → ℝ) :
    (𝔼 y, f (MessageDigest.parse (enc y))) = 𝔼 v, f v := by
  let e := enc.trans (Equiv.ofBijective MessageDigest.split MessageDigest.split_bijective)
  rw [Fintype.expect_equiv e (fun y => f (MessageDigest.parse (enc y))) (fun p => f p.1)
    (fun _ => rfl),
    ← Finset.univ_product_univ, Finset.expect_product]
  simp

private theorem raw_instance_step {Y : Type} [Fintype Y] (enc : Y ≃ HashOutput)
    (i : Instance) (a b : ℝ) :
    (𝔼 y, if i = (MessageDigest.parse (enc y)).1 then a else b) =
      (1 - 1 / 2 ^ 63) * b + (1 / 2 ^ 63) * a := by
  rw [expect_raw_view enc (fun v => if i = v.1 then a else b)]
  change (𝔼 v : Instance × (Tree → Leaf), if i = v.1 then a else b) = _
  rw [← Finset.univ_product_univ, Finset.expect_product]
  change (𝔼 j : Instance, 𝔼 _ : (ForsCoverage.Tree → Leaf), if i = j then a else b) = _
  simp_rw [Fintype.expect_const]
  have split (j : Instance) :
      (if i = j then a else b) = b + (if i = j then a - b else 0) := by split_ifs <;> ring
  simp_rw [split, Finset.expect_add_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  have hc : Fintype.card Instance = 2 ^ 63 := Fintype.card_fin _
  rw [hc, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- The zero-horizon mean candidate potential is the covered fraction of all candidates: the sum
over instances of the products of disclosed-leaf counts, over `2²³¹` candidates. -/
theorem meanCandidatePotential_zero_eq {Y : Type} [Fintype Y] (enc : Y ≃ HashOutput)
    (d : Disclosures) :
    meanCandidatePotential (fun y => MessageDigest.parse (enc y)) 0 d =
      (∑ i, ∏ j, ((d i j).card : ℝ)) / 2 ^ 231 := by
  classical
  change (𝔼 y, if Covered d (MessageDigest.parse (enc y)) then (1 : ℝ) else 0) = _
  rw [expect_raw_view enc (fun v => if Covered d v then 1 else 0), Fintype.expect_eq_sum_div_card]
  simp only [Finset.sum_boole, covered_card, Nat.cast_sum, Nat.cast_prod]
  congr 1
  norm_num [View, Instance, ForsCoverage.Tree, Leaf, MessageDigest.View, MessageDigest.Instance,
    MessageDigest.ForsTree, MessageDigest.ForsLeaf, Fintype.card_prod, Fintype.card_fun,
    totalHeight, forsHeight, forsTrees]

/-- A ledger score obeying the independent-read recurrence is bounded by the binomial average
of any per-instance load bound on its zero-horizon value. -/
theorem le_bernoulliCountMean_of_load {Y : Type} [Fintype Y] (enc : Y ≃ HashOutput)
    (score : ℕ → Disclosures → ℝ) (f : ℕ → ℝ) (denominator : ℝ)
    (initial : ∀ d (k : Instance → ℕ), (∀ i j, (d i j).card ≤ k i) →
      score 0 d ≤ (∑ i, f (k i)) / denominator)
    (recurrence : ∀ n d, score (n + 1) d =
      𝔼 y, score n (disclose d (MessageDigest.parse (enc y))))
    (n : ℕ) (d : Disclosures) (k : Instance → ℕ) (hk : ∀ i j, (d i j).card ≤ k i) :
    score n d ≤ (∑ i, bernoulliCountMean (1 / 2 ^ 63) n (fun t => f (k i + t))) /
      denominator := by
  classical
  induction n generalizing d k with
  | zero => simpa [bernoulliCountMean] using initial d k hk
  | succ n ih =>
    let view y := MessageDigest.parse (enc y)
    let next y i := if i = (view y).1 then k i + 1 else k i
    have step (y : Y) := ih (disclose d (view y)) (next y) (by
      intro i j
      by_cases h : i = (view y).1
      · simpa only [disclose, next, ite_eq_left h] using
          (Finset.card_insert_le ..).trans (Nat.succ_le_succ (hk i j))
      · simpa [disclose, next, h] using hk i j)
    rw [recurrence]
    apply (Finset.expect_le_expect (fun y _ => step y)).trans_eq
    rw [← Finset.expect_div, Finset.expect_sum_comm]
    apply congrArg (· / denominator)
    apply Finset.sum_congr rfl
    intro i _
    let moment (l : ℕ) := bernoulliCountMean (1 / 2 ^ 63) n (fun t => f (l + t))
    change (𝔼 y, moment (next y i)) = _
    simp_rw [next, apply_ite moment]
    rw [raw_instance_step enc i]
    unfold moment
    simp only [bernoulliCountMean, Nat.succ_add, Nat.add_succ]

/-- Per-instance load bounds propagate through the full raw parser. The future binomial
count includes every hit, including disclosures that repeat a leaf. -/
theorem meanCandidatePotential_le_binomial {Y : Type} [Fintype Y] (enc : Y ≃ HashOutput)
    (n : ℕ) (d : Disclosures) (k : Instance → ℕ) (hk : ∀ i j, (d i j).card ≤ k i) :
    meanCandidatePotential (fun y => MessageDigest.parse (enc y)) n d ≤
      (∑ i, bernoulliCountMean (1 / 2 ^ 63) n (fun t => ((k i : ℝ) + t) ^ 14)) / 2 ^ 231 := by
  have h := le_bernoulliCountMean_of_load enc
    (meanCandidatePotential (fun y => MessageDigest.parse (enc y)))
    (fun l => (l : ℝ) ^ 14) (2 ^ 231) (by
    intro d k hk
    rw [meanCandidatePotential_zero_eq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    have h := Finset.prod_le_prod (s := (Finset.univ : Finset ForsCoverage.Tree))
      (fun j _ => hk i j)
    have hcard : (Finset.univ : Finset ForsCoverage.Tree).card = 14 := by
      rw [Finset.card_univ]; exact Fintype.card_fin _
    have h' : (∏ j, ((d i j).card : ℝ)) ≤ (k i : ℝ) ^ 14 := by
      exact_mod_cast (by simpa only [Finset.prod_const, hcard] using h :
        (∏ j, (d i j).card) ≤ k i ^ 14)
    exact h')
    (meanCandidatePotential_succ _) n d k hk
  simpa only [Nat.cast_add] using h

private theorem binomial_sum {I : Type} (s : Finset I) (θ : ℝ) (n : ℕ) (f : I → ℕ → ℝ) :
    bernoulliCountMean θ n (fun t => ∑ i ∈ s, f i t) =
      ∑ i ∈ s, bernoulliCountMean θ n (f i) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [bernoulliCountMean, ih, Finset.mul_sum, Finset.sum_add_distrib]

/-- The `j`-th moment of a binomial count of at most `2⁶⁴` trials with success probability
`2⁻⁶³` is at most the Touchard value `Σᵢ S(j, i) 2ⁱ`. -/
theorem bernoulliCountMean_pow_le (n j : ℕ) (hn : n ≤ 2 ^ 64) :
    bernoulliCountMean (1 / 2 ^ 63) n (fun t => (t : ℝ) ^ j) ≤
      ((∑ i ∈ Finset.range (j + 1), Nat.stirlingSecond j i * 2 ^ i : ℕ) : ℝ) := by
  have expand (t : ℕ) : (t : ℝ) ^ j = ∑ i ∈ Finset.range (j + 1),
      (Nat.stirlingSecond j i : ℝ) * (t.descFactorial i : ℝ) := by
    exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial t j
  simp_rw [expand, binomial_sum, bernoulliCountMean_mul, bernoulliCountMean_descFactorial]
  push_cast
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hc : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
  calc
    _ ≤ (n : ℝ) ^ i * (1 / 2 ^ 63) ^ i := by
      gcongr
      exact_mod_cast Nat.descFactorial_le_pow n i
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) i

private def shiftedNumerator (c : ℕ) : ℕ :=
  ∑ j ∈ Finset.range 15, Nat.choose 14 j * c ^ (14 - j) *
    (∑ i ∈ Finset.range (j + 1), Nat.stirlingSecond j i * 2 ^ i)

private theorem shifted_moment_le (n c : ℕ) (hn : n ≤ 2 ^ 64) :
    bernoulliCountMean (1 / 2 ^ 63) n (fun t => ((c : ℝ) + t) ^ 14) ≤
      shiftedNumerator c := by
  have expand (t : ℕ) : ((c : ℝ) + t) ^ 14 = ∑ j ∈ Finset.range 15,
      (((14 : ℕ).choose j : ℝ) * c ^ (14 - j)) * (t : ℝ) ^ j := by
    rw [add_comm, add_pow]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [expand, binomial_sum, bernoulliCountMean_mul]
  unfold shiftedNumerator
  push_cast
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    bernoulliCountMean_pow_le n j hn

private theorem uniform_load_bound {Y : Type} [Fintype Y] (enc : Y ≃ HashOutput)
    (n c : ℕ) (hn : n ≤ 2 ^ 64) (d : Disclosures) (hk : ∀ i j, (d i j).card ≤ c) :
    meanCandidatePotential (fun y => MessageDigest.parse (enc y)) n d ≤
      (shiftedNumerator c : ℝ) / 2 ^ 168 := by
  refine (meanCandidatePotential_le_binomial enc n d (fun _ => c) hk).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    show Fintype.card Instance = 2 ^ 63 from Fintype.card_fin _]
  have := shifted_moment_le n c hn
  push_cast
  linarith

/-- The unrounded fourteenth-moment estimate for a ledger with no disclosures. -/
theorem meanCandidatePotential_empty_le_moment {Y : Type} [Fintype Y] (enc : Y ≃ HashOutput)
    (n : ℕ) (hn : n ≤ 2 ^ 64) :
    meanCandidatePotential (fun y => MessageDigest.parse (enc y)) n (fun _ _ => ∅) ≤
      20732504062 / 2 ^ 168 := by
  simpa only [show shiftedNumerator 0 = 20732504062 by decide, Nat.cast_ofNat] using
    (uniform_load_bound enc n 0 hn (fun _ _ => ∅) (by simp))

/-- Before any disclosures the independent backward mean is below the SHAKE-128s
initial coverage budget for every horizon up to the signing cap. -/
theorem meanCandidatePotential_empty_le {Y : Type} [Fintype Y] (enc : Y ≃ HashOutput)
    (n : ℕ) (hn : n ≤ 2 ^ 64) :
    meanCandidatePotential (fun y => MessageDigest.parse (enc y)) n (fun _ _ => ∅) ≤
      1 / 2 ^ 133 := by
  exact (meanCandidatePotential_empty_le_moment enc n hn).trans (by norm_num)

/-- A live ledger with at most forty leaves in each tree gives the scaled-read
mean bound for every successor, including a disclosure that crosses the guard. -/
theorem meanCandidatePotential_disclose_le {Y : Type} [Fintype Y] (enc : Y ≃ HashOutput)
    (n : ℕ) (hn : n ≤ 2 ^ 64) (d : Disclosures) (live : ∀ i j, (d i j).card ≤ 40)
    (v : View) :
    meanCandidatePotential (fun y => MessageDigest.parse (enc y)) n (disclose d v) ≤
      1 / 2 ^ 91 := by
  refine (uniform_load_bound enc n 41 hn _ ?_).trans ?_
  · intro i j
    unfold disclose
    split
    · exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ (live i j))
    · exact (live i j).trans (by decide)
  · rw [show shiftedNumerator 41 = 82188572862290513924435 by decide]
    norm_num

/-- A ledger crosses the guard once some instance and tree has forty-one distinct leaves. -/
def LoadOverflow (d : Disclosures) : Prop := ∃ i j, 41 ≤ (d i j).card

/-- A live branch is exactly one satisfying the per-tree bound used by the signing estimate. -/
theorem not_loadOverflow_iff (d : Disclosures) :
    ¬ LoadOverflow d ↔ ∀ i j, (d i j).card ≤ 40 := by
  simp only [LoadOverflow, not_exists, Nat.not_le, Nat.lt_succ_iff]

/-- The ideal probability of reaching the load guard under independent remaining digests. -/
noncomputable def overflowProbability {Y : Type} [Fintype Y] (enc : Y ≃ HashOutput) :=
  disclosureAverage (fun y => MessageDigest.parse (enc y))
    (fun d => by classical exact if LoadOverflow d then (1 : ℝ) else 0)

/-- One independent raw digest advances the ideal guard calculation by one disclosure. -/
theorem overflowProbability_succ {Y : Type} [Fintype Y] (enc : Y ≃ HashOutput)
    (n : ℕ) (d : Disclosures) : overflowProbability enc (n + 1) d =
      𝔼 y, overflowProbability enc n (disclose d (MessageDigest.parse (enc y))) := by
  simp only [overflowProbability, disclosureAverage]

/-- A disclosure keeps an overflowing ledger overflowing. -/
theorem loadOverflow_disclose {d : Disclosures} (v : View) (h : LoadOverflow d) :
    LoadOverflow (disclose d v) := by
  obtain ⟨i, j, hij⟩ := h
  refine ⟨i, j, hij.trans (Finset.card_le_card ?_)⟩
  unfold disclose
  split <;> simp

/-- A guard reached at any prefix still contributes unit weight at the horizon. -/
theorem overflowProbability_of_overflow {Y : Type} [Fintype Y] (enc : Y ≃ HashOutput)
    (n : ℕ) (d : Disclosures) (h : LoadOverflow d) : overflowProbability enc n d = 1 := by
  classical
  let _ := enc.nonempty
  induction n generalizing d with
  | zero => simp [overflowProbability, disclosureAverage, h]
  | succ n ih =>
    change (𝔼 y, overflowProbability enc n (disclose d (MessageDigest.parse (enc y)))) = 1
    simp only [ih _ (loadOverflow_disclose _ h), Fintype.expect_const]

private theorem overflowProbability_mem_Icc {Y : Type} [Fintype Y] [Nonempty Y]
    (enc : Y ≃ HashOutput) (n : ℕ) (d : Disclosures) :
    overflowProbability enc n d ∈ Set.Icc 0 1 := by
  classical
  induction n generalizing d with
  | zero => simp only [overflowProbability, disclosureAverage]; split <;> simp
  | succ n ih =>
    exact ⟨Finset.expect_nonneg fun y _ => (ih (disclose d (MessageDigest.parse (enc y)))).1,
      Finset.expect_le Finset.univ_nonempty fun y _ => (ih _).2⟩

/-- One more remaining disclosure does not lower the ideal overflow probability: an overflowing
ledger stays overflowing. -/
theorem overflowProbability_le_succ {Y : Type} [Fintype Y] [Nonempty Y] (enc : Y ≃ HashOutput)
    (n : ℕ) (d : Disclosures) :
    overflowProbability enc n d ≤ overflowProbability enc (n + 1) d := by
  classical
  induction n generalizing d with
  | zero =>
    by_cases h : LoadOverflow d
    · rw [overflowProbability_of_overflow enc _ _ h, overflowProbability_of_overflow enc _ _ h]
    · have zero : overflowProbability enc 0 d = 0 := by
        simp [overflowProbability, disclosureAverage, h]
      rw [zero]
      exact (overflowProbability_mem_Icc enc _ _).1
  | succ n ih =>
    rw [overflowProbability_succ, overflowProbability_succ enc (n + 1)]
    exact Finset.expect_le_expect fun y _ => ih _

/-- The overflow score on the actual honest compressed read incurs at most one occupied
mass charge, uniformly over prior amplitudes on the cell. -/
theorem overflowProbability_read_le {Y : Type} [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (enc : Y ≃ HashOutput) (n : ℕ) (d : Disclosures) (fallback : Y) (ψ : Option Y → ℂ) :
    ∑ y, coverageScore (overflowProbability enc n (disclose d (MessageDigest.parse (enc y)))) *
        readMass fallback {y} ψ ≤
      coverageScore (overflowProbability enc (n + 1) d) * (∑ u, ‖ψ u‖ ^ 2) +
        5 * ∑ y, ‖ψ (some y)‖ ^ 2 :=
  coverageScore_read_le fallback _ (fun _ => overflowProbability_mem_Icc enc n _) ψ

/-- From the empty ledger the ideal probability of ever crossing the guard is below
the stopped-branch budget, uniformly up to the signing cap. -/
theorem overflowProbability_empty_lt {Y : Type} [Fintype Y] (enc : Y ≃ HashOutput)
    (n : ℕ) (hn : n ≤ 2 ^ 64) :
    overflowProbability enc n (fun _ _ => ∅) < 1 / 2 ^ 60 := by
  classical
  have h := le_bernoulliCountMean_of_load enc (overflowProbability enc)
    (fun l => (l.descFactorial 41 : ℝ)) (Nat.factorial 41 : ℝ) (by
      intro d k hk
      change (if LoadOverflow d then (1 : ℝ) else 0) ≤ _
      split
      · rename_i hit
        obtain ⟨i, j, hij⟩ := hit
        have hf : Nat.factorial 41 ≤ (k i).descFactorial 41 := by
          simpa only [Nat.descFactorial_self] using Nat.descFactorial_le 41 (hij.trans (hk i j))
        apply (le_div_iff₀ (by positivity)).mpr
        rw [one_mul]
        have hr : (Nat.factorial 41 : ℝ) ≤ ((k i).descFactorial 41 : ℝ) := by exact_mod_cast hf
        exact hr.trans
          (Finset.single_le_sum (f := fun j => ((k j).descFactorial 41 : ℝ))
            (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i))
      · positivity) (fun _ _ => rfl) n (fun _ _ => ∅) (fun _ => 0) (by simp)
  simp only [Nat.zero_add, bernoulliCountMean_descFactorial, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, show Fintype.card Instance = 2 ^ 63 from Fintype.card_fin _] at h
  apply h.trans_lt
  have hc : n.descFactorial 41 ≤ (2 ^ 64) ^ 41 :=
    (Nat.descFactorial_le_pow n 41).trans (Nat.pow_le_pow_left hn 41)
  have hc' : (n.descFactorial 41 : ℝ) ≤ ((2 : ℝ) ^ 64) ^ 41 := by exact_mod_cast hc
  have hf : 2 ^ 164 < (Nat.factorial 41 : ℝ) := by
    exact_mod_cast (by decide : (2 : ℕ) ^ 164 < Nat.factorial 41)
  rw [div_lt_iff₀ (by positivity)]
  push_cast
  linarith

end SLHDSA.SHAKE128s.AdaptiveFors
