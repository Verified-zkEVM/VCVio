/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Potential
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Potential
import VCVio.Quantum.Oracle.Compressed.LocalPotential

/-!
# Joint threshold and coverage score on the compressed database

The backward probability counts terminal coverage of any eligible recorded view.
The generic score can also mark prefixes at which the mean candidate potential exceeds a
threshold. The SHAKE-128s coverage bound uses threshold 2, which exceeds every such mean.
Its separate load guard checks the number of disclosed leaves per tree.
Signing removes its own address from eligibility and adds its actual digest to the history.
-/

public section

open Quantum Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace SLHDSA.SHAKE128s.AdaptiveFors

open ForsCoverage
variable {Y : Type}

section Views

variable {X : Type}

/-- Parsed contents of the filled, eligible addresses. Equal views coalesce. -/
noncomputable def eligibleViews (parse : Y → View) (eligible : Finset X) (D : Database X Y) :
    Finset View := eligible.biUnion fun i => (D i).toFinset.image parse

/-- The eligible views read only the eligible cells of the database. -/
theorem eligibleViews_congr (parse : Y → View) (eligible : Finset X) {D D' : Database X Y}
    (agree : ∀ x ∈ eligible, D x = D' x) :
    eligibleViews parse eligible D = eligibleViews parse eligible D' :=
  Finset.biUnion_congr rfl fun x hx => by rw [agree x hx]

variable [DecidableEq X]

/-- Separating one cell leaves the parsed views of all other eligible addresses. -/
theorem eligibleViews_update (parse : Y → View) (eligible : Finset X)
    (D : Database X Y) (a : X) (u : Option Y) :
    eligibleViews parse eligible (Function.update D a u) =
      (if a ∈ eligible then u.toFinset.image parse else ∅) ∪
        eligibleViews parse (eligible.erase a) D := by
  classical
  ext v
  simp only [eligibleViews, Finset.mem_biUnion, Finset.mem_union, Finset.mem_erase]
  constructor
  · rintro ⟨i, hi, hv⟩
    by_cases he : i = a
    · subst i
      exact Or.inl (by simpa [hi] using hv)
    · exact Or.inr ⟨i, ⟨he, hi⟩, by simpa [Function.update_of_ne he] using hv⟩
  · rintro (hv | ⟨i, ⟨he, hi⟩, hv⟩)
    · split_ifs at hv with ha
      · exact ⟨a, ha, by simpa using hv⟩
      · simp at hv
    · exact ⟨i, hi, by simpa [Function.update_of_ne he] using hv⟩

/-- Recompression at the signing address leaves the surviving eligible views unchanged. -/
theorem eligibleViews_erase_update (parse : Y → View) (eligible : Finset X)
    (D : Database X Y) (a : X) (u : Option Y) :
    eligibleViews parse (eligible.erase a) (Function.update D a u) =
      eligibleViews parse (eligible.erase a) D := by
  simp [eligibleViews_update]

end Views

variable [Fintype Y]

open Classical in
/-- Crossing at any prefix, or coverage of at least one recorded view at the horizon,
on a common independent disclosure tape. -/
noncomputable def unionProbability (parse : Y → View) (τ : ℝ) (S : Finset View) :
    ℕ → Disclosures → ℝ
  | 0, d => if τ ≤ meanCandidatePotential parse 0 d ∨ ∃ v ∈ S, Covered d v then 1 else 0
  | n + 1, d => if τ ≤ meanCandidatePotential parse (n + 1) d then 1 else
      𝔼 y, unionProbability parse τ S n (disclose d (parse y))

open Classical in
/-- At the horizon the event is a crossing now or coverage of a recorded view. -/
theorem unionProbability_zero (parse : Y → View) (τ : ℝ) (S : Finset View) (d : Disclosures) :
    unionProbability parse τ S 0 d =
      if τ ≤ meanCandidatePotential parse 0 d ∨ ∃ v ∈ S, Covered d v then 1 else 0 := by
  rw [unionProbability]

open Classical in
/-- Before the horizon the event is a crossing now, or the event after one more disclosure. -/
theorem unionProbability_succ (parse : Y → View) (τ : ℝ) (S : Finset View) (n : ℕ)
    (d : Disclosures) :
    unionProbability parse τ S (n + 1) d =
      if τ ≤ meanCandidatePotential parse (n + 1) d then 1 else
        𝔼 y, unionProbability parse τ S n (disclose d (parse y)) := by
  rw [unionProbability]

/-- An empty eligible database leaves exactly the threshold-crossing event. -/
theorem unionProbability_empty (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures) :
    unionProbability parse τ ∅ n d = ledgerCrossingProbability parse τ n d := by
  induction n generalizing d with
  | zero => simp [unionProbability, ledgerCrossingProbability]
  | succ n ih => simp [unionProbability, ledgerCrossingProbability, ih]

variable [Nonempty Y]

theorem unionProbability_mem_Icc (parse : Y → View) (τ : ℝ) (S : Finset View) (n : ℕ)
    (d : Disclosures) : unionProbability parse τ S n d ∈ Set.Icc 0 1 := by
  induction n generalizing d with
  | zero => rw [unionProbability]; split <;> simp
  | succ n ih =>
    rw [unionProbability]
    split
    · simp
    · exact ⟨Finset.expect_nonneg (fun y _ => (ih (disclose d (parse y))).1),
        Finset.expect_le Finset.univ_nonempty (fun y _ => (ih (disclose d (parse y))).2)⟩

/-- A covered eligible view makes the joint event certain even when the program stops with
unused signing budget, since all remaining disclosures preserve coverage. -/
theorem unionProbability_of_covered (parse : Y → View) (τ : ℝ) (S : Finset View) {v : View}
    (hv : v ∈ S) (n : ℕ) (d : Disclosures) (hc : Covered d v) :
    unionProbability parse τ S n d = 1 := by
  induction n generalizing d with
  | zero => simp [unionProbability, show ∃ w ∈ S, Covered d w from ⟨v, hv, hc⟩]
  | succ n ih =>
    simp only [unionProbability]
    split
    · rfl
    · simp only [ih _ (covered_disclose _ hc), Fintype.expect_const]

/-- A covered eligible view has terminal score one even when the program stops with unused
signing budget, since all remaining disclosures preserve coverage. -/
theorem unionScore_of_covered (parse : Y → View) (τ : ℝ) (S : Finset View) {v : View}
    (hv : v ∈ S) (n : ℕ) (d : Disclosures) (hc : Covered d v) :
    coverageScore (unionProbability parse τ S n d) = 1 := by
  rw [unionProbability_of_covered parse τ S hv n d hc]
  norm_num [coverageScore]

/-- The marginal probability of inserting a view into the joint event is between zero
and its standalone completion probability, including at a crossed prefix. -/
theorem unionProbability_insert (parse : Y → View) (τ : ℝ) (S : Finset View) (v : View)
    (n : ℕ) (d : Disclosures) :
    unionProbability parse τ (insert v S) n d - unionProbability parse τ S n d ∈
      Set.Icc 0 (completionPotential parse v n d) := by
  classical
  induction n generalizing d with
  | zero =>
    simp only [unionProbability, completionPotential, disclosureAverage, coveredIndicator]
    simp only [Finset.exists_mem_insert]
    split_ifs <;> simp_all
    grind
  | succ n ih =>
    simp only [unionProbability]
    split_ifs with hit
    · simpa using (completionPotential_mem_Icc parse v (n + 1) d).1
    · rw [← Finset.expect_sub_distrib]
      exact ⟨Finset.expect_nonneg fun y _ => (ih (disclose d (parse y))).1,
        Finset.expect_le_expect fun y _ => (ih (disclose d (parse y))).2⟩

/-- Scoring the joint event with the `κ`-concave score preserves monotonicity and multiplies
the marginal probability bound for a single additional view by at most `1 + κ`. -/
theorem unionKappaScore_insert {κ : ℝ} (hκ : κ ∈ Set.Icc 0 1) (parse : Y → View) (τ : ℝ)
    (S : Finset View) (v : View) (n : ℕ) (d : Disclosures) :
    kappaScore κ (unionProbability parse τ (insert v S) n d) -
      kappaScore κ (unionProbability parse τ S n d) ∈
        Set.Icc 0 ((1 + κ) * completionPotential parse v n d) := by
  have hi := unionProbability_mem_Icc parse τ (insert v S) n d
  have hs := unionProbability_mem_Icc parse τ S n d
  have hm := unionProbability_insert parse τ S v n d
  rw [kappaScore_sub]
  have hf0 : 0 ≤ 1 + κ - κ * (unionProbability parse τ (insert v S) n d +
      unionProbability parse τ S n d) := by
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hi.2 hs.2) hκ.1, hκ.2]
  have hf1 : 1 + κ - κ * (unionProbability parse τ (insert v S) n d +
      unionProbability parse τ S n d) ≤ 1 + κ := by
    nlinarith [mul_nonneg hκ.1 (add_nonneg hi.1 hs.1)]
  exact ⟨mul_nonneg hm.1 hf0, (mul_le_mul hm.2 hf1 hf0
    (completionPotential_mem_Icc parse v n d).1).trans_eq (mul_comm _ _)⟩

/-- Scoring the joint event preserves monotonicity and doubles at most the marginal
probability bound for a single additional view. -/
theorem unionScore_insert (parse : Y → View) (τ : ℝ) (S : Finset View) (v : View)
    (n : ℕ) (d : Disclosures) :
    coverageScore (unionProbability parse τ (insert v S) n d) -
      coverageScore (unionProbability parse τ S n d) ∈
        Set.Icc 0 (2 * completionPotential parse v n d) := by
  simpa only [kappaScore_one_left, one_add_one_eq_two] using
    unionKappaScore_insert ⟨zero_le_one, le_rfl⟩ parse τ S v n d

variable {X : Type} [DecidableEq X]

/-- On an honest read the outgoing eligible set excludes the signing address for every
recompressed content. The `κ`-score before the read may also count a candidate at that address.
The occupied mass is charged once for the entire union, at the reserve `kappaReserve κ`. -/
theorem unionKappaScore_sign_read_le [DecidableEq Y] {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1)
    (parse : Y → View) (τ : ℝ) (n : ℕ)
    (d : Disclosures) (eligible : Finset X) (D : Database X Y) (a : X)
    (fallback : Y) (ψ : Option Y → ℂ) :
    ∑ y, kappaScore κ (unionProbability parse τ (eligibleViews parse (eligible.erase a) D)
        n (disclose d (parse y))) * readMass fallback {y} ψ ≤
      (∑ u, kappaScore κ (unionProbability parse τ
        (eligibleViews parse eligible (Function.update D a u)) (n + 1) d) * ‖ψ u‖ ^ 2) +
        kappaReserve κ * ∑ y, ‖ψ (some y)‖ ^ 2 := by
  classical
  have hκ' : κ ∈ Set.Icc 0 1 := ⟨hκ.1.le, hκ.2⟩
  let S := eligibleViews parse (eligible.erase a) D
  let w (y : Y) := unionProbability parse τ S n (disclose d (parse y))
  have mean : kappaScore κ (𝔼 y, w y) ≤
      kappaScore κ (unionProbability parse τ S (n + 1) d) := by
    rw [unionProbability]
    split_ifs
    · have h : (𝔼 y, w y) ∈ Set.Icc 0 1 :=
        ⟨Finset.expect_nonneg fun y _ => (unionProbability_mem_Icc ..).1,
         Finset.expect_le Finset.univ_nonempty fun y _ => (unionProbability_mem_Icc ..).2⟩
      exact (kappaScore_mem_Icc hκ' h).2.trans_eq (kappaScore_one_right κ).symm
    · exact le_rfl
  refine (kappaScore_read_le hκ fallback w (fun _ => unionProbability_mem_Icc ..) ψ).trans
    (add_le_add ?_ le_rfl)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  apply mul_le_mul_of_nonneg_right (mean.trans ?_) (sq_nonneg _)
  rw [eligibleViews_update]
  by_cases ha : a ∈ eligible
  · cases u with
    | none => simp [ha, S]
    | some y =>
      simpa [ha, S] using
        (sub_nonneg.mp (unionKappaScore_insert hκ' parse τ S (parse y) (n + 1) d).1)
  · simp [ha, S]

/-- On an honest read the outgoing eligible set excludes the signing address for every
recompressed content. The score before the read may also count a candidate at that address.
The occupied mass is charged once for the entire union. -/
theorem unionScore_sign_read_le [DecidableEq Y] (parse : Y → View) (τ : ℝ) (n : ℕ)
    (d : Disclosures) (eligible : Finset X) (D : Database X Y) (a : X)
    (fallback : Y) (ψ : Option Y → ℂ) :
    ∑ y, coverageScore (unionProbability parse τ (eligibleViews parse (eligible.erase a) D)
        n (disclose d (parse y))) * readMass fallback {y} ψ ≤
      (∑ u, coverageScore (unionProbability parse τ
        (eligibleViews parse eligible (Function.update D a u)) (n + 1) d) * ‖ψ u‖ ^ 2) +
        5 * ∑ y, ‖ψ (some y)‖ ^ 2 := by
  simpa only [kappaScore_one_left, kappaReserve_one] using
    unionKappaScore_sign_read_le ⟨one_pos, le_rfl⟩ parse τ n d eligible D a fallback ψ

private theorem sqrt_add_common_le {b p s c : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hc : 0 ≤ c) (h : √p ≤ √s + c) : √(b + p) ≤ √(b + s) + c := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg p) h 2
  have hcross := mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (show s ≤ b + s by linarith)) hc
  nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hs, Real.sq_sqrt (add_nonneg hb hs)]

section Query

variable [DecidableEq Y] [AddCommGroup Y]

omit [Nonempty Y] in
/-- A phase query preserves the constant part of a score. Only the mean score increment
on filled rows enters the query charge. -/
private theorem phase_score_le (χ : AddChar Y ℂ) (f : Option Y → ℝ) (ψ : Option Y → ℂ)
    (hb : 0 ≤ f none) (hf : ∀ y, f none ≤ f (some y)) :
    √(∑ u, f u * ‖(phaseCell Y χ *ᵥ ψ) u‖ ^ 2) ≤ √(∑ u, f u * ‖ψ u‖ ^ 2) +
      √(6 * (𝔼 y, (f (some y) - f none)) * ∑ u, ‖ψ u‖ ^ 2) := by
  let w (y : Y) := f (some y) - f none
  have hw y : 0 ≤ w y := sub_nonneg.mpr (hf y)
  have split (φ : Option Y → ℂ) : ∑ u, f u * ‖φ u‖ ^ 2 =
      f none * (∑ u, ‖φ u‖ ^ 2) + ∑ y, w y * ‖φ (some y)‖ ^ 2 := by
    simp only [Fintype.sum_option, w, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [split, split]
  have mass := sum_norm_mulVec_sq_eq_of_conjTranspose_mul_self
    (conjTranspose_phaseCell_mul_self χ) ψ
  apply le_trans (Real.sqrt_le_sqrt (add_le_add
    (mul_le_mul_of_nonneg_left mass.le hb) le_rfl))
  exact sqrt_add_common_le (mul_nonneg hb (by positivity))
    (Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (sq_nonneg _))
    (Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (sq_nonneg _))
    (Real.sqrt_nonneg _) (phaseCell_weighted_le χ w hw ψ)

/-- A coherent query at one cell charges `6 (1 + κ)` times the current ledger mean for the
`κ`-concave score, for any threshold. -/
theorem unionKappaScore_query_mean_le {κ : ℝ} (hκ : κ ∈ Set.Icc 0 1) (parse : Y → View)
    (τ : ℝ) (n : ℕ) (d : Disclosures)
    (eligible : Finset X) (D : Database X Y) (a : X) (χ : AddChar Y ℂ) (ψ : Option Y → ℂ) :
    let f (u : Option Y) := kappaScore κ (unionProbability parse τ
      (eligibleViews parse eligible (Function.update D a u)) n d)
    √(∑ u, f u * ‖(phaseCell Y χ *ᵥ ψ) u‖ ^ 2) ≤ √(∑ u, f u * ‖ψ u‖ ^ 2) +
      √(6 * (1 + κ) * meanCandidatePotential parse n d * ∑ u, ‖ψ u‖ ^ 2) := by
  classical
  intro f
  have hb : 0 ≤ f none := (kappaScore_mem_Icc hκ (unionProbability_mem_Icc ..)).1
  have marginal (y : Y) : f (some y) - f none ∈ Set.Icc 0
      ((1 + κ) * completionPotential parse (parse y) n d) := by
    dsimp only [f]
    rw [eligibleViews_update, eligibleViews_update]
    by_cases ha : a ∈ eligible
    · simpa [ha] using unionKappaScore_insert hκ parse τ
        (eligibleViews parse (eligible.erase a) D) (parse y) n d
    · simp [ha, mul_nonneg (by linarith [hκ.1] : (0 : ℝ) ≤ 1 + κ)
        (completionPotential_mem_Icc parse (parse y) n d).1]
  have hm : (𝔼 y, (f (some y) - f none)) ≤ (1 + κ) * meanCandidatePotential parse n d := by
    rw [meanCandidatePotential, Finset.mul_expect]
    exact Finset.expect_le_expect fun y _ => (marginal y).2
  apply (phase_score_le χ f ψ hb (fun y => sub_nonneg.mp (marginal y).1)).trans
  apply add_le_add le_rfl (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right _ (by positivity)))
  linarith

/-- A coherent query at one cell charges the current ledger mean for any threshold. -/
theorem unionScore_query_mean_le (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures)
    (eligible : Finset X) (D : Database X Y) (a : X) (χ : AddChar Y ℂ) (ψ : Option Y → ℂ) :
    let f (u : Option Y) := coverageScore (unionProbability parse τ
      (eligibleViews parse eligible (Function.update D a u)) n d)
    √(∑ u, f u * ‖(phaseCell Y χ *ᵥ ψ) u‖ ^ 2) ≤ √(∑ u, f u * ‖ψ u‖ ^ 2) +
      √(12 * meanCandidatePotential parse n d * ∑ u, ‖ψ u‖ ^ 2) := by
  have h := unionKappaScore_query_mean_le ⟨zero_le_one, le_rfl⟩ parse τ n d eligible D a χ ψ
  norm_num only [kappaScore_one_left] at h
  exact h

end Query

end SLHDSA.SHAKE128s.AdaptiveFors
