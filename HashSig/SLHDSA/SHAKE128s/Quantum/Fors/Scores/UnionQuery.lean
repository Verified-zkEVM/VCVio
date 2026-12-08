/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Union
public import VCVio.Quantum.Oracle.Compressed.CollisionBlocks

/-!
# The joint score under a coherent compressed-oracle call

Reindexing by address, response character and all other cells lifts the one-cell bound
to a superposition of addresses. The response Fourier transform preserves every
database-diagonal weight. A block at an address outside the eligible set changes no scored cell,
so the charge falls on the eligible input rows only
(`unionKappaScore_compressedOracle_eligible_le`).
-/

public section

open Quantum Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace SLHDSA.SHAKE128s.AdaptiveFors

open ForsCoverage
variable {X Y : Type} [Fintype Y]

private theorem sqrt_sum_le {ι : Type} [Fintype ι] (p s t : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i)
    (h : ∀ i, √(p i) ≤ √(s i) + √(t i)) :
    √(∑ i, p i) ≤ √(∑ i, s i) + √(∑ i, t i) := by
  have hh (i) : p i ≤ s i + 2 * (√(s i) * √(t i)) + t i := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h i) 2
    nlinarith [Real.sq_sqrt (hp i), Real.sq_sqrt (hs i), Real.sq_sqrt (ht i)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hcross := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => √(s i)) (fun i => √(t i))
  simp only [Real.sq_sqrt (hs _), Real.sq_sqrt (ht _)] at hcross
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) fun i _ => hs i),
    Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) fun i _ => ht i)]

/-- The joint database score for any fixed ledger and eligibility mask. -/
noncomputable def databaseScore (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures)
    (eligible : Finset X) (D : Database X Y) : ℝ :=
  coverageScore (unionProbability parse τ (eligibleViews parse eligible D) n d)

/-- The joint database score under the `κ`-concave score, for any fixed ledger and
eligibility mask. -/
noncomputable def kappaDatabaseScore (κ : ℝ) (parse : Y → View) (τ : ℝ) (n : ℕ)
    (d : Disclosures) (eligible : Finset X) (D : Database X Y) : ℝ :=
  kappaScore κ (unionProbability parse τ (eligibleViews parse eligible D) n d)

/-- The joint `κ`-score is the `κ`-score of the joint event probability. -/
theorem kappaDatabaseScore_eq_kappaScore (κ : ℝ) (parse : Y → View) (τ : ℝ) (n : ℕ)
    (d : Disclosures) (eligible : Finset X) (D : Database X Y) :
    kappaDatabaseScore κ parse τ n d eligible D =
      kappaScore κ (unionProbability parse τ (eligibleViews parse eligible D) n d) := by
  rw [kappaDatabaseScore]

/-- At `κ = 1` the family reproduces `databaseScore` on every database. -/
theorem kappaDatabaseScore_one_apply (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures)
    (eligible : Finset X) (D : Database X Y) :
    kappaDatabaseScore 1 parse τ n d eligible D = databaseScore parse τ n d eligible D :=
  kappaScore_one_left _

/-- At `κ = 1` the family reproduces `databaseScore`. -/
theorem kappaDatabaseScore_one (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures)
    (eligible : Finset X) :
    kappaDatabaseScore 1 parse τ n d eligible = databaseScore parse τ n d eligible :=
  funext (kappaDatabaseScore_one_apply parse τ n d eligible)

section

variable [AddCommGroup Y]

/-- For `κ ∈ [0, 1]` the joint `κ`-score is a probability-valued weight. -/
theorem kappaDatabaseScore_mem_Icc {κ : ℝ} (hκ : κ ∈ Set.Icc 0 1) (parse : Y → View) (τ : ℝ)
    (n : ℕ) (d : Disclosures) (eligible : Finset X) (D : Database X Y) :
    kappaDatabaseScore κ parse τ n d eligible D ∈ Set.Icc 0 1 :=
  kappaScore_mem_Icc hκ (unionProbability_mem_Icc ..)

private theorem kappaRate_nonneg {κ : ℝ} (hκ : κ ∈ Set.Icc 0 1) (parse : Y → View) (n : ℕ)
    (d : Disclosures) : 0 ≤ 6 * (1 + κ) * meanCandidatePotential parse n d :=
  mul_nonneg (mul_nonneg (by norm_num) (by linarith [hκ.1]))
    (Finset.expect_nonneg fun y _ => (completionPotential_mem_Icc parse (parse y) n d).1)

end

/-- The joint `κ`-score is unchanged by a write to a cell outside the eligible set. -/
theorem kappaDatabaseScore_update_of_notMem [DecidableEq X] (κ : ℝ) (parse : Y → View) (τ : ℝ)
    (n : ℕ) (d : Disclosures) {eligible : Finset X} (D : Database X Y) {a : X} (ha : a ∉ eligible)
    (u : Option Y) :
    kappaDatabaseScore κ parse τ n d eligible (Function.update D a u) =
      kappaDatabaseScore κ parse τ n d eligible D := by
  rw [kappaDatabaseScore, kappaDatabaseScore, eligibleViews_congr parse eligible fun x hx =>
    Function.update_of_ne (ne_of_mem_of_not_mem hx ha) u D]

variable [Fintype X] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

private abbrev Context (X Y : Type) [AddCommGroup Y] := CellContext X (AddChar Y ℂ) Y

private theorem phase_fibre (ψ : (X × AddChar Y ℂ) × Database X Y → ℂ)
    (c : Context X Y) (u : Option Y) :
    (phaseOracle X Y *ᵥ ψ) (phaseCellSplit.symm (u, c)) =
      (phaseCell Y c.1.2 *ᵥ (fun v => ψ (phaseCellSplit.symm (v, c)))) u := by
  classical
  rw [phaseOracle_eq_cellBlocks, submatrix_mulVec_equiv]
  simp [Function.comp_apply, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]

private theorem sqrt_mul_sum_ite_le_sum {J : Type} [Fintype J] (p : J → Prop) [DecidablePred p]
    {rate : ℝ} (hrate : 0 ≤ rate) (f : J → ℂ) :
    √(rate * ∑ j, if p j then ‖f j‖ ^ 2 else 0) ≤ √(rate * ∑ j, ‖f j‖ ^ 2) :=
  Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ => by split_ifs; exacts [le_rfl, by positivity]) hrate)

/-- A coherent phase query charges `6 (1 + κ)` times the actual ledger mean for the joint
`κ`-score, on the mass of its address blocks at eligible addresses only. A block at an
ineligible address changes no cell that the score reads, so it is charged nothing. -/
theorem unionKappaScore_phaseOracle_eligible_le {κ : ℝ} (hκ : κ ∈ Set.Icc 0 1)
    (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures) (eligible : Finset X)
    (ψ : (X × AddChar Y ℂ) × Database X Y → ℂ) :
    let score := kappaDatabaseScore κ parse τ n d eligible
    √(∑ j, score j.2 * ‖(phaseOracle X Y *ᵥ ψ) j‖ ^ 2) ≤
      √(∑ j, score j.2 * ‖ψ j‖ ^ 2) +
      √(6 * (1 + κ) * meanCandidatePotential parse n d *
        ∑ j, if j.1.1 ∈ eligible then ‖ψ j‖ ^ 2 else 0) := by
  classical
  intro score
  let e := phaseCellSplit (X := X) (Q := AddChar Y ℂ) (Y := Y)
  let weighted (c : Context X Y) (φ : (X × AddChar Y ℂ) × Database X Y → ℂ) :=
    ∑ u, score (e.symm (u, c)).2 * ‖φ (e.symm (u, c))‖ ^ 2
  let mass (c : Context X Y) :=
    ∑ u, if (e.symm (u, c)).1.1 ∈ eligible then ‖ψ (e.symm (u, c))‖ ^ 2 else 0
  have sumScore (φ) : (∑ c, weighted c φ) = ∑ j, score j.2 * ‖φ j‖ ^ 2 := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
  have sumMass : (∑ c, mass c) = ∑ j, if j.1.1 ∈ eligible then ‖ψ j‖ ^ 2 else 0 := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
  have hn (c φ) : 0 ≤ weighted c φ := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (kappaDatabaseScore_mem_Icc hκ ..).1 (sq_nonneg _)
  have hrate := kappaRate_nonneg hκ parse n d
  have hlocal (c : Context X Y) : √(weighted c (phaseOracle X Y *ᵥ ψ)) ≤
      √(weighted c ψ) + √(6 * (1 + κ) * meanCandidatePotential parse n d * mass c) := by
    let φ (u : Option Y) := ψ (phaseCellSplit.symm (u, c))
    by_cases hc : c.1.1 ∈ eligible
    · have h := unionKappaScore_query_mean_le hκ parse τ n d eligible c.emptyDatabase c.1.1 c.1.2 φ
      have hmass : mass c = ∑ u, ‖φ u‖ ^ 2 := Finset.sum_congr rfl fun _ _ =>
        ite_eq_left_iff.mpr fun h => absurd hc h
      dsimp only [weighted, e]
      rw [hmass]
      simp_rw [phase_fibre]
      simpa only [phaseCellSplit_symm_eq_update, score,
        kappaDatabaseScore, φ] using h
    · have hmass : mass c = 0 := Finset.sum_eq_zero fun _ _ =>
        ite_eq_right_iff.mpr fun h => absurd h hc
      have hconst (u : Option Y) : score (Function.update c.emptyDatabase c.1.1 u) =
          score c.emptyDatabase := kappaDatabaseScore_update_of_notMem κ parse τ n d _ hc u
      have hs : 0 ≤ score c.emptyDatabase := (kappaDatabaseScore_mem_Icc hκ ..).1
      have hnorm := sum_norm_mulVec_sq_le (phaseCell Y c.1.2) φ
      simp only [φ, phaseCellSplit_symm_eq_update] at hnorm
      have hop : ‖phaseCell Y c.1.2‖ ^ 2 ≤ 1 := by
        have := l2_opNorm_le_one_of_conjTranspose_mul_self (conjTranspose_phaseCell_mul_self c.1.2)
        nlinarith [norm_nonneg (phaseCell Y c.1.2)]
      rw [hmass, mul_zero, Real.sqrt_zero, add_zero]
      refine Real.sqrt_le_sqrt ?_
      dsimp only [weighted, e]
      simp_rw [phase_fibre, phaseCellSplit_symm_eq_update, hconst, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hnorm.trans (mul_le_of_le_one_left (by positivity) hop))
        hs
  have h := sqrt_sum_le (fun c => weighted c (phaseOracle X Y *ᵥ ψ)) (fun c => weighted c ψ)
    (fun c => 6 * (1 + κ) * meanCandidatePotential parse n d * mass c) (fun c => hn c _)
    (fun c => hn c ψ)
    (fun c => mul_nonneg hrate (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
    hlocal
  simpa only [sumScore, ← Finset.mul_sum, sumMass] using h

/-- A coherent phase query charges `6 (1 + κ)` times the actual ledger mean across all its
address blocks for the joint `κ`-score. -/
theorem unionKappaScore_phaseOracle_mean_le {κ : ℝ} (hκ : κ ∈ Set.Icc 0 1) (parse : Y → View)
    (τ : ℝ) (n : ℕ) (d : Disclosures) (eligible : Finset X)
    (ψ : (X × AddChar Y ℂ) × Database X Y → ℂ) :
    let score := kappaDatabaseScore κ parse τ n d eligible
    √(∑ j, score j.2 * ‖(phaseOracle X Y *ᵥ ψ) j‖ ^ 2) ≤
      √(∑ j, score j.2 * ‖ψ j‖ ^ 2) +
      √(6 * (1 + κ) * meanCandidatePotential parse n d * ∑ j, ‖ψ j‖ ^ 2) := by
  exact (unionKappaScore_phaseOracle_eligible_le hκ parse τ n d eligible ψ).trans
    (add_le_add le_rfl (sqrt_mul_sum_ite_le_sum _ (kappaRate_nonneg hκ parse n d) ψ))

/-- A coherent phase query charges the actual ledger mean across all its address blocks. -/
theorem unionScore_phaseOracle_mean_le (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures)
    (eligible : Finset X)
    (ψ : (X × AddChar Y ℂ) × Database X Y → ℂ) :
    let score := databaseScore parse τ n d eligible
    √(∑ j, score j.2 * ‖(phaseOracle X Y *ᵥ ψ) j‖ ^ 2) ≤
      √(∑ j, score j.2 * ‖ψ j‖ ^ 2) +
      √(12 * meanCandidatePotential parse n d * ∑ j, ‖ψ j‖ ^ 2) := by
  have h := unionKappaScore_phaseOracle_mean_le ⟨zero_le_one, le_rfl⟩ parse τ n d eligible ψ
  rw [kappaDatabaseScore_one, show (6 : ℝ) * (1 + 1) = 12 by norm_num] at h
  exact h

private theorem fourier_cellScore (f : X → Database X Y → ℝ) (hf : ∀ x D, 0 ≤ f x D)
    (ψ : (X × Y) × Database X Y → ℂ) :
    ∑ j, f j.1.1 j.2 * ‖(queryFourier X Y *ᵥ ψ) j‖ ^ 2 = ∑ j, f j.1.1 j.2 * ‖ψ j‖ ^ 2 := by
  let v (j : (X × Y) × Database X Y) := (√(f j.1.1 j.2) : ℂ) * ψ j
  have scale (j : (X × AddChar Y ℂ) × Database X Y) :
      (queryFourier X Y *ᵥ v) j = (√(f j.1.1 j.2) : ℂ) * (queryFourier X Y *ᵥ ψ) j := by
    rw [mulVec, dotProduct, mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    rintro ⟨⟨x, y⟩, D⟩ _
    rcases j with ⟨⟨x', χ⟩, D'⟩
    rw [queryFourier_apply]
    split_ifs with h
    · rw [h.1, h.2]; dsimp [v]; ring
    · simp
  have h := sum_norm_mulVec_sq_eq_of_conjTranspose_mul_self
    (conjTranspose_queryFourier_mul X Y) v
  simpa only [scale, v, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hf _ _)] using h

private theorem fourier_score (f : Database X Y → ℝ) (hf : ∀ D, 0 ≤ f D)
    (ψ : (X × Y) × Database X Y → ℂ) :
    ∑ j, f j.2 * ‖(queryFourier X Y *ᵥ ψ) j‖ ^ 2 = ∑ j, f j.2 * ‖ψ j‖ ^ 2 :=
  fourier_cellScore (fun _ D => f D) (fun _ D => hf D) ψ

/-- A direct compressed query charges `6 (1 + κ)` times the ledger mean for the joint
`κ`-score, on the mass of its eligible input rows only. The query keeps its input address, and
the score reads only eligible cells, so rows at ineligible addresses are charged nothing. -/
theorem unionKappaScore_compressedOracle_eligible_le {κ : ℝ} (hκ : κ ∈ Set.Icc 0 1)
    (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures) (eligible : Finset X)
    (ψ : (X × Y) × Database X Y → ℂ) :
    let score := kappaDatabaseScore κ parse τ n d eligible
    √(∑ j, score j.2 * ‖(compressedOracle X Y *ᵥ ψ) j‖ ^ 2) ≤
      √(∑ j, score j.2 * ‖ψ j‖ ^ 2) +
      √(6 * (1 + κ) * meanCandidatePotential parse n d *
        ∑ j, if j.1.1 ∈ eligible then ‖ψ j‖ ^ 2 else 0) := by
  intro score
  have hf (D) : 0 ≤ score D := (kappaDatabaseScore_mem_Icc hκ ..).1
  have h := unionKappaScore_phaseOracle_eligible_le hκ parse τ n d eligible
    (queryFourier X Y *ᵥ ψ)
  have commute : phaseOracle X Y *ᵥ (queryFourier X Y *ᵥ ψ) =
      queryFourier X Y *ᵥ (compressedOracle X Y *ᵥ ψ) := by
    simp [phaseOracle, mulVec_mulVec, Matrix.mul_assoc, conjTranspose_queryFourier_mul]
  have mass := fourier_cellScore (fun x (_ : Database X Y) => if x ∈ eligible then (1 : ℝ) else 0)
    (fun _ _ => by split_ifs <;> norm_num) ψ
  simp only [ite_mul, one_mul, zero_mul] at mass
  simpa only [commute, score, fourier_score (kappaDatabaseScore κ parse τ n d eligible) hf,
    mass] using h

/-- A direct compressed query charges `6 (1 + κ)` times the ledger mean times the incoming
mass for the joint `κ`-score,
including the correlation of the raw address, response and database. -/
theorem unionKappaScore_compressedOracle_mean_le {κ : ℝ} (hκ : κ ∈ Set.Icc 0 1)
    (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures)
    (eligible : Finset X)
    (ψ : (X × Y) × Database X Y → ℂ) :
    let score := kappaDatabaseScore κ parse τ n d eligible
    √(∑ j, score j.2 * ‖(compressedOracle X Y *ᵥ ψ) j‖ ^ 2) ≤
      √(∑ j, score j.2 * ‖ψ j‖ ^ 2) +
      √(6 * (1 + κ) * meanCandidatePotential parse n d * ∑ j, ‖ψ j‖ ^ 2) := by
  exact (unionKappaScore_compressedOracle_eligible_le hκ parse τ n d eligible ψ).trans
    (add_le_add le_rfl (sqrt_mul_sum_ite_le_sum _ (kappaRate_nonneg hκ parse n d) ψ))

/-- A direct compressed query charges the ledger mean times the incoming mass,
including the correlation of the raw address, response and database. -/
theorem unionScore_compressedOracle_mean_le (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures)
    (eligible : Finset X)
    (ψ : (X × Y) × Database X Y → ℂ) :
    let score := databaseScore parse τ n d eligible
    √(∑ j, score j.2 * ‖(compressedOracle X Y *ᵥ ψ) j‖ ^ 2) ≤
      √(∑ j, score j.2 * ‖ψ j‖ ^ 2) +
      √(12 * meanCandidatePotential parse n d * ∑ j, ‖ψ j‖ ^ 2) := by
  have h := unionKappaScore_compressedOracle_mean_le ⟨zero_le_one, le_rfl⟩ parse τ n d eligible ψ
  rw [kappaDatabaseScore_one, show (6 : ℝ) * (1 + 1) = 12 by norm_num] at h
  exact h

end SLHDSA.SHAKE128s.AdaptiveFors
