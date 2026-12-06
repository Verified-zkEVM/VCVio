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
database-diagonal weight.
-/

public section

open Quantum Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace SLHDSA.SHAKE128s.AdaptiveFors

open ForsCoverage
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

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

private abbrev Context (X Y : Type) [AddCommGroup Y] := CellContext X (AddChar Y ℂ) Y

private theorem phase_fibre (ψ : (X × AddChar Y ℂ) × Database X Y → ℂ)
    (c : Context X Y) (u : Option Y) :
    (phaseOracle X Y *ᵥ ψ) (phaseCellSplit.symm (u, c)) =
      (phaseCell Y c.1.2 *ᵥ (fun v => ψ (phaseCellSplit.symm (v, c)))) u := by
  classical
  rw [phaseOracle_eq_cellBlocks, submatrix_mulVec_equiv]
  simp [Function.comp_apply, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]

/-- The joint database score for any fixed ledger and eligibility mask. -/
noncomputable def databaseScore (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures)
    (eligible : Finset X) (D : Database X Y) : ℝ :=
  coverageScore (unionProbability parse τ (eligibleViews parse eligible D) n d)

/-- The joint database score under the `κ`-concave score, for any fixed ledger and
eligibility mask. -/
noncomputable def kappaDatabaseScore (κ : ℝ) (parse : Y → View) (τ : ℝ) (n : ℕ)
    (d : Disclosures) (eligible : Finset X) (D : Database X Y) : ℝ :=
  kappaScore κ (unionProbability parse τ (eligibleViews parse eligible D) n d)

omit [Fintype X] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y] in
/-- At `κ = 1` the family reproduces `databaseScore` on every database. -/
theorem kappaDatabaseScore_one_apply (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures)
    (eligible : Finset X) (D : Database X Y) :
    kappaDatabaseScore 1 parse τ n d eligible D = databaseScore parse τ n d eligible D :=
  kappaScore_one_left _

omit [Fintype X] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y] in
/-- At `κ = 1` the family reproduces `databaseScore`. -/
theorem kappaDatabaseScore_one (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures)
    (eligible : Finset X) :
    kappaDatabaseScore 1 parse τ n d eligible = databaseScore parse τ n d eligible :=
  funext (kappaDatabaseScore_one_apply parse τ n d eligible)

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
/-- For `κ ∈ [0, 1]` the joint `κ`-score is a probability-valued weight. -/
theorem kappaDatabaseScore_mem_Icc {κ : ℝ} (hκ : κ ∈ Set.Icc 0 1) (parse : Y → View) (τ : ℝ)
    (n : ℕ) (d : Disclosures) (eligible : Finset X) (D : Database X Y) :
    kappaDatabaseScore κ parse τ n d eligible D ∈ Set.Icc 0 1 :=
  kappaScore_mem_Icc hκ (unionProbability_mem_Icc ..)

/-- A coherent phase query charges `6 (1 + κ)` times the actual ledger mean across all its
address blocks for the joint `κ`-score. -/
theorem unionKappaScore_phaseOracle_mean_le {κ : ℝ} (hκ : κ ∈ Set.Icc 0 1) (parse : Y → View)
    (τ : ℝ) (n : ℕ) (d : Disclosures) (eligible : Finset X)
    (ψ : (X × AddChar Y ℂ) × Database X Y → ℂ) :
    let score := kappaDatabaseScore κ parse τ n d eligible
    √(∑ j, score j.2 * ‖(phaseOracle X Y *ᵥ ψ) j‖ ^ 2) ≤
      √(∑ j, score j.2 * ‖ψ j‖ ^ 2) +
      √(6 * (1 + κ) * meanCandidatePotential parse n d * ∑ j, ‖ψ j‖ ^ 2) := by
  classical
  intro score
  let e := phaseCellSplit (X := X) (Q := AddChar Y ℂ) (Y := Y)
  let weighted (c : Context X Y) (φ : (X × AddChar Y ℂ) × Database X Y → ℂ) :=
    ∑ u, score (e.symm (u, c)).2 * ‖φ (e.symm (u, c))‖ ^ 2
  let mass (c : Context X Y) := ∑ u, ‖ψ (e.symm (u, c))‖ ^ 2
  have sumScore (φ) : (∑ c, weighted c φ) = ∑ j, score j.2 * ‖φ j‖ ^ 2 := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
  have sumMass : (∑ c, mass c) = ∑ j, ‖ψ j‖ ^ 2 := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
  have hn (c φ) : 0 ≤ weighted c φ := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (kappaDatabaseScore_mem_Icc hκ ..).1 (sq_nonneg _)
  have hmean : 0 ≤ meanCandidatePotential parse n d := Finset.expect_nonneg
    (fun y _ => (completionPotential_mem_Icc parse (parse y) n d).1)
  have hlocal (c : Context X Y) : √(weighted c (phaseOracle X Y *ᵥ ψ)) ≤
      √(weighted c ψ) + √(6 * (1 + κ) * meanCandidatePotential parse n d * mass c) := by
    let φ (u : Option Y) := ψ (phaseCellSplit.symm (u, c))
    have h := unionKappaScore_query_mean_le hκ parse τ n d eligible c.emptyDatabase c.1.1 c.1.2 φ
    dsimp only [weighted, mass, e]
    simp_rw [phase_fibre]
    simpa only [phaseCellSplit_symm_eq_update, score,
      kappaDatabaseScore, φ] using h
  have h := sqrt_sum_le (fun c => weighted c (phaseOracle X Y *ᵥ ψ)) (fun c => weighted c ψ)
    (fun c => 6 * (1 + κ) * meanCandidatePotential parse n d * mass c) (fun c => hn c _)
    (fun c => hn c ψ)
    (fun c => mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith [hκ.1])) hmean)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    hlocal
  simpa only [sumScore, ← Finset.mul_sum, sumMass] using h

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

/-- On a live prefix the full phase oracle costs at most the square root of twelve times
the threshold times the incoming mass, independently of the address count. -/
theorem unionScore_phaseOracle_le (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures)
    (eligible : Finset X) (live : meanCandidatePotential parse n d < τ)
    (ψ : (X × AddChar Y ℂ) × Database X Y → ℂ) :
    let score := databaseScore parse τ n d eligible
    √(∑ j, score j.2 * ‖(phaseOracle X Y *ᵥ ψ) j‖ ^ 2) ≤
      √(∑ j, score j.2 * ‖ψ j‖ ^ 2) + √(12 * τ * ∑ j, ‖ψ j‖ ^ 2) := by
  exact (unionScore_phaseOracle_mean_le parse τ n d eligible ψ).trans
    (add_le_add le_rfl (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left live.le (by norm_num)) (by positivity))))

private theorem unitary_mass {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U : Matrix B A ℂ) (hu : Uᴴ * U = 1) (hu' : U * Uᴴ = 1) (v : A → ℂ) :
    ∑ i, ‖(U *ᵥ v) i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  have le {J K : Type} [Fintype J] [Fintype K] [DecidableEq J]
      (M : Matrix K J ℂ) (h : Mᴴ * M = 1) (z : J → ℂ) :
      ∑ i, ‖(M *ᵥ z) i‖ ^ 2 ≤ ∑ i, ‖z i‖ ^ 2 := by
    have hm := l2_opNorm_le_one_of_conjTranspose_mul_self h
    exact (sum_norm_mulVec_sq_le _ _).trans (mul_le_of_le_one_left (by positivity)
      (by nlinarith [norm_nonneg M]))
  refine le_antisymm (le U hu v) ?_
  simpa only [mulVec_mulVec, hu, one_mulVec] using le Uᴴ (by simpa using hu') (U *ᵥ v)

private theorem fourier_score (f : Database X Y → ℝ) (hf : ∀ D, 0 ≤ f D)
    (ψ : (X × Y) × Database X Y → ℂ) :
    ∑ j, f j.2 * ‖(queryFourier X Y *ᵥ ψ) j‖ ^ 2 = ∑ j, f j.2 * ‖ψ j‖ ^ 2 := by
  let v (j : (X × Y) × Database X Y) := (√(f j.2) : ℂ) * ψ j
  have scale (j : (X × AddChar Y ℂ) × Database X Y) :
      (queryFourier X Y *ᵥ v) j = (√(f j.2) : ℂ) * (queryFourier X Y *ᵥ ψ) j := by
    rw [mulVec, dotProduct, mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    rintro ⟨⟨x, y⟩, D⟩ _
    rcases j with ⟨⟨x', χ⟩, D'⟩
    rw [queryFourier_apply]
    split_ifs with h
    · rw [h.2]; dsimp [v]; ring
    · simp
  have h := unitary_mass (queryFourier X Y) (conjTranspose_queryFourier_mul X Y)
    (queryFourier_mul_conjTranspose X Y) v
  simpa only [scale, v, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hf _)] using h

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
  intro score
  have hf (D) : 0 ≤ score D := (kappaDatabaseScore_mem_Icc hκ ..).1
  have h := unionKappaScore_phaseOracle_mean_le hκ parse τ n d eligible (queryFourier X Y *ᵥ ψ)
  have commute : phaseOracle X Y *ᵥ (queryFourier X Y *ᵥ ψ) =
      queryFourier X Y *ᵥ (compressedOracle X Y *ᵥ ψ) := by
    simp [phaseOracle, mulVec_mulVec, Matrix.mul_assoc, conjTranspose_queryFourier_mul]
  simpa only [commute, score, fourier_score (kappaDatabaseScore κ parse τ n d eligible) hf,
    unitary_mass (queryFourier X Y)
    (conjTranspose_queryFourier_mul X Y) (queryFourier_mul_conjTranspose X Y)] using h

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

/-- A standard compressed XOR/addition query in arbitrary superposition obeys the same
threshold bound as its response-character blocks. The database weights retain their correlation
with the address and the response registers. -/
theorem unionScore_compressedOracle_le (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures)
    (eligible : Finset X) (live : meanCandidatePotential parse n d < τ)
    (ψ : (X × Y) × Database X Y → ℂ) :
    let score := databaseScore parse τ n d eligible
    √(∑ j, score j.2 * ‖(compressedOracle X Y *ᵥ ψ) j‖ ^ 2) ≤
      √(∑ j, score j.2 * ‖ψ j‖ ^ 2) + √(12 * τ * ∑ j, ‖ψ j‖ ^ 2) := by
  exact (unionScore_compressedOracle_mean_le parse τ n d eligible ψ).trans
    (add_le_add le_rfl (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left live.le (by norm_num)) (by positivity))))

/-- A coherent call with a spectator workspace and classical ledger labels. All live
branches use the same threshold and may have different disclosure histories and budgets. -/
theorem unionScore_query_workspace_le {E : Type} [Fintype E] (parse : Y → View)
    (τ : ℝ) (hτ : 0 ≤ τ) (n : E → ℕ) (d : E → Disclosures) (eligible : E → Finset X)
    (ψ : E → (X × Y) × Database X Y → ℂ)
    (live : ∀ e, ψ e ≠ 0 → meanCandidatePotential parse (n e) (d e) < τ) :
    let score (e : E) := databaseScore parse τ (n e) (d e) (eligible e)
    √(∑ e, ∑ j, score e j.2 * ‖(compressedOracle X Y *ᵥ ψ e) j‖ ^ 2) ≤
      √(∑ e, ∑ j, score e j.2 * ‖ψ e j‖ ^ 2) + √(12 * τ * ∑ e, ∑ j, ‖ψ e j‖ ^ 2) := by
  intro score
  let wt e (φ : (X × Y) × Database X Y → ℂ) := ∑ j, score e j.2 * ‖φ j‖ ^ 2
  have hn e φ : 0 ≤ wt e φ := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (coverageScore_mem_Icc (unionProbability_mem_Icc ..)).1 (sq_nonneg _)
  have localBound e : √(wt e (compressedOracle X Y *ᵥ ψ e)) ≤
      √(wt e (ψ e)) + √(12 * τ * ∑ j, ‖ψ e j‖ ^ 2) := by
    by_cases hz : ψ e = 0
    · simp [hz, wt]
    · exact unionScore_compressedOracle_le parse τ (n e) (d e) (eligible e) (live e hz) (ψ e)
  have h := sqrt_sum_le _ _ (fun e => 12 * τ * ∑ j, ‖ψ e j‖ ^ 2)
    (fun e => hn e _) (fun e => hn e _) (fun _ => by positivity) localBound
  simpa only [wt, ← Finset.mul_sum] using h

end SLHDSA.SHAKE128s.AdaptiveFors
