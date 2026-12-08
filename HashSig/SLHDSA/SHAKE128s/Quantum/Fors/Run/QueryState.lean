/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Occupancy
public import VCVio.Quantum.Comp.Potential
public import VCVio.Quantum.Comp.RowWeight
public import VCVio.Quantum.Oracle.Compressed.Equivalence
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Transport
public import VCVio.Quantum.Oracle.Overlay
public import VCVio.Quantum.Oracle.Compressed.TargetDatabase
import VCVio.Quantum.Foundations.TraceComparison
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.UnionQuery
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Occupancy
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Transport

/-!
# Coverage and occupancy of a mixed database state

Diagonal potentials measure coverage and occupancy of the database. The vector
bounds for a compressed query extend to mixed inputs and to the wire coverage
program’s direct port. The coverage charge scales with the incoming trace.

A query changes only the cell at its input address, so the occupancy of an address
mask is charged only the weight of the call on the query rows at masked addresses
(`QuantumRuntime.rowWeight`), which is at most the incoming trace. Occupancy is monotone in the
mask, so a mask that only shrinks over a run, such as the addresses not yet released,
telescopes with the charges of the masks in force at each call
(`occupancyPotential_le_of_shrinking`). The occupancy potential is the occupancy count weighted by
the diagonal of the state (`potential_occupancyFactor_eq`); it is additive over disjoint masks
(`potential_occupancyFactor_union`), vanishes on the empty database
(`occupancyFactor_mul_single_empty`) and commutes with the good projector of targets outside the
mask (`commute_goodProjector_occupancyFactor`).

The coverage score likewise reads only its eligible cells. A query is charged its weight on the
query rows at eligible addresses (`rpow_inv_two_kappaDatabaseScorePotential_queryStep_eligible_le`,
`rpow_inv_two_kappaDatabaseScorePotential_overlayCall_eligible_le`), and the score factor commutes
with the good projector of a target assignment with no target on the eligible cells
(`commute_goodProjector_kappaDatabaseScoreFactor`).
-/

public section

open Quantum Matrix
open scoped ENNReal Kronecker ComplexOrder

namespace SLHDSA.SHAKE128s.AdaptiveFors

open ForsCoverage

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The diagonal weight given by the joint coverage score at a fixed ledger. -/
@[expose]
noncomputable def databaseScoreFactor (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures)
    (eligible : Finset X) : Matrix (Database X Y) (Database X Y) ℂ :=
  diagonal fun db => (√(databaseScore parse τ n d eligible db) : ℂ)

/-- The diagonal weight given by the joint `κ`-score at a fixed ledger. -/
@[expose]
noncomputable def kappaDatabaseScoreFactor (κ : ℝ) (parse : Y → View) (τ : ℝ) (n : ℕ)
    (d : Disclosures) (eligible : Finset X) : Matrix (Database X Y) (Database X Y) ℂ :=
  diagonal fun db => (√(kappaDatabaseScore κ parse τ n d eligible db) : ℂ)

omit [DecidableEq X] in
/-- At `κ = 1` the factor is `databaseScoreFactor`. -/
theorem kappaDatabaseScoreFactor_one (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures)
    (eligible : Finset X) :
    kappaDatabaseScoreFactor 1 parse τ n d eligible = databaseScoreFactor parse τ n d eligible := by
  simp only [kappaDatabaseScoreFactor, databaseScoreFactor, kappaDatabaseScore_one_apply]

private theorem sum_norm_sq_diagonal_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    (weight : Database X Y → ℝ) (nonneg : ∀ db, 0 ≤ weight db)
    (v : I × Database X Y → ℂ) :
    (∑ j, ‖(((1 : Matrix I I ℂ) ⊗ₖ diagonal (fun db => (√(weight db) : ℂ))) *ᵥ v) j‖ ^ 2) =
      ∑ j, weight j.2 * ‖v j‖ ^ 2 := by
  classical
  let K := (1 : Matrix I I ℂ) ⊗ₖ diagonal (fun db => (√(weight db) : ℂ))
  have diagonal_K :
      K = diagonal fun j => (√(weight j.2) : ℂ) := by
    dsimp only [K]
    rw [← diagonal_one, diagonal_kronecker_diagonal]
    simp
  change (∑ j, ‖(K *ᵥ v) j‖ ^ 2) = _
  simp_rw [diagonal_K, mulVec_diagonal]
  exact Finset.sum_congr rfl fun j _ => by
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (nonneg j.2)]

private theorem sum_norm_sq_rowProjector_mulVec (p : X × Y → Prop) [DecidablePred p]
    (v : (X × Y) × Database X Y → ℂ) :
    (∑ j, ‖((QuantumRuntime.rowProjector p ⊗ₖ
      (1 : Matrix (Database X Y) (Database X Y) ℂ)) *ᵥ v) j‖ ^ 2) =
      ∑ j, if p j.1 then ‖v j‖ ^ 2 else 0 := by
  rw [QuantumRuntime.rowProjector, ← diagonal_one, diagonal_kronecker_diagonal]
  simp_rw [mulVec_diagonal]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-! ## Occupancy of an address mask -/

/-- A diagonal factor for the number of occupied database cells in an address mask. -/
@[expose]
noncomputable def occupancyFactor (mask : Finset X) : Matrix (Database X Y) (Database X Y) ℂ :=
  diagonal fun db => (√(occupiedCount mask db) : ℂ)

/-- The occupancy potential is the occupancy count weighted by the diagonal of the state. -/
theorem potential_occupancyFactor_eq (mask : Finset X) {A : Type} [Fintype A]
    (ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ) :
    QuantumRuntime.potential (occupancyFactor (Y := Y) mask) ρ =
      ENNReal.ofReal (∑ j, occupiedCount mask j.2 * (ρ j j).re) := by
  classical
  rw [QuantumRuntime.potential_eq, occupancyFactor, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one, diagonal_kronecker_diagonal]
  have nonneg (db : Database X Y) : 0 ≤ occupiedCount mask db :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  congr 1
  simp only [Matrix.trace, Complex.re_sum, diag_apply, diagonal_mul,
    Pi.star_apply, Complex.star_def, Complex.conj_ofReal, one_mul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (nonneg _), Complex.re_ofReal_mul]

/-- The recorded weights of the cells of a mask add up to the occupancy count of the mask
weighted by the diagonal of the state. -/
theorem sum_re_trace_labelProjector_eq (mask : Finset X) {A : Type} [Fintype A] [DecidableEq A]
    (ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ) :
    ∑ x ∈ mask, (((1 : Matrix A A ℂ) ⊗ₖ
        labelProjector (fun d : Database X Y ↦ (d x).isSome) true) * ρ).trace.re =
      ∑ j, occupiedCount mask j.2 * (ρ j j).re := by
  have hx (x : X) : (((1 : Matrix A A ℂ) ⊗ₖ
      labelProjector (fun d : Database X Y ↦ (d x).isSome) true) * ρ).trace.re =
        ∑ j : A × Database X Y, (if (j.2 x).isSome then 1 else 0) * (ρ j j).re := by
    rw [labelProjector, ← diagonal_one, diagonal_kronecker_diagonal]
    simp only [Matrix.trace, diag_apply, diagonal_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : (j.2 x).isSome <;> simp [h]
  simp_rw [hx, occupiedCount, Finset.sum_mul]
  exact Finset.sum_comm

/-- The recorded weights of the cells of a mask have a nonnegative sum on a positive
semidefinite state. -/
theorem sum_re_trace_labelProjector_nonneg (mask : Finset X) {A : Type} [Fintype A]
    [DecidableEq A] {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ} (hρ : ρ.PosSemidef) :
    0 ≤ ∑ x ∈ mask, (((1 : Matrix A A ℂ) ⊗ₖ
        labelProjector (fun d : Database X Y ↦ (d x).isSome) true) * ρ).trace.re := by
  rw [sum_re_trace_labelProjector_eq]
  exact Finset.sum_nonneg fun j _ => mul_nonneg
    (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    (Complex.nonneg_iff.mp (hρ.diag_nonneg (i := j))).1

/-- The occupancy potential of a mask is the recorded weight of its cells, summed over the
mask. -/
theorem potential_occupancyFactor_eq_sum (mask : Finset X) {A : Type} [Fintype A] [DecidableEq A]
    (ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ) :
    QuantumRuntime.potential (occupancyFactor (Y := Y) mask) ρ =
      ENNReal.ofReal (∑ x ∈ mask, (((1 : Matrix A A ℂ) ⊗ₖ
        labelProjector (fun d : Database X Y ↦ (d x).isSome) true) * ρ).trace.re) := by
  rw [potential_occupancyFactor_eq, sum_re_trace_labelProjector_eq]

/-- The occupancy factor kills the empty database. -/
theorem occupancyFactor_mul_single_empty (mask : Finset X) :
    occupancyFactor (Y := Y) mask * Matrix.single Database.empty Database.empty (1 : ℂ) = 0 := by
  ext D D'
  rw [occupancyFactor, diagonal_mul, Matrix.single_apply, Matrix.zero_apply]
  split_ifs with h
  · obtain ⟨rfl, -⟩ := h
    simp
  · rw [mul_zero]

/-- The good projector commutes with the occupancy factor of a mask of cells without a target. -/
theorem commute_goodProjector_occupancyFactor (T : X → Option (Finset Y)) (mask : Finset X)
    (hmask : ∀ x ∈ mask, T x = none) :
    Commute (goodProjector T) (occupancyFactor (Y := Y) mask) :=
  commute_goodProjector_diagonal T _ fun D D' h => by
    rw [occupiedCount_congr mask fun x hx => h x (hmask x hx)]

/-- The good projector commutes with the `κ`-score factor of an eligible set of cells without a
target: the score reads only the eligible cells. -/
theorem commute_goodProjector_kappaDatabaseScoreFactor (T : X → Option (Finset Y)) (κ : ℝ)
    (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures) (eligible : Finset X)
    (heligible : ∀ x ∈ eligible, T x = none) :
    Commute (goodProjector T) (kappaDatabaseScoreFactor κ parse τ n d eligible) :=
  commute_goodProjector_diagonal T _ fun D D' h => by
    rw [kappaDatabaseScore, kappaDatabaseScore,
      eligibleViews_congr parse eligible fun x hx => h x (heligible x hx)]

/-- The expected occupancy is additive over disjoint masks. -/
theorem potential_occupancyFactor_union {mask mask' : Finset X} (h : Disjoint mask mask')
    {A : Type} [Fintype A] {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ}
    (positive : ρ.PosSemidef) :
    QuantumRuntime.potential (occupancyFactor (Y := Y) (mask ∪ mask')) ρ =
      QuantumRuntime.potential (occupancyFactor (Y := Y) mask) ρ +
        QuantumRuntime.potential (occupancyFactor (Y := Y) mask') ρ := by
  have nonneg (s : Finset X) : 0 ≤ ∑ j, occupiedCount (Y := Y) s j.2 * (ρ j j).re :=
    Finset.sum_nonneg fun j _ => mul_nonneg
      (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      (Complex.nonneg_iff.mp (positive.diag_nonneg (i := j))).1
  rw [potential_occupancyFactor_eq, potential_occupancyFactor_eq, potential_occupancyFactor_eq,
    ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← Finset.sum_add_distrib]
  simp only [occupiedCount_union h, add_mul]

/-- Removing addresses from a mask does not increase the expected occupancy. -/
theorem occupancyPotential_mono {mask mask' : Finset X} (sub : mask' ⊆ mask)
    {A : Type} [Fintype A] {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ}
    (positive : ρ.PosSemidef) :
    QuantumRuntime.potential (occupancyFactor (Y := Y) mask') ρ ≤
      QuantumRuntime.potential (occupancyFactor (Y := Y) mask) ρ := by
  rw [potential_occupancyFactor_eq, potential_occupancyFactor_eq]
  refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun j _ => ?_)
  refine mul_le_mul_of_nonneg_right ?_ (Complex.nonneg_iff.mp (positive.diag_nonneg (i := j))).1
  exact Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by split_ifs <;> norm_num

/-- **Shrinking-mask occupancy.** Along a sequence of states whose address masks only
shrink, suppose that each step raises the occupancy of the mask in force during that
step by at most a charge. Then the occupancy of the current mask is at most the
initial occupancy plus the charges so far: addresses that leave the mask take their
occupancy with them at no cost. -/
theorem occupancyPotential_le_of_shrinking {S : ℕ → Type} [∀ t, Fintype (S t)]
    (mask : ℕ → Finset X) (shrink : ∀ t, mask (t + 1) ⊆ mask t)
    (ρ : ∀ t, Matrix (S t × Database X Y) (S t × Database X Y) ℂ)
    (positive : ∀ t, (ρ t).PosSemidef) (charge : ℕ → ℝ≥0∞)
    (step : ∀ t, QuantumRuntime.potential (occupancyFactor (Y := Y) (mask t)) (ρ (t + 1)) ≤
      QuantumRuntime.potential (occupancyFactor (Y := Y) (mask t)) (ρ t) + charge t)
    (n : ℕ) :
    QuantumRuntime.potential (occupancyFactor (Y := Y) (mask n)) (ρ n) ≤
      QuantumRuntime.potential (occupancyFactor (Y := Y) (mask 0)) (ρ 0) +
        ∑ t ∈ Finset.range n, charge t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    exact (occupancyPotential_mono (shrink n) (positive _)).trans
      ((step n).trans (add_le_add ih le_rfl))

variable [AddCommGroup Y]

/-- A mixed-state compressed query increases the root of the `κ`-coverage potential by
at most the root of `6 (1 + κ)` times the ledger mean times the incoming trace. -/
theorem rpow_inv_two_kappaDatabaseScorePotential_compressedQuery_le {κ : ℝ}
    (hκ : κ ∈ Set.Icc 0 1)
    (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures) (eligible : Finset X)
    {ρ : Matrix ((X × Y) × Database X Y) ((X × Y) × Database X Y) ℂ}
    (positive : ρ.PosSemidef) :
    let score := kappaDatabaseScoreFactor κ parse τ n d eligible
    (QuantumRuntime.potential score ((compressedQuery X Y).branch () ρ)) ^ (2⁻¹ : ℝ) ≤
      (QuantumRuntime.potential score ρ) ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal (6 * (1 + κ) * meanCandidatePotential parse n d * ρ.trace.re)) ^
          (2⁻¹ : ℝ) := by
  classical
  intro score
  let K : Matrix ((X × Y) × Database X Y) ((X × Y) × Database X Y) ℂ :=
    (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ score
  have hscore db : 0 ≤ kappaDatabaseScore κ parse τ n d eligible db :=
    (kappaDatabaseScore_mem_Icc hκ ..).1
  have eval (v : (X × Y) × Database X Y → ℂ) :
      (∑ j, ‖(K *ᵥ v) j‖ ^ 2) =
        ∑ j, kappaDatabaseScore κ parse τ n d eligible j.2 * ‖v j‖ ^ 2 := by
    simpa only [K, score, kappaDatabaseScoreFactor] using
      sum_norm_sq_diagonal_mulVec (I := X × Y) (kappaDatabaseScore κ parse τ n d eligible)
        hscore v
  have hmean : 0 ≤ meanCandidatePotential parse n d :=
    Finset.expect_nonneg fun _ _ => (completionPotential_mem_Icc ..).1
  have bound := MatrixMap.rpow_inv_two_trace_conj_le_of_mulVec
    (K * compressedOracle X Y) K (6 * (1 + κ) * meanCandidatePotential parse n d)
    (mul_nonneg (mul_nonneg (by norm_num) (by linarith [hκ.1])) hmean) (fun v => by
      rw [← mulVec_mulVec, eval, eval]
      exact unionKappaScore_compressedOracle_mean_le hκ parse τ n d eligible v) positive
  unfold QuantumRuntime.potential
  rw [branch_compressedQuery_apply, MatrixMap.amplifyLeft_conj]
  rw [MatrixMap.conj_mul, LinearMap.comp_apply] at bound
  exact bound

/-- A mixed-state compressed query increases the root of the coverage potential by
at most the root of twelve times the ledger mean times the incoming trace. -/
theorem rpow_inv_two_databaseScorePotential_compressedQuery_le
    (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures) (eligible : Finset X)
    {ρ : Matrix ((X × Y) × Database X Y) ((X × Y) × Database X Y) ℂ}
    (positive : ρ.PosSemidef) :
    let score := databaseScoreFactor parse τ n d eligible
    (QuantumRuntime.potential score ((compressedQuery X Y).branch () ρ)) ^ (2⁻¹ : ℝ) ≤
      (QuantumRuntime.potential score ρ) ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal (12 * meanCandidatePotential parse n d * ρ.trace.re)) ^ (2⁻¹ : ℝ) := by
  have h := rpow_inv_two_kappaDatabaseScorePotential_compressedQuery_le ⟨zero_le_one, le_rfl⟩
    parse τ n d eligible positive
  rw [kappaDatabaseScoreFactor_one, show (6 : ℝ) * (1 + 1) = 12 by norm_num] at h
  exact h

/-- Relabelling the port and carrying spectator workspace preserve the same root
charge for an actual runtime query step under the joint `κ`-score. -/
theorem rpow_inv_two_kappaDatabaseScorePotential_queryStep_le {κ : ℝ}
    (hκ : κ ∈ Set.Icc 0 1)
    (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures) (eligible : Finset X)
    {A : QReg} (E : QReg) (ports : A ≃ (qromSpec X Y).In () × E)
    {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ} (positive : ρ.PosSemidef) :
    let score := kappaDatabaseScoreFactor κ parse τ n d eligible
    (QuantumRuntime.potential score (((compressedRuntime X Y).queryStep () E ports).branch () ρ)
      ) ^ (2⁻¹ : ℝ) ≤
      (QuantumRuntime.potential score ρ) ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal (6 * (1 + κ) * meanCandidatePotential parse n d * ρ.trace.re)) ^
          (2⁻¹ : ℝ) := by
  intro score
  rw [QuantumRuntime.potential_queryStep (compressedRuntime X Y) score () E ports () ρ,
    compressedRuntime_step]
  have h := rpow_inv_two_kappaDatabaseScorePotential_compressedQuery_le hκ parse τ n d eligible
    (QuantumRuntime.posSemidef_callInput ports positive)
  dsimp only at h
  rw [QuantumRuntime.potential_callInput, QuantumRuntime.trace_callInput] at h
  exact h

/-- Relabelling the port and carrying spectator workspace preserve the same root
charge for an actual runtime query step. -/
theorem rpow_inv_two_databaseScorePotential_queryStep_le
    (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures) (eligible : Finset X)
    {A : QReg} (E : QReg) (ports : A ≃ (qromSpec X Y).In () × E)
    {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ} (positive : ρ.PosSemidef) :
    let score := databaseScoreFactor parse τ n d eligible
    (QuantumRuntime.potential score (((compressedRuntime X Y).queryStep () E ports).branch () ρ)
      ) ^ (2⁻¹ : ℝ) ≤
      (QuantumRuntime.potential score ρ) ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal (12 * meanCandidatePotential parse n d * ρ.trace.re)) ^ (2⁻¹ : ℝ) := by
  have h := rpow_inv_two_kappaDatabaseScorePotential_queryStep_le ⟨zero_le_one, le_rfl⟩
    parse τ n d eligible E ports positive
  rw [kappaDatabaseScoreFactor_one, show (6 : ℝ) * (1 + 1) = 12 by norm_num] at h
  exact h

/-! ## Charging the score on eligible rows -/

/-- A mixed-state compressed query increases the root of the `κ`-coverage potential by at most
the root of `6 (1 + κ)` times the ledger mean times the weight of its input on the query rows at
eligible addresses. -/
theorem rpow_inv_two_kappaDatabaseScorePotential_compressedQuery_eligible_le {κ : ℝ}
    (hκ : κ ∈ Set.Icc 0 1)
    (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures) (eligible : Finset X)
    {ρ : Matrix ((X × Y) × Database X Y) ((X × Y) × Database X Y) ℂ}
    (positive : ρ.PosSemidef) :
    let score := kappaDatabaseScoreFactor κ parse τ n d eligible
    (QuantumRuntime.potential score ((compressedQuery X Y).branch () ρ)) ^ (2⁻¹ : ℝ) ≤
      (QuantumRuntime.potential score ρ) ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal (6 * (1 + κ) * meanCandidatePotential parse n d) *
          QuantumRuntime.rowWeight (fun q : X × Y => q.1 ∈ eligible) ρ) ^ (2⁻¹ : ℝ) := by
  classical
  intro score
  let K : Matrix ((X × Y) × Database X Y) ((X × Y) × Database X Y) ℂ :=
    (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ score
  have hscore db : 0 ≤ kappaDatabaseScore κ parse τ n d eligible db :=
    (kappaDatabaseScore_mem_Icc hκ ..).1
  have eval (v : (X × Y) × Database X Y → ℂ) :
      (∑ j, ‖(K *ᵥ v) j‖ ^ 2) =
        ∑ j, kappaDatabaseScore κ parse τ n d eligible j.2 * ‖v j‖ ^ 2 := by
    simpa only [K, score, kappaDatabaseScoreFactor] using
      sum_norm_sq_diagonal_mulVec (I := X × Y) (kappaDatabaseScore κ parse τ n d eligible)
        hscore v
  have hrate : 0 ≤ 6 * (1 + κ) * meanCandidatePotential parse n d :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith [hκ.1]))
      (Finset.expect_nonneg fun _ _ => (completionPotential_mem_Icc ..).1)
  have bound := MatrixMap.rpow_inv_two_trace_conj_le_add_of_mulVec
    (K * compressedOracle X Y) K
    (QuantumRuntime.rowProjector (fun q : X × Y => q.1 ∈ eligible) ⊗ₖ
      (1 : Matrix (Database X Y) (Database X Y) ℂ)) _ hrate (fun v => by
      rw [← mulVec_mulVec, eval, eval, sum_norm_sq_rowProjector_mulVec]
      exact unionKappaScore_compressedOracle_eligible_le hκ parse τ n d eligible v) positive
  unfold QuantumRuntime.potential
  rw [branch_compressedQuery_apply, MatrixMap.amplifyLeft_conj, QuantumRuntime.rowWeight,
    ← ENNReal.ofReal_mul hrate]
  rw [MatrixMap.conj_mul, LinearMap.comp_apply] at bound
  exact bound

/-- Relabelling the port and carrying spectator workspace preserve the eligible-row root
charge of a runtime query step under the joint `κ`-score. The charge is the weight of the call
input on the query rows at eligible addresses. -/
theorem rpow_inv_two_kappaDatabaseScorePotential_queryStep_eligible_le {κ : ℝ}
    (hκ : κ ∈ Set.Icc 0 1)
    (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures) (eligible : Finset X)
    {A : QReg} (E : QReg) (ports : A ≃ (qromSpec X Y).In () × E)
    {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ} (positive : ρ.PosSemidef) :
    let score := kappaDatabaseScoreFactor κ parse τ n d eligible
    (QuantumRuntime.potential score (((compressedRuntime X Y).queryStep () E ports).branch () ρ)
      ) ^ (2⁻¹ : ℝ) ≤
      (QuantumRuntime.potential score ρ) ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal (6 * (1 + κ) * meanCandidatePotential parse n d) *
          QuantumRuntime.rowWeight (fun q : X × Y => q.1 ∈ eligible)
            (QuantumRuntime.callInput ports (Database X Y) ρ)) ^ (2⁻¹ : ℝ) := by
  intro score
  rw [QuantumRuntime.potential_queryStep (compressedRuntime X Y) score () E ports () ρ,
    compressedRuntime_step]
  have h := rpow_inv_two_kappaDatabaseScorePotential_compressedQuery_eligible_le hκ parse τ n d
    eligible (QuantumRuntime.posSemidef_callInput ports positive)
  dsimp only at h
  rw [QuantumRuntime.potential_callInput] at h
  exact h

/-! ## Occupancy charges of a query -/

/-- A compressed query increases the expected number of occupied cells in a fixed
mask by at most the weight of its input on the query rows whose address lies in the
mask. -/
theorem occupancyPotential_compressedQuery_le_rowWeight (mask : Finset X)
    {ρ : Matrix ((X × Y) × Database X Y) ((X × Y) × Database X Y) ℂ}
    (positive : ρ.PosSemidef) :
    let factor := occupancyFactor (Y := Y) mask
    QuantumRuntime.potential factor ((compressedQuery X Y).branch () ρ) ≤
      QuantumRuntime.potential factor ρ +
        QuantumRuntime.rowWeight (fun q : X × Y => q.1 ∈ mask) ρ := by
  classical
  intro factor
  let K := (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ factor
  have nonneg (db : Database X Y) : 0 ≤ occupiedCount mask db :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have eval (v : (X × Y) × Database X Y → ℂ) :
      (∑ j, ‖(K *ᵥ v) j‖ ^ 2) = ∑ j, occupiedCount mask j.2 * ‖v j‖ ^ 2 := by
    simpa only [K, factor, occupancyFactor] using
      sum_norm_sq_diagonal_mulVec (I := X × Y) (occupiedCount mask) nonneg v
  have bound := MatrixMap.trace_conj_le_add_of_mulVec (K * compressedOracle X Y) K
    (QuantumRuntime.rowProjector (fun q : X × Y => q.1 ∈ mask) ⊗ₖ
      (1 : Matrix (Database X Y) (Database X Y) ℂ))
    (fun v => by
      rw [← mulVec_mulVec, eval, eval, sum_norm_sq_rowProjector_mulVec]
      exact occupancy_query_le_maskMass mask v) positive
  unfold QuantumRuntime.potential
  rw [branch_compressedQuery_apply, MatrixMap.amplifyLeft_conj]
  rw [MatrixMap.conj_mul, LinearMap.comp_apply] at bound
  exact bound

/-- A compressed query can increase the expected number of occupied cells in
a fixed mask by at most the actual incoming trace. -/
theorem occupancyPotential_compressedQuery_le (mask : Finset X)
    {ρ : Matrix ((X × Y) × Database X Y) ((X × Y) × Database X Y) ℂ}
    (positive : ρ.PosSemidef) :
    let factor := occupancyFactor (Y := Y) mask
    QuantumRuntime.potential factor ((compressedQuery X Y).branch () ρ) ≤
      QuantumRuntime.potential factor ρ + ENNReal.ofReal ρ.trace.re := by
  intro factor
  have h := occupancyPotential_compressedQuery_le_rowWeight mask positive
  exact h.trans (add_le_add le_rfl
    (QuantumRuntime.rowWeight_le_trace (fun q : X × Y => q.1 ∈ mask) positive))

/-- Spectator workspace and port relabelling preserve the occupancy charge. -/
theorem occupancyPotential_queryStep_le (mask : Finset X)
    {A : QReg} (E : QReg) (ports : A ≃ (qromSpec X Y).In () × E)
    {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ} (positive : ρ.PosSemidef) :
    let factor := occupancyFactor (Y := Y) mask
    QuantumRuntime.potential factor (((compressedRuntime X Y).queryStep () E ports).branch () ρ) ≤
      QuantumRuntime.potential factor ρ + ENNReal.ofReal ρ.trace.re := by
  intro factor
  rw [QuantumRuntime.potential_queryStep (compressedRuntime X Y) factor () E ports () ρ,
    compressedRuntime_step]
  have h := occupancyPotential_compressedQuery_le mask
    (QuantumRuntime.posSemidef_callInput ports positive)
  dsimp only at h
  rw [QuantumRuntime.potential_callInput, QuantumRuntime.trace_callInput] at h
  exact h

/-- Spectator workspace and port relabelling preserve the mask-weighted occupancy
charge, which is the weight of the call input on the query rows at masked addresses. -/
theorem occupancyPotential_queryStep_le_rowWeight (mask : Finset X)
    {A : QReg} (E : QReg) (ports : A ≃ (qromSpec X Y).In () × E)
    {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ} (positive : ρ.PosSemidef) :
    let factor := occupancyFactor (Y := Y) mask
    QuantumRuntime.potential factor (((compressedRuntime X Y).queryStep () E ports).branch () ρ) ≤
      QuantumRuntime.potential factor ρ + QuantumRuntime.rowWeight (fun q : X × Y => q.1 ∈ mask)
        (QuantumRuntime.callInput ports (Database X Y) ρ) := by
  intro factor
  rw [QuantumRuntime.potential_queryStep (compressedRuntime X Y) factor () E ports () ρ,
    compressedRuntime_step]
  have h := occupancyPotential_compressedQuery_le_rowWeight mask
    (QuantumRuntime.posSemidef_callInput ports positive)
  dsimp only at h
  rw [QuantumRuntime.potential_callInput] at h
  exact h

/-! ## Local framing of a direct call -/

private theorem potential_frame_bind_le_of_transfer
    {A B C W D U : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Fintype W] [Fintype D] [Fintype U]
    (K : Matrix U D ℂ) (scale : ℝ≥0∞ → ℝ≥0∞) (scale_mono : Monotone scale)
    (charge : Matrix (B × D) (B × D) ℂ → ℝ≥0∞) (charge' : Matrix (A × D) (A × D) ℂ → ℝ≥0∞)
    (pre : SubInstrument A B Unit) (query : SubInstrument (B × D) (C × D) Unit)
    (post : SubInstrument C W Unit)
    (bound : ∀ {ρ : Matrix (B × D) (B × D) ℂ}, ρ.PosSemidef →
      scale (QuantumRuntime.potential K (query.branch () ρ)) ≤
        scale (QuantumRuntime.potential K ρ) + charge ρ)
    (transfer : ∀ {ρ : Matrix (A × D) (A × D) ℂ}, ρ.PosSemidef →
      charge ((pre.frame D).branch () ρ) ≤ charge' ρ)
    {ρ : Matrix (A × D) (A × D) ℂ} (positive : ρ.PosSemidef) :
    scale (QuantumRuntime.potential K (((pre.frame D).bind fun _ =>
      query.bind fun _ => post.frame D).branch () ρ)) ≤
      scale (QuantumRuntime.potential K ρ) + charge' ρ := by
  let incoming := (pre.frame D).branch () ρ
  let outgoing := query.branch () incoming
  have hp := (pre.frame D).posSemidef_branch_apply () positive
  have hq := query.posSemidef_branch_apply () hp
  have after : QuantumRuntime.potential K ((post.frame D).branch () outgoing) ≤
      QuantumRuntime.potential K outgoing := by
    simpa [incoming, outgoing] using QuantumRuntime.tsum_potential_frame_le K post hq
  have before : QuantumRuntime.potential K incoming ≤ QuantumRuntime.potential K ρ := by
    simpa [incoming] using QuantumRuntime.tsum_potential_frame_le K pre positive
  rw [SubInstrument.bind, DSubInstrument.branch_bind_unit, SubInstrument.bind,
    DSubInstrument.branch_bind_unit]
  exact (scale_mono after).trans ((bound hp).trans
    (add_le_add (scale_mono before) (transfer positive)))

private theorem potential_frame_bind_le
    {A B C W D U : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Fintype W] [Fintype D] [Fintype U]
    (K : Matrix U D ℂ) (scale : ℝ≥0∞ → ℝ≥0∞) (charge : ℝ → ℝ≥0∞)
    (scale_mono : Monotone scale) (charge_mono : Monotone charge)
    (pre : SubInstrument A B Unit) (query : SubInstrument (B × D) (C × D) Unit)
    (post : SubInstrument C W Unit)
    (bound : ∀ {ρ : Matrix (B × D) (B × D) ℂ}, ρ.PosSemidef →
      scale (QuantumRuntime.potential K (query.branch () ρ)) ≤
        scale (QuantumRuntime.potential K ρ) + charge ρ.trace.re)
    {ρ : Matrix (A × D) (A × D) ℂ} (positive : ρ.PosSemidef) :
    scale (QuantumRuntime.potential K (((pre.frame D).bind fun _ =>
      query.bind fun _ => post.frame D).branch () ρ)) ≤
      scale (QuantumRuntime.potential K ρ) + charge ρ.trace.re :=
  potential_frame_bind_le_of_transfer K scale scale_mono (fun σ => charge σ.trace.re)
    (fun σ => charge σ.trace.re) pre query post bound
    (fun hρ => charge_mono ((pre.frame D).trace_re_branch_apply_le () hρ)) positive

open AdditiveOracle in
private theorem potential_overlayCall_le {Z : Type} [Fintype Z] [DecidableEq Z]
    {U : Type} [Fintype U] (address : Z → X) (overlay : Z → Option Y)
    (factor : Matrix U (Database X Y) ℂ) (scale : ℝ≥0∞ → ℝ≥0∞) (charge : ℝ → ℝ≥0∞)
    (scale_mono : Monotone scale) (charge_mono : Monotone charge)
    (bound : ∀ (ports : QReg.of ((X × Y) × (Z × Y)) ≃ (qromSpec X Y).In () ×
        QReg.of (Z × Y))
      {ρ : Matrix (((X × Y) × (Z × Y)) × Database X Y)
        (((X × Y) × (Z × Y)) × Database X Y) ℂ}, ρ.PosSemidef →
      scale (QuantumRuntime.potential factor
        (((compressedRuntime X Y).queryStep () (QReg.of (Z × Y)) ports).branch () ρ)) ≤
        scale (QuantumRuntime.potential factor ρ) + charge ρ.trace.re)
    {ρ : Matrix ((Z × Y) × Database X Y) ((Z × Y) × Database X Y) ℂ}
    (positive : ρ.PosSemidef) :
    scale (QuantumRuntime.potential factor (((compressedRuntime X Y).run₂ .instruments
      (overlayCall address overlay)).branch () ρ)) ≤
      scale (QuantumRuntime.potential factor ρ) + charge ρ.trace.re := by
  let R := compressedRuntime X Y
  let exposed : ((X × Y) × (Z × Y)) ≃ (X × Y) × (Z × Y) := Equiv.refl _
  let query := R.queryStep (A := QReg.of ((X × Y) × (Z × Y))) () (QReg.of (Z × Y)) exposed
  obtain ⟨pre, post, eval⟩ := exists_run₂_overlayCall_eq R address overlay
  rw [eval]
  exact potential_frame_bind_le factor scale charge scale_mono charge_mono
    pre query post (bound exposed) positive

private theorem monotone_rootCharge (rate : ℝ) (nonneg : 0 ≤ rate) :
    Monotone (fun trace : ℝ => (ENNReal.ofReal (rate * trace)) ^ (2⁻¹ : ℝ)) :=
  fun _ _ h => ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left h nonneg)) (by norm_num)

open AdditiveOracle in
/-- The local preparation and decoding of an overlaid call preserve the mixed-state
`κ`-score bound for its one base query. -/
theorem rpow_inv_two_kappaDatabaseScorePotential_overlayCall_le {Z : Type} {κ : ℝ}
    (hκ : κ ∈ Set.Icc 0 1)
    [Fintype Z] [DecidableEq Z] (address : Z → X) (overlay : Z → Option Y)
    (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures) (eligible : Finset X)
    {ρ : Matrix ((Z × Y) × Database X Y) ((Z × Y) × Database X Y) ℂ}
    (positive : ρ.PosSemidef) :
    let score := kappaDatabaseScoreFactor κ parse τ n d eligible
    (QuantumRuntime.potential score (((compressedRuntime X Y).run₂ .instruments
      (overlayCall address overlay)).branch () ρ)) ^ (2⁻¹ : ℝ) ≤
      (QuantumRuntime.potential score ρ) ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal (6 * (1 + κ) * meanCandidatePotential parse n d * ρ.trace.re)) ^
          (2⁻¹ : ℝ) := by
  intro score
  have hmean : 0 ≤ meanCandidatePotential parse n d :=
    Finset.expect_nonneg fun _ _ => (completionPotential_mem_Icc ..).1
  exact potential_overlayCall_le address overlay score _ _
    (fun _ _ h => ENNReal.rpow_le_rpow h (by norm_num))
    (monotone_rootCharge _
      (mul_nonneg (mul_nonneg (by norm_num) (by linarith [hκ.1])) hmean))
    (fun ports {_} positive => rpow_inv_two_kappaDatabaseScorePotential_queryStep_le hκ parse τ n d
      eligible
      _ ports positive) positive

open AdditiveOracle in
/-- The local preparation and decoding of an overlaid call preserve the mixed-state
score bound for its one base query. -/
theorem rpow_inv_two_databaseScorePotential_overlayCall_le {Z : Type}
    [Fintype Z] [DecidableEq Z] (address : Z → X) (overlay : Z → Option Y)
    (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures) (eligible : Finset X)
    {ρ : Matrix ((Z × Y) × Database X Y) ((Z × Y) × Database X Y) ℂ}
    (positive : ρ.PosSemidef) :
    let score := databaseScoreFactor parse τ n d eligible
    (QuantumRuntime.potential score (((compressedRuntime X Y).run₂ .instruments
      (overlayCall address overlay)).branch () ρ)) ^ (2⁻¹ : ℝ) ≤
      (QuantumRuntime.potential score ρ) ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal (12 * meanCandidatePotential parse n d * ρ.trace.re)) ^ (2⁻¹ : ℝ) := by
  have h := rpow_inv_two_kappaDatabaseScorePotential_overlayCall_le ⟨zero_le_one, le_rfl⟩
    address overlay parse τ n d eligible positive
  rw [kappaDatabaseScoreFactor_one, show (6 : ℝ) * (1 + 1) = 12 by norm_num] at h
  exact h

open AdditiveOracle in
/-- An overlaid call raises the root of the `κ`-coverage potential by at most the root of
`6 (1 + κ)` times the ledger mean times the weight of its input on the rows whose base address is
eligible. The local preparation keeps every row at its base address. -/
theorem rpow_inv_two_kappaDatabaseScorePotential_overlayCall_eligible_le {Z : Type} {κ : ℝ}
    (hκ : κ ∈ Set.Icc 0 1)
    [Fintype Z] [DecidableEq Z] (address : Z → X) (overlay : Z → Option Y)
    (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures) (eligible : Finset X)
    {ρ : Matrix ((Z × Y) × Database X Y) ((Z × Y) × Database X Y) ℂ}
    (positive : ρ.PosSemidef) :
    let score := kappaDatabaseScoreFactor κ parse τ n d eligible
    (QuantumRuntime.potential score (((compressedRuntime X Y).run₂ .instruments
      (overlayCall address overlay)).branch () ρ)) ^ (2⁻¹ : ℝ) ≤
      (QuantumRuntime.potential score ρ) ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal (6 * (1 + κ) * meanCandidatePotential parse n d) *
          QuantumRuntime.rowWeight (fun q : Z × Y => address q.1 ∈ eligible) ρ) ^
            (2⁻¹ : ℝ) := by
  intro score
  let rate := ENNReal.ofReal (6 * (1 + κ) * meanCandidatePotential parse n d)
  rw [run₂_overlayCall_eq]
  refine potential_frame_bind_le_of_transfer score (· ^ (2⁻¹ : ℝ))
    (fun _ _ h => ENNReal.rpow_le_rpow h (by norm_num))
    (fun σ => (rate * QuantumRuntime.rowWeight
      (fun q : (X × Y) × (Z × Y) => q.1.1 ∈ eligible) σ) ^ (2⁻¹ : ℝ))
    (fun σ => (rate * QuantumRuntime.rowWeight (fun q : Z × Y => address q.1 ∈ eligible) σ) ^
      (2⁻¹ : ℝ)) _ _ _ (fun {σ} hσ => ?_) (fun {σ} _ => ?_) positive
  · have h := rpow_inv_two_kappaDatabaseScorePotential_queryStep_eligible_le
      (A := QReg.of ((X × Y) × (Z × Y))) hκ parse τ n d eligible (QReg.of (Z × Y))
      (Equiv.refl _) hσ
    rw [QuantumRuntime.rowWeight_callInput] at h
    exact h
  · rw [QuantumRuntime.rowWeight_frame_ofIsometry _ _
      (fun q : (X × Y) × (Z × Y) => q.1.1 ∈ eligible) (fun q : Z × Y => address q.1 ∈ eligible)
      (fun i j h => by rw [overlayPreparation_apply_ne_zero address overlay h]) σ]

/-- The local operations of an overlaid call contract occupancy, so its only
occupancy charge is the one base query. -/
theorem occupancyPotential_overlayCall_le {Z : Type} [Fintype Z] [DecidableEq Z]
    (address : Z → X) (overlay : Z → Option Y) (mask : Finset X)
    {ρ : Matrix ((Z × Y) × Database X Y) ((Z × Y) × Database X Y) ℂ}
    (positive : ρ.PosSemidef) :
    let factor := occupancyFactor (Y := Y) mask
    QuantumRuntime.potential factor (((compressedRuntime X Y).run₂ .instruments
      (AdditiveOracle.overlayCall address overlay)).branch () ρ) ≤
      QuantumRuntime.potential factor ρ + ENNReal.ofReal ρ.trace.re :=
  potential_overlayCall_le address overlay _ id ENNReal.ofReal monotone_id
    (fun _ _ h => ENNReal.ofReal_le_ofReal h)
    (fun ports {_} positive => occupancyPotential_queryStep_le mask _ ports positive) positive

/-- An overlaid call raises the expected occupancy of a fixed address mask by at most
the weight of its input on the rows whose base address lies in the mask. The local
preparation keeps every row at its base address, so the base query is charged only
on those rows. -/
theorem occupancyPotential_overlayCall_le_rowWeight {Z : Type} [Fintype Z] [DecidableEq Z]
    (address : Z → X) (overlay : Z → Option Y) (mask : Finset X)
    {ρ : Matrix ((Z × Y) × Database X Y) ((Z × Y) × Database X Y) ℂ}
    (positive : ρ.PosSemidef) :
    let factor := occupancyFactor (Y := Y) mask
    QuantumRuntime.potential factor (((compressedRuntime X Y).run₂ .instruments
      (AdditiveOracle.overlayCall address overlay)).branch () ρ) ≤
      QuantumRuntime.potential factor ρ +
        QuantumRuntime.rowWeight (fun q : Z × Y => address q.1 ∈ mask) ρ := by
  intro factor
  rw [AdditiveOracle.run₂_overlayCall_eq]
  refine potential_frame_bind_le_of_transfer factor id monotone_id
    (fun σ => QuantumRuntime.rowWeight (fun q : (X × Y) × (Z × Y) => q.1.1 ∈ mask) σ)
    (fun σ => QuantumRuntime.rowWeight (fun q : Z × Y => address q.1 ∈ mask) σ) _ _ _
    (fun {σ} hσ => ?_) (fun {σ} _ => ?_) positive
  · have h := occupancyPotential_queryStep_le_rowWeight
      (A := QReg.of ((X × Y) × (Z × Y))) mask (QReg.of (Z × Y)) (Equiv.refl _) hσ
    rw [QuantumRuntime.rowWeight_callInput] at h
    exact h
  · refine (QuantumRuntime.rowWeight_frame_ofIsometry _ _ _ _ (fun i j h => ?_) σ).le
    rw [AdditiveOracle.overlayPreparation_apply_ne_zero address overlay h]

end SLHDSA.SHAKE128s.AdaptiveFors

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open AdaptiveFors ForsCoverage

private theorem potential_coveragePort_direct_le_of_transfer
    {B : ℕ} (D : Finset Bytes) (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
    (setup : Setup) (memo : Bytes → Digest) (served : List HashOutput) {A : QReg}
    (E : QReg) (ports : A ≃ (referenceSpec (QuantumGame.Address B)).In (.inl ()) × E)
    {U : Type} [Fintype U] (factor : Matrix U (Database D DigestBits) ℂ)
    (scale : ℝ≥0∞ → ℝ≥0∞) (scale_mono : Monotone scale)
    (charge : Matrix (((QuantumGame.Address B × E) × DigestBits) × Database D DigestBits)
      (((QuantumGame.Address B × E) × DigestBits) × Database D DigestBits) ℂ → ℝ≥0∞)
    (charge' : Matrix (A × Database D DigestBits) (A × Database D DigestBits) ℂ → ℝ≥0∞)
    (bound : ∀ {ρ : Matrix (((QuantumGame.Address B × E) × DigestBits) × Database D DigestBits)
        (((QuantumGame.Address B × E) × DigestBits) × Database D DigestBits) ℂ},
      ρ.PosSemidef →
      scale (QuantumRuntime.potential factor (((compressedRuntime D DigestBits).run₂ .instruments
        (AdditiveOracle.overlayCall (fun p : QuantumGame.Address B × E => ⟨p.1.bytes, inside p.1⟩)
          (fun p => (openAt setup served p.1.bytes).map bitsEquiv))).branch () ρ)) ≤
        scale (QuantumRuntime.potential factor ρ) + charge ρ)
    (transfer : ∀ {ρ : Matrix (A × Database D DigestBits) (A × Database D DigestBits) ℂ},
      ρ.PosSemidef →
      charge (((SubInstrument.relabel ((ports : A.carrier ≃
        (QuantumGame.Address B × DigestBits) × E.carrier).trans
          (swapResponse (QuantumGame.Address B) DigestBits E))).frame
            (Database D DigestBits)).branch () ρ) ≤ charge' ρ)
    {ρ : Matrix (A × Database D DigestBits) (A × Database D DigestBits) ℂ}
    (positive : ρ.PosSemidef) :
    scale (QuantumRuntime.potential factor (((compressedRuntime D DigestBits).run₂ .instruments
      (coveragePort D inside setup memo (.inl ()) E ports served)).branch () ρ)) ≤
      scale (QuantumRuntime.potential factor ρ) + charge' ρ := by
  change A.carrier ≃ (QuantumGame.Address B × DigestBits) × E.carrier at ports
  let swap := swapResponse (QuantumGame.Address B) DigestBits E
  let pre := SubInstrument.relabel (ports.trans swap)
  let post := SubInstrument.relabel swap.symm
  let addr (p : QuantumGame.Address B × E) : D := ⟨p.1.bytes, inside p.1⟩
  let over (p : QuantumGame.Address B × E) := (openAt setup served p.1.bytes).map bitsEquiv
  let R := compressedRuntime D DigestBits
  let query := R.run₂ .instruments (AdditiveOracle.overlayCall addr over)
  have eval : R.run₂ .instruments (coveragePort D inside setup memo (.inl ()) E ports served) =
      (pre.frame R.D).bind (fun _ => query.bind fun _ => post.frame R.D) := by
    unfold coveragePort
    rw [QuantumRuntime.run₂_act_bind]
    apply congrArg (fun k => (pre.frame R.D).bind k)
    funext r
    rw [QuantumRuntime.run₂_bind]
    apply congrArg (fun k => query.bind k)
    funext u
    change R.run₂ .instruments (QComp.act (A := QReg.of
      ((QuantumGame.Address B × E) × DigestBits))
      (B := QReg.of ((QuantumGame.Address B × DigestBits) × E)) post) = post.frame R.D
    rw [QuantumRuntime.run₂_act, SubInstrument.bind_pure]
  rw [eval]
  exact potential_frame_bind_le_of_transfer factor scale scale_mono charge charge'
    pre query post bound transfer positive

private theorem potential_coveragePort_direct_le
    {B : ℕ} (D : Finset Bytes) (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
    (setup : Setup) (memo : Bytes → Digest) (served : List HashOutput) {A : QReg}
    (E : QReg) (ports : A ≃ (referenceSpec (QuantumGame.Address B)).In (.inl ()) × E)
    {U : Type} [Fintype U] (factor : Matrix U (Database D DigestBits) ℂ)
    (scale : ℝ≥0∞ → ℝ≥0∞) (charge : ℝ → ℝ≥0∞)
    (scale_mono : Monotone scale) (charge_mono : Monotone charge)
    (bound : ∀ {ρ : Matrix (((QuantumGame.Address B × E) × DigestBits) × Database D DigestBits)
        (((QuantumGame.Address B × E) × DigestBits) × Database D DigestBits) ℂ},
      ρ.PosSemidef →
      scale (QuantumRuntime.potential factor (((compressedRuntime D DigestBits).run₂ .instruments
        (AdditiveOracle.overlayCall (fun p : QuantumGame.Address B × E => ⟨p.1.bytes, inside p.1⟩)
          (fun p => (openAt setup served p.1.bytes).map bitsEquiv))).branch () ρ)) ≤
        scale (QuantumRuntime.potential factor ρ) + charge ρ.trace.re)
    {ρ : Matrix (A × Database D DigestBits) (A × Database D DigestBits) ℂ}
    (positive : ρ.PosSemidef) :
    scale (QuantumRuntime.potential factor (((compressedRuntime D DigestBits).run₂ .instruments
      (coveragePort D inside setup memo (.inl ()) E ports served)).branch () ρ)) ≤
      scale (QuantumRuntime.potential factor ρ) + charge ρ.trace.re :=
  potential_coveragePort_direct_le_of_transfer D inside setup memo served E ports factor scale
    scale_mono (fun σ => charge σ.trace.re) (fun σ => charge σ.trace.re) bound
    (fun hρ => charge_mono ((SubInstrument.relabel _).frame _ |>.trace_re_branch_apply_le () hρ))
    positive

/-- The direct macro of the wire coverage experiment incurs one mixed-state query
charge for the joint `κ`-score, with the disclosure ledger fixed during the call. -/
theorem rpow_inv_two_kappaDatabaseScorePotential_coveragePort_direct_le {κ : ℝ}
    (hκ : κ ∈ Set.Icc 0 1)
    {B : ℕ} (D : Finset Bytes) (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
    (setup : Setup) (memo : Bytes → Digest) (served : List HashOutput) {A : QReg}
    (E : QReg) (ports : A ≃ (referenceSpec (QuantumGame.Address B)).In (.inl ()) × E)
    (parse : DigestBits → View) (τ : ℝ) (n : ℕ) (d : Disclosures) (eligible : Finset D)
    {ρ : Matrix (A × Database D DigestBits) (A × Database D DigestBits) ℂ}
    (positive : ρ.PosSemidef) :
    let score := kappaDatabaseScoreFactor κ parse τ n d eligible
    (QuantumRuntime.potential score (((compressedRuntime D DigestBits).run₂ .instruments
      (coveragePort D inside setup memo (.inl ()) E ports served)).branch () ρ)) ^ (2⁻¹ : ℝ) ≤
      (QuantumRuntime.potential score ρ) ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal (6 * (1 + κ) * meanCandidatePotential parse n d * ρ.trace.re)) ^
          (2⁻¹ : ℝ) := by
  intro score
  have hmean : 0 ≤ meanCandidatePotential parse n d :=
    Finset.expect_nonneg fun _ _ => (completionPotential_mem_Icc ..).1
  exact potential_coveragePort_direct_le D inside setup memo served E ports score _ _
    (fun _ _ h => ENNReal.rpow_le_rpow h (by norm_num))
    (monotone_rootCharge _
      (mul_nonneg (mul_nonneg (by norm_num) (by linarith [hκ.1])) hmean))
    (rpow_inv_two_kappaDatabaseScorePotential_overlayCall_le hκ _ _ parse τ n d eligible) positive

/-- The direct macro of the wire coverage experiment incurs one mixed-state query
charge, with the disclosure ledger fixed during the call. -/
theorem rpow_inv_two_databaseScorePotential_coveragePort_direct_le
    {B : ℕ} (D : Finset Bytes) (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
    (setup : Setup) (memo : Bytes → Digest) (served : List HashOutput) {A : QReg}
    (E : QReg) (ports : A ≃ (referenceSpec (QuantumGame.Address B)).In (.inl ()) × E)
    (parse : DigestBits → View) (τ : ℝ) (n : ℕ) (d : Disclosures) (eligible : Finset D)
    {ρ : Matrix (A × Database D DigestBits) (A × Database D DigestBits) ℂ}
    (positive : ρ.PosSemidef) :
    let score := databaseScoreFactor parse τ n d eligible
    (QuantumRuntime.potential score (((compressedRuntime D DigestBits).run₂ .instruments
      (coveragePort D inside setup memo (.inl ()) E ports served)).branch () ρ)) ^ (2⁻¹ : ℝ) ≤
      (QuantumRuntime.potential score ρ) ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal (12 * meanCandidatePotential parse n d * ρ.trace.re)) ^ (2⁻¹ : ℝ) := by
  have h := rpow_inv_two_kappaDatabaseScorePotential_coveragePort_direct_le
    ⟨zero_le_one, le_rfl⟩
    D inside setup memo served E ports parse τ n d eligible positive
  rw [kappaDatabaseScoreFactor_one, show (6 : ℝ) * (1 + 1) = 12 by norm_num] at h
  exact h

/-- A direct wire call adds at most its incoming trace to the expected occupancy
of any fixed address mask, with the ledger and nonce cache held fixed. -/
theorem occupancyPotential_coveragePort_direct_le
    {B : ℕ} (D : Finset Bytes) (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
    (setup : Setup) (memo : Bytes → Digest) (served : List HashOutput) {A : QReg}
    (E : QReg) (ports : A ≃ (referenceSpec (QuantumGame.Address B)).In (.inl ()) × E)
    (mask : Finset D)
    {ρ : Matrix (A × Database D DigestBits) (A × Database D DigestBits) ℂ}
    (positive : ρ.PosSemidef) :
    let factor := occupancyFactor (Y := DigestBits) mask
    QuantumRuntime.potential factor (((compressedRuntime D DigestBits).run₂ .instruments
      (coveragePort D inside setup memo (.inl ()) E ports served)).branch () ρ) ≤
      QuantumRuntime.potential factor ρ + ENNReal.ofReal ρ.trace.re :=
  potential_coveragePort_direct_le D inside setup memo served E ports _ id ENNReal.ofReal
    monotone_id (fun _ _ h => ENNReal.ofReal_le_ofReal h)
    (occupancyPotential_overlayCall_le _ _ mask) positive

end SLHDSA.SHAKE128s.CanonicalOverlay
