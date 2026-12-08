/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Occupancy
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Load
public import VCVio.Quantum.Oracle.Compressed.BasisRead
public import VCVio.Quantum.Comp.Potential
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Adaptive
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Occupancy
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.UnionQuery
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.UnionSigning

/-!
# Fresh FORS signing on a mixed compressed-oracle state

The honest read has a branch for each full answer. A diagonal score on its
joint post is evaluated on the recompressed cell and the untouched database.
-/

public section

open Quantum Matrix
open scoped Kronecker BigOperators MatrixOrder ComplexOrder

namespace SLHDSA.SHAKE128s.AdaptiveFors
open ForsCoverage

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

private abbrev restoreAt (x : X) (t : Rest (Y := Y) x) (u : Option Y) : Database X Y :=
  (Equiv.funSplitAt x (Option Y)).symm (u, t)

private noncomputable def readMatrix (y : Y) :=
  cellCompress Y * diagonal (fun u : Option Y => if u.getD 0 = y then (1 : ℂ) else 0) *
    cellCompress Y

private theorem readMatrix_mulVec (y : Y) (v : Option Y → ℂ) :
    readMatrix y *ᵥ v = readBranch 0 y v := by
  rw [readMatrix, ← mulVec_mulVec, ← mulVec_mulVec]
  congr 1
  funext u
  by_cases h : u.getD 0 = y <;> simp [mulVec_diagonal, h]

omit [Fintype X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] in
private theorem restoreAt_update (x : X) (t : Rest (Y := Y) x) (u v : Option Y) :
    Function.update (restoreAt x t v) x u = restoreAt x t u := by
  funext i
  by_cases h : i = x <;> simp [restoreAt, Equiv.funSplitAt_symm_apply, h]

private theorem block_restoreAt (x : X) (y : Y) (t s : Rest (Y := Y) x) (u v : Option Y) :
    compressedBasisReadBlock x y (restoreAt x t u) (restoreAt x s v) =
      if t = s then readMatrix y u v else 0 := by
  have cell (t : Rest (Y := Y) x) (u : Option Y) : restoreAt x t u x = u := by
    simp [restoreAt, Equiv.funSplitAt_symm_apply]
  rw [compressedBasisReadBlock_apply, compressedOracle_readBranch, cell, cell, restoreAt_update,
    ← readMatrix_mulVec, mulVec_single_one, col_apply]
  have eq : restoreAt x t u = restoreAt x s u ↔ t = s := by
    simp [restoreAt]
  simp only [eq]

private theorem fibre_block (W : QReg) (x : X) (y : Y) (v : W × Database X Y → ℂ)
    (e : W) (t : Rest (Y := Y) x) (u : Option Y) :
    (((1 : Matrix W W ℂ) ⊗ₖ compressedBasisReadBlock x y) *ᵥ v) (e, restoreAt x t u) =
      readBranch 0 y (fibre (Function.curry v) e x t) u := by
  classical
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single e (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp only [ite_true]
  rw [← (Equiv.funSplitAt x (Option Y)).symm.sum_comp (fun db =>
    compressedBasisReadBlock x y (restoreAt x t u) db * v (e, db)), Fintype.sum_prod_type]
  simp only [block_restoreAt, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [← readMatrix_mulVec]
  rfl

variable {W : QReg} {R : Type} [Fintype R]

/-- Unnormalized expectation of a real diagonal weight on the database, retaining
every workspace component. -/
noncomputable def databaseWeight (w : Database X Y → ℝ)
    (ρ : Matrix (W × Database X Y) (W × Database X Y) ℂ) : ℝ :=
  ∑ j, w j.2 * (ρ j j).re

omit [DecidableEq Y] [AddCommGroup Y] in
/-- Nonnegative diagonal scores have nonnegative mass on positive states. -/
theorem databaseWeight_nonneg (w : Database X Y → ℝ) (hw : ∀ db, 0 ≤ w db)
    {ρ : Matrix (W × Database X Y) (W × Database X Y) ℂ} (pos : ρ.PosSemidef) :
    0 ≤ databaseWeight w ρ :=
  Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw _) (Complex.nonneg_iff.mp (pos.diag_nonneg (i := j))).1

omit [DecidableEq Y] [AddCommGroup Y] in
/-- A constant database weight charges exactly that multiple of the incoming trace. -/
theorem databaseWeight_const (k : ℝ) (ρ : Matrix (W × Database X Y) (W × Database X Y) ℂ) :
    databaseWeight (fun _ => k) ρ = k * ρ.trace.re := by
  simp [databaseWeight, Matrix.trace, Complex.re_sum, Finset.mul_sum]

omit [AddCommGroup Y] in
/-- A real diagonal score agrees with the runtime potential of its square-root factor. -/
theorem ofReal_databaseWeight_eq_potential (w : Database X Y → ℝ) (hw : ∀ db, 0 ≤ w db)
    (ρ : Matrix (W × Database X Y) (W × Database X Y) ℂ) :
    ENNReal.ofReal (databaseWeight w ρ) =
      QuantumRuntime.potential (diagonal fun db => (√(w db) : ℂ)) ρ := by
  classical
  rw [QuantumRuntime.potential_eq, diagonal_conjTranspose, diagonal_mul_diagonal,
    ← diagonal_one, diagonal_kronecker_diagonal]
  congr 1
  simp only [databaseWeight, Matrix.trace, Complex.re_sum, diag_apply, diagonal_mul,
    Pi.star_apply, Complex.star_def, Complex.conj_ofReal, one_mul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (hw _), Complex.re_ofReal_mul]

/-- Expected diagonal weight after the actual basis-read instrument at a uniformly
selected address. The weight can depend on both the nonce and the complete answer. -/
noncomputable def freshReadWeight (addr : R → X) (w : R → Y → Database X Y → ℝ)
    (ρ : Matrix (W × Database X Y) (W × Database X Y) ℂ) : ℝ :=
  𝔼 r, ∑ y, databaseWeight (w r y) (((compressedRuntime X Y).run₂ .instruments
    (QComp.callBasis () W (addr r, 0) (fun p _ => p.2))).branch y ρ)

private def outer (v : W × Database X Y → ℂ) := vecMulVec v (star v)

omit [DecidableEq Y] [AddCommGroup Y] in
private theorem weight_outer (w : Database X Y → ℝ) (v : W × Database X Y → ℂ) :
    databaseWeight w (outer v) = ∑ e, ∑ db, w db * ‖v (e, db)‖ ^ 2 := by
  simp [databaseWeight, outer, vecMulVec_apply, Pi.star_apply, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Fintype.sum_prod_type]
  norm_cast

omit [DecidableEq Y] [AddCommGroup Y] in
private theorem weight_sum {I : Type} [Fintype I] (w : Database X Y → ℝ)
    (ρ : I → Matrix (W × Database X Y) (W × Database X Y) ℂ) :
    databaseWeight w (∑ i, ρ i) = ∑ i, databaseWeight w (ρ i) := by
  simp only [databaseWeight, Matrix.sum_apply, Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_comm

private theorem readWeight_sum {I : Type} [Fintype I] (addr : R → X)
    (w : R → Y → Database X Y → ℝ) (ρ : I → Matrix (W × Database X Y) (W × Database X Y) ℂ) :
    freshReadWeight addr w (∑ i, ρ i) = ∑ i, freshReadWeight addr w (ρ i) := by
  unfold freshReadWeight
  simp_rw [map_sum, weight_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Y)) (t := (Finset.univ : Finset I))]
  rw [Finset.expect_sum_comm]

private theorem branch_outer (x : X) (y : Y) (v : W × Database X Y → ℂ) :
    ((compressedRuntime X Y).run₂ .instruments (QComp.callBasis () W (x, 0)
        (fun p _ => p.2))).branch y (outer v) =
      outer (((1 : Matrix W W ℂ) ⊗ₖ compressedBasisReadBlock x y) *ᵥ v) := by
  rw [branch_compressedBasisRead_eq_conj, MatrixMap.conj_apply, outer, mul_vecMulVec,
    vecMulVec_mul, ← star_mulVec]
  rfl

private theorem readWeight_outer (addr : R → X) (w : R → Y → Database X Y → ℝ)
    (v : W × Database X Y → ℂ) :
    freshReadWeight addr w (outer v) =
      𝔼 r, ∑ e : W, ∑ t : Rest (Y := Y) (addr r), ∑ y, ∑ u,
        w r y (restoreAt (addr r) t u) *
          ‖readBranch 0 y (fibre (Function.curry v) e (addr r) t) u‖ ^ 2 := by
  unfold freshReadWeight
  apply Finset.expect_congr rfl
  intro r _
  simp only [branch_outer (W := W) (addr r) _ v, weight_outer]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  let x := addr r
  have split (y : Y) :
      (∑ db, w r y db *
        ‖(((1 : Matrix W W ℂ) ⊗ₖ compressedBasisReadBlock x y) *ᵥ v) (e, db)‖ ^ 2) =
      ∑ t : Rest (Y := Y) x, ∑ u, w r y (restoreAt x t u) *
        ‖readBranch 0 y (fibre (Function.curry v) e x t) u‖ ^ 2 := by
    rw [← (Equiv.funSplitAt x (Option Y)).symm.sum_comp (fun db => w r y db *
      ‖(((1 : Matrix W W ℂ) ⊗ₖ compressedBasisReadBlock x y) *ᵥ v) (e, db)‖ ^ 2),
      Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => by
      rw [fibre_block]
  exact (Finset.sum_congr rfl fun y _ => split y).trans Finset.sum_comm

private theorem mixed_le (addr : R → X) (w : R → Y → Database X Y → ℝ) (prior : Database X Y → ℝ)
    (pure_le : ∀ v : W × Database X Y → ℂ,
      freshReadWeight addr w (outer v) ≤ databaseWeight prior (outer v))
    {ρ : Matrix (W × Database X Y) (W × Database X Y) ℂ} (positive : ρ.PosSemidef) :
    freshReadWeight addr w ρ ≤ databaseWeight prior ρ := by
  classical
  obtain ⟨T, hT⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp positive.nonneg
  let ket j a := star (T j a)
  have eq : ρ = ∑ j, outer (ket j) := by
    ext a b
    rw [hT]
    simp [outer, ket, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      vecMulVec_apply, Pi.star_apply]
  rw [eq, readWeight_sum, weight_sum]
  exact Finset.sum_le_sum fun j _ => pure_le (ket j)

variable [Nonempty R]

omit [DecidableEq Y] [AddCommGroup Y] [Fintype R] [Nonempty R] in
private theorem fibre_sum_prior (addr : R → X) (prior : Database X Y → ℝ)
    (v : W × Database X Y → ℂ) (r : R) (e : W) :
    (∑ t : Rest (Y := Y) (addr r), ∑ u, prior (restoreAt (addr r) t u) *
      ‖fibre (Function.curry v) e (addr r) t u‖ ^ 2) =
      ∑ db, prior db * ‖v (e, db)‖ ^ 2 := by
  rw [← (Equiv.funSplitAt (addr r) (Option Y)).symm.sum_comp (fun db => prior db * ‖v (e, db)‖ ^ 2),
    Fintype.sum_prod_type_right]
  rfl

private theorem pure_gain (addr : R → X) (w : R → Y → Database X Y → ℝ)
    (prior : Database X Y → ℝ) (k : ℝ)
    (cell : ∀ r (t : Rest (Y := Y) (addr r)) (v : Option Y → ℂ),
      (∑ y, ∑ u, w r y (restoreAt (addr r) t u) * ‖readBranch 0 y v u‖ ^ 2) ≤
      (∑ u, prior (restoreAt (addr r) t u) * ‖v u‖ ^ 2) + k * ∑ y, ‖v (some y)‖ ^ 2)
    (v : W × Database X Y → ℂ) :
    freshReadWeight addr w (outer v) ≤ databaseWeight prior (outer v) +
      k * signingOccupiedMass (fun _ : W => addr) (Function.curry v) := by
  rw [readWeight_outer, weight_outer]
  refine (Finset.expect_le_expect fun r _ => Finset.sum_le_sum fun e _ =>
    Finset.sum_le_sum fun t _ => cell r t (fibre (Function.curry v) e (addr r) t)).trans_eq ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, fibre_sum_prior, Finset.expect_add_distrib,
    Fintype.expect_const, ← Finset.mul_expect]
  congr 2
  rw [Fintype.expect_eq_sum_div_card, signingOccupiedMass, Finset.sum_comm]
  simp_rw [sum_filled]

/-- A per-cell signing inequality with occupied-mass coefficient `k` contracts
the real diagonal score plus unsigned occupancy at rate `k / card R` on every
positive mixed state. The addressed family is retired on all answer branches. -/
theorem freshReadWeight_add_occupancy_le (addr : R ↪ X) (mask : Finset X)
    (counted : ∀ r, addr r ∈ mask) (w : R → Y → Database X Y → ℝ)
    (prior : Database X Y → ℝ) (k : ℝ)
    (cell : ∀ r (t : Rest (Y := Y) (addr r)) (v : Option Y → ℂ),
      (∑ y, ∑ u, w r y ((Equiv.funSplitAt (addr r) (Option Y)).symm (u, t)) *
        ‖readBranch 0 y v u‖ ^ 2) ≤
      (∑ u, prior ((Equiv.funSplitAt (addr r) (Option Y)).symm (u, t)) * ‖v u‖ ^ 2) +
        k * ∑ y, ‖v (some y)‖ ^ 2)
    {ρ : Matrix (W × Database X Y) (W × Database X Y) ℂ} (positive : ρ.PosSemidef) :
    let rate := k / Fintype.card R
    freshReadWeight addr (fun r y db => w r y db +
      rate * occupiedCount (mask \ Finset.univ.map addr) db) ρ ≤
      databaseWeight (fun db => prior db + rate * occupiedCount mask db) ρ := by
  intro rate
  apply mixed_le _ _ _ _ positive
  intro v
  have gain := pure_gain addr w prior k cell v
  have retired := signingPostOccupancy_add_family_eq (fun _ : W => mask) (fun _ => addr)
    (fun _ r => counted r) (0 : Y) (Function.curry v)
  have after : freshReadWeight addr (fun _ _ => occupiedCount (mask \ Finset.univ.map addr))
      (outer v) = signingPostOccupancy (fun _ : W => mask \ Finset.univ.map addr)
        (fun _ => addr) 0 (Function.curry v) := readWeight_outer ..
  have priorOcc : databaseWeight (occupiedCount mask) (outer v) =
      occupancyMass (fun _ : W => mask) (Function.curry v) := weight_outer ..
  have decomp (g h : Database X Y → ℝ) (σ : Matrix (W × Database X Y) (W × Database X Y) ℂ) :
      databaseWeight (fun db => g db + rate * h db) σ =
        databaseWeight g σ + rate * databaseWeight h σ := by
    simp only [databaseWeight, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  simp only [freshReadWeight, decomp, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.expect_add_distrib, ← Finset.mul_expect]
  change freshReadWeight addr w (outer v) + rate * freshReadWeight addr _ (outer v) ≤ _
  rw [priorOcc, after, ← retired, mul_add, ← mul_assoc]
  have hk : rate * Fintype.card R = k := div_mul_cancel₀ _ (by positivity)
  rw [hk]
  linarith

/-- The live joint `κ`-score and its occupancy reserve contract on a fresh signing read.
Only the actual digest address is removed from forgery eligibility. -/
theorem freshReadWeight_kappaCoverage_le {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1) (parse : Y → View)
    (τ : ℝ) (n : ℕ)
    (d : Disclosures) (eligible mask : Finset X) (addr : R ↪ X) (counted : ∀ r, addr r ∈ mask)
    {ρ : Matrix (W × Database X Y) (W × Database X Y) ℂ} (positive : ρ.PosSemidef) :
    let rate := kappaReserve κ / (Fintype.card R : ℝ)
    freshReadWeight addr (fun r y db =>
      kappaDatabaseScore κ parse τ n (disclose d (parse y)) (eligible.erase (addr r)) db +
        rate * occupiedCount (mask \ Finset.univ.map addr) db) ρ ≤
      databaseWeight (fun db => kappaDatabaseScore κ parse τ (n + 1) d eligible db +
        rate * occupiedCount mask db) ρ := by
  apply freshReadWeight_add_occupancy_le addr mask counted _ _ (kappaReserve κ) _ positive
  intro r t v
  exact fibre_score_le hκ parse τ n d eligible (addr r) t 0 v

/-- The live candidate score and its occupancy reserve contract on a fresh signing
read. Only the actual digest address is removed from forgery eligibility. -/
theorem freshReadWeight_coverage_le (parse : Y → View) (τ : ℝ) (n : ℕ)
    (d : Disclosures) (eligible mask : Finset X) (addr : R ↪ X) (counted : ∀ r, addr r ∈ mask)
    {ρ : Matrix (W × Database X Y) (W × Database X Y) ℂ} (positive : ρ.PosSemidef) :
    let rate := 5 / (Fintype.card R : ℝ)
    freshReadWeight addr (fun r y db =>
      databaseScore parse τ n (disclose d (parse y)) (eligible.erase (addr r)) db +
        rate * occupiedCount (mask \ Finset.univ.map addr) db) ρ ≤
      databaseWeight (fun db => databaseScore parse τ (n + 1) d eligible db +
        rate * occupiedCount mask db) ρ := by
  simpa only [kappaDatabaseScore_one_apply, kappaReserve_one] using
    freshReadWeight_kappaCoverage_le ⟨one_pos, le_rfl⟩ parse τ n d eligible mask addr counted
      positive

/-- Under a ceiling on every successor mean, scoring the actual fresh signing
posts contracts the scaled `κ`-mean together with the retired occupancy reserve. -/
theorem freshReadWeight_kappaMean_le {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1) (parse : Y → View) (n : ℕ)
    (d : Disclosures) (bound : ℝ)
    (hb : 0 < bound) (cap : ∀ y, meanCandidatePotential parse n (disclose d (parse y)) ≤ bound)
    (mask : Finset X) (addr : R ↪ X) (counted : ∀ r, addr r ∈ mask)
    {ρ : Matrix (W × Database X Y) (W × Database X Y) ℂ} (positive : ρ.PosSemidef) :
    let rate := kappaReserve κ * bound / Fintype.card R
    freshReadWeight addr (fun _ y db =>
      scaledKappaScore κ bound (meanCandidatePotential parse n (disclose d (parse y))) +
        rate * occupiedCount (mask \ Finset.univ.map addr) db) ρ ≤
      databaseWeight (fun db =>
        scaledKappaScore κ bound (meanCandidatePotential parse (n + 1) d) +
          rate * occupiedCount mask db) ρ := by
  apply freshReadWeight_add_occupancy_le addr mask counted _ _ (kappaReserve κ * bound) _
    positive
  intro _ _ v
  simpa only [readMass, Finset.sum_singleton, Finset.mul_sum] using
    meanCandidatePotential_scaledKappa_read_le hκ parse n d bound hb cap 0 v

/-- Under a ceiling on every successor mean, scoring the actual fresh signing
posts contracts the scaled mean together with the retired occupancy reserve. -/
theorem freshReadWeight_mean_le (parse : Y → View) (n : ℕ) (d : Disclosures) (bound : ℝ)
    (hb : 0 < bound) (cap : ∀ y, meanCandidatePotential parse n (disclose d (parse y)) ≤ bound)
    (mask : Finset X) (addr : R ↪ X) (counted : ∀ r, addr r ∈ mask)
    {ρ : Matrix (W × Database X Y) (W × Database X Y) ℂ} (positive : ρ.PosSemidef) :
    let rate := 5 * bound / Fintype.card R
    freshReadWeight addr (fun _ y db =>
      scaledCoverageScore bound (meanCandidatePotential parse n (disclose d (parse y))) +
        rate * occupiedCount (mask \ Finset.univ.map addr) db) ρ ≤
      databaseWeight (fun db => scaledCoverageScore bound (meanCandidatePotential parse (n + 1) d) +
        rate * occupiedCount mask db) ρ := by
  simpa only [scaledKappaScore_one_left, kappaReserve_one] using
    freshReadWeight_kappaMean_le ⟨one_pos, le_rfl⟩ parse n d bound hb cap mask addr counted
      positive

/-- The backward overflow score and the unsigned occupancy reserve contract
across the full fresh signing instrument, including guard-crossing answers. -/
theorem freshReadWeight_overflow_le (enc : Y ≃ HashOutput) (n : ℕ) (d : Disclosures)
    (mask : Finset X) (addr : R ↪ X) (counted : ∀ r, addr r ∈ mask)
    {ρ : Matrix (W × Database X Y) (W × Database X Y) ℂ} (positive : ρ.PosSemidef) :
    let rate := 5 / (Fintype.card R : ℝ)
    freshReadWeight addr (fun _ y db =>
      coverageScore (overflowProbability enc n (disclose d (MessageDigest.parse (enc y)))) +
        rate * occupiedCount (mask \ Finset.univ.map addr) db) ρ ≤
      databaseWeight (fun db => coverageScore (overflowProbability enc (n + 1) d) +
        rate * occupiedCount mask db) ρ := by
  apply freshReadWeight_add_occupancy_le addr mask counted _ _ 5 _ positive
  intro _ _ v
  simpa only [readMass, Finset.sum_singleton, Finset.mul_sum] using
    overflowProbability_read_le enc n d 0 v

end SLHDSA.SHAKE128s.AdaptiveFors

/-! ## Order and linearity of the diagonal weight -/

namespace SLHDSA.SHAKE128s.AdaptiveFors

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] {W : QReg}

/-- A pointwise larger diagonal score has at least the weight on a positive state. -/
theorem databaseWeight_mono {w v : Database X Y → ℝ} (le : ∀ db, w db ≤ v db)
    {ρ : Matrix (W × Database X Y) (W × Database X Y) ℂ} (pos : ρ.PosSemidef) :
    databaseWeight w ρ ≤ databaseWeight v ρ :=
  Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (le _) (Complex.nonneg_iff.mp (pos.diag_nonneg (i := j))).1

/-- The zero operator carries no database weight. -/
@[simp]
theorem databaseWeight_zero (w : Database X Y → ℝ) :
    databaseWeight w (0 : Matrix (W × Database X Y) (W × Database X Y) ℂ) = 0 := by
  simp [databaseWeight]

/-- The database weight of a sum of scores is the sum of their weights. -/
theorem databaseWeight_add (w v : Database X Y → ℝ)
    (ρ : Matrix (W × Database X Y) (W × Database X Y) ℂ) :
    databaseWeight (fun db => w db + v db) ρ = databaseWeight w ρ + databaseWeight v ρ := by
  simp only [databaseWeight, add_mul, Finset.sum_add_distrib]

/-- The database weight of a scaled score is the scaled weight. -/
theorem databaseWeight_const_mul (k : ℝ) (w : Database X Y → ℝ)
    (ρ : Matrix (W × Database X Y) (W × Database X Y) ℂ) :
    databaseWeight (fun db => k * w db) ρ = k * databaseWeight w ρ := by
  simp only [databaseWeight, Finset.mul_sum, mul_assoc]

/-- The weight of a nonnegative score plus a nonnegative multiple of another nonnegative score is
the potential of the first square-root factor plus the multiple of the potential of the second. -/
theorem ofReal_databaseWeight_add_mul [DecidableEq Y] (w v : Database X Y → ℝ) (hw : ∀ db, 0 ≤ w db)
    (hv : ∀ db, 0 ≤ v db) {k : ℝ} (hk : 0 ≤ k)
    {ρ : Matrix (W × Database X Y) (W × Database X Y) ℂ} (pos : ρ.PosSemidef) :
    ENNReal.ofReal (databaseWeight (fun db => w db + k * v db) ρ) =
      QuantumRuntime.potential (diagonal fun db => (√(w db) : ℂ)) ρ +
        ENNReal.ofReal k * QuantumRuntime.potential (diagonal fun db => (√(v db) : ℂ)) ρ := by
  have split : databaseWeight (fun db => w db + k * v db) ρ =
      databaseWeight w ρ + k * databaseWeight v ρ := by
    simp only [databaseWeight, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [split, ENNReal.ofReal_add (databaseWeight_nonneg w hw pos)
      (mul_nonneg hk (databaseWeight_nonneg v hv pos)), ENNReal.ofReal_mul hk,
    ofReal_databaseWeight_eq_potential w hw, ofReal_databaseWeight_eq_potential v hv]

end SLHDSA.SHAKE128s.AdaptiveFors
