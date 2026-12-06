/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Occupancy
public import VCVio.Quantum.Comp.Potential
public import VCVio.Quantum.Oracle.Compressed.Equivalence
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Transport
public import VCVio.Quantum.Oracle.Overlay
import VCVio.Quantum.Foundations.TraceComparison
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.UnionQuery
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Occupancy
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Transport

/-!
# Coverage and occupancy of a mixed database state

Diagonal potentials measure coverage and occupancy of the database. The vector
bounds for a compressed query extend to mixed inputs and to the wire coverage
program’s direct port. Both charges scale with the incoming trace.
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

/-- Local decisions at a fixed ledger contract the sum of the coverage potentials.
Their branches may have different output registers. -/
theorem tsum_databaseScorePotential_frame_le {A R : Type*} [Fintype A]
    {B : R → Type*} [∀ r, Fintype (B r)] (step : DSubInstrument A R B)
    (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures) (eligible : Finset X)
    {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ} (positive : ρ.PosSemidef) :
    let score := databaseScoreFactor parse τ n d eligible
    (∑' r, QuantumRuntime.potential score ((step.frame (Database X Y)).branch r ρ)) ≤
      QuantumRuntime.potential score ρ :=
  QuantumRuntime.tsum_potential_frame_le _ step positive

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

/-- A diagonal factor for the number of occupied database cells in an address mask. -/
@[expose]
noncomputable def occupancyFactor (mask : Finset X) : Matrix (Database X Y) (Database X Y) ℂ :=
  diagonal fun db => (√(occupiedCount mask db) : ℂ)

/-- A compressed query can increase the expected number of occupied cells in
a fixed mask by at most the actual incoming trace. -/
theorem occupancyPotential_compressedQuery_le (mask : Finset X)
    {ρ : Matrix ((X × Y) × Database X Y) ((X × Y) × Database X Y) ℂ}
    (positive : ρ.PosSemidef) :
    let factor := occupancyFactor (Y := Y) mask
    QuantumRuntime.potential factor ((compressedQuery X Y).branch () ρ) ≤
      QuantumRuntime.potential factor ρ + ENNReal.ofReal ρ.trace.re := by
  classical
  intro factor
  let K := (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ factor
  have nonneg (db : Database X Y) : 0 ≤ occupiedCount mask db :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have eval (v : (X × Y) × Database X Y → ℂ) :
      (∑ j, ‖(K *ᵥ v) j‖ ^ 2) = ∑ j, occupiedCount mask j.2 * ‖v j‖ ^ 2 := by
    simpa only [K, factor, occupancyFactor] using
      sum_norm_sq_diagonal_mulVec (I := X × Y) (occupiedCount mask) nonneg v
  have bound := MatrixMap.trace_conj_le_of_mulVec (K * compressedOracle X Y) K
    (fun v => by
      rw [← mulVec_mulVec, eval, eval]
      simpa using occupancy_query_le_trace (E := Unit) (fun _ => mask) (fun _ => v)) positive
  unfold QuantumRuntime.potential
  rw [branch_compressedQuery_apply, MatrixMap.amplifyLeft_conj]
  rw [MatrixMap.conj_mul, LinearMap.comp_apply] at bound
  exact bound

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

/-! ## Local framing of a direct call -/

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
      scale (QuantumRuntime.potential K ρ) + charge ρ.trace.re := by
  let incoming := (pre.frame D).branch () ρ
  let outgoing := query.branch () incoming
  have hp := (pre.frame D).posSemidef_branch_apply () positive
  have hq := query.posSemidef_branch_apply () hp
  have after : QuantumRuntime.potential K ((post.frame D).branch () outgoing) ≤
      QuantumRuntime.potential K outgoing := by
    simpa [incoming, outgoing] using QuantumRuntime.tsum_potential_frame_le K post hq
  have before : QuantumRuntime.potential K incoming ≤ QuantumRuntime.potential K ρ := by
    simpa [incoming] using QuantumRuntime.tsum_potential_frame_le K pre positive
  have trace := (pre.frame D).trace_re_branch_apply_le () positive
  rw [SubInstrument.bind, DSubInstrument.branch_bind_unit, SubInstrument.bind,
    DSubInstrument.branch_bind_unit]
  exact (scale_mono after).trans ((bound hp).trans
    (add_le_add (scale_mono before) (charge_mono trace)))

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

end SLHDSA.SHAKE128s.AdaptiveFors

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open AdaptiveFors ForsCoverage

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
      scale (QuantumRuntime.potential factor ρ) + charge ρ.trace.re := by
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
  exact potential_frame_bind_le factor scale charge scale_mono charge_mono
    pre query post bound positive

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
