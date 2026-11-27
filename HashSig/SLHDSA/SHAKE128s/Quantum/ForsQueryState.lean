/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.ForsUnionQuery
public import VCVio.Quantum.Comp.Potential
public import VCVio.Quantum.Oracle.Compressed.Equivalence
public import HashSig.SLHDSA.SHAKE128s.Quantum.CoverageTransport
public import VCVio.Quantum.Oracle.Overlay
import VCVio.Quantum.Foundations.TraceComparison
import all HashSig.SLHDSA.SHAKE128s.Quantum.ForsUnionQuery
import all HashSig.SLHDSA.SHAKE128s.Quantum.CoverageTransport
import all VCVio.Quantum.Oracle.Overlay

/-!
# The coverage score of a mixed database state

A diagonal potential counts eligible database contents without measuring the workspace
or the database. Framed local operations contract it. The vector bound for a compressed
query extends to the same potential on arbitrary positive semidefinite inputs, with
the charge scaled by the actual incoming trace.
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

variable [AddCommGroup Y]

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
  classical
  intro score
  let K : Matrix ((X × Y) × Database X Y) ((X × Y) × Database X Y) ℂ :=
    (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ score
  have diagonal_K :
      K = diagonal fun j => (√(databaseScore parse τ n d eligible j.2) : ℂ) := by
    dsimp only [K, score, databaseScoreFactor]
    rw [← diagonal_one, diagonal_kronecker_diagonal]
    simp
  have hscore db : 0 ≤ databaseScore parse τ n d eligible db := by
    unfold databaseScore
    exact (coverageScore_mem_Icc (unionProbability_mem_Icc ..)).1
  have eval (v : (X × Y) × Database X Y → ℂ) :
      (∑ j, ‖(K *ᵥ v) j‖ ^ 2) =
        ∑ j, databaseScore parse τ n d eligible j.2 * ‖v j‖ ^ 2 := by
    simp_rw [diagonal_K, mulVec_diagonal]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hscore j.2)]
  have hmean : 0 ≤ meanCandidatePotential parse n d :=
    Finset.expect_nonneg fun _ _ => (completionPotential_mem_Icc ..).1
  have bound := MatrixMap.rpow_inv_two_trace_conj_le_of_mulVec
    (K * compressedOracle X Y) K (12 * meanCandidatePotential parse n d)
    (mul_nonneg (by norm_num) hmean) (fun v => by
      rw [← mulVec_mulVec, eval, eval]
      exact unionScore_compressedOracle_mean_le parse τ n d eligible v) positive
  unfold QuantumRuntime.potential
  rw [branch_compressedQuery_apply, MatrixMap.amplifyLeft_conj]
  rw [MatrixMap.conj_mul, LinearMap.comp_apply] at bound
  exact bound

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
  intro score
  rw [QuantumRuntime.potential_queryStep (compressedRuntime X Y) score () E ports () ρ,
    compressedRuntime_step]
  have h := rpow_inv_two_databaseScorePotential_compressedQuery_le parse τ n d eligible
    (QuantumRuntime.posSemidef_callInput ports positive)
  dsimp only at h
  rw [QuantumRuntime.potential_callInput, QuantumRuntime.trace_callInput] at h
  exact h

/-! ## Local framing of a direct call -/

private theorem rpow_inv_two_potential_frame_bind_le
    {A B C W D U : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Fintype W] [Fintype D] [Fintype U]
    (K : Matrix U D ℂ) (rate : ℝ) (nonneg : 0 ≤ rate)
    (pre : SubInstrument A B Unit) (query : SubInstrument (B × D) (C × D) Unit)
    (post : SubInstrument C W Unit)
    (bound : ∀ {ρ : Matrix (B × D) (B × D) ℂ}, ρ.PosSemidef →
      (QuantumRuntime.potential K (query.branch () ρ)) ^ (2⁻¹ : ℝ) ≤
        (QuantumRuntime.potential K ρ) ^ (2⁻¹ : ℝ) +
          (ENNReal.ofReal (rate * ρ.trace.re)) ^ (2⁻¹ : ℝ))
    {ρ : Matrix (A × D) (A × D) ℂ} (positive : ρ.PosSemidef) :
    (QuantumRuntime.potential K (((pre.frame D).bind fun _ =>
      query.bind fun _ => post.frame D).branch () ρ)) ^ (2⁻¹ : ℝ) ≤
      (QuantumRuntime.potential K ρ) ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal (rate * ρ.trace.re)) ^ (2⁻¹ : ℝ) := by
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
  exact (ENNReal.rpow_le_rpow after (by norm_num)).trans ((bound hp).trans
    (add_le_add (ENNReal.rpow_le_rpow before (by norm_num))
      (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left trace nonneg)) (by norm_num))))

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
  intro score
  have hmean : 0 ≤ meanCandidatePotential parse n d :=
    Finset.expect_nonneg fun _ _ => (completionPotential_mem_Icc ..).1
  let R := compressedRuntime X Y
  let pre := SubInstrument.ofIsometry (prepare address overlay)
    (prepare_isometry address overlay)
  let post := decode address overlay
  let exposed : ((X × Y) × (Z × Y)) ≃ (X × Y) × (Z × Y) := Equiv.refl _
  let query := R.queryStep (A := QReg.of ((X × Y) × (Z × Y))) () (QReg.of (Z × Y)) exposed
  have eval : R.run₂ .instruments (overlayCall address overlay) =
      (pre.frame R.D).bind (fun _ => query.bind fun _ => post.frame R.D) := by
    unfold overlayCall
    rw [QuantumRuntime.run₂_act_bind]
    apply congrArg (fun k => (pre.frame R.D).bind k)
    funext r
    rw [QuantumRuntime.run₂_query_bind]
    apply congrArg (fun k => query.bind k)
    funext u
    change R.run₂ .instruments (QComp.act (A := QReg.of ((X × Y) × (Z × Y)))
      (B := QReg.of (Z × Y)) post) = post.frame R.D
    rw [QuantumRuntime.run₂_act, SubInstrument.bind_pure]
  rw [eval]
  have step {state : Matrix (((X × Y) × (Z × Y)) × Database X Y)
      (((X × Y) × (Z × Y)) × Database X Y) ℂ} (hs : state.PosSemidef) :=
    rpow_inv_two_databaseScorePotential_queryStep_le parse τ n d eligible
      (A := QReg.of ((X × Y) × (Z × Y))) (QReg.of (Z × Y)) exposed hs
  exact rpow_inv_two_potential_frame_bind_le score _ (mul_nonneg (by norm_num) hmean)
    pre query post step positive

end SLHDSA.SHAKE128s.AdaptiveFors

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open AdaptiveFors ForsCoverage ShareGame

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
  intro score
  have hmean : 0 ≤ meanCandidatePotential parse n d :=
    Finset.expect_nonneg fun _ _ => (completionPotential_mem_Icc ..).1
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
  refine rpow_inv_two_potential_frame_bind_le score _ (mul_nonneg (by norm_num) hmean)
    pre query post ?_ positive
  intro input hin
  exact rpow_inv_two_databaseScorePotential_overlayCall_le addr over parse τ n d eligible hin

end SLHDSA.SHAKE128s.CanonicalOverlay
