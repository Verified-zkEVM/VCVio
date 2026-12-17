/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsSigning
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.ProjectedPost
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.LiveBudget

/-!
# Projected FORS batches at a SHAKE-128s signing history

A single structural projection precedes the entire shared-database batch. Both the
message score and the unsigned occupancy reserve commute with this projection.
The direct port here is the base compressed oracle, with no public overrides.
-/

public section

open Quantum Matrix QuantumRuntime
open scoped ENNReal Kronecker ComplexOrder Matrix.Norms.L2Operator

namespace SLHDSA.SHAKE128s.CanonicalOverlay
open AdaptiveFors ForsCoverage

/-- Orthogonal projection cannot increase the trace of a positive semidefinite input. -/
theorem projection_trace_le {I : Type} [Fintype I]
    (G : Matrix I I ℂ) (hG : IsStarProjection G) {ρ : Matrix I I ℂ} (pos : ρ.PosSemidef) :
    (MatrixMap.conj G ρ).trace.re ≤ ρ.trace.re := by
  classical
  refine (MatrixMap.re_trace_conj_le G pos).trans ?_
  have hn := hG.norm_le
  have ht := pos.trace_re_nonneg
  have : ‖G‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg G]
  nlinarith

/-- The surviving substate of a base batch with a single structural projection
before the first slot. The caller retains all response and spectator registers. -/
@[expose] noncomputable def projectedBatchPost {D : Finset Bytes} (setup : Setup)
    (served : List HashOutput) (k : ℕ) {A : QReg} (E : QReg)
    (ports : A ≃ (Fin k → D × DigestBits) × E) (ρ : SubState (A × Database D DigestBits)) :
    SubState (((Fin k → D × DigestBits) × E) × Database D DigestBits) :=
  let G := (1 : Matrix A A ℂ) ⊗ₖ goodProjector (projectedTargets D setup served)
  let surviving : SubState (A × Database D DigestBits) := {
    matrix := MatrixMap.conj G ρ.matrix
    posSemidef := by
      rw [MatrixMap.conj_apply]
      exact ρ.posSemidef.mul_mul_conjTranspose_same _
    trace_re_le_one := (projection_trace_le G (isStarProjection_one_kronecker_goodProjector _)
      ρ.posSemidef).trans ρ.trace_re_le_one }
  ((compressedRuntime D DigestBits).batch.queryStep ((), k) E ports).post surviving ()

/-- At a separated public key, the actual served ledger and cache determine the
live score and unsigned mask. Projection followed by a batch pays a linear
width charge in each squared amplitude. The incoming state may have trace loss
and arbitrary correlations with the calling workspace. -/
theorem projected_fors_batch_le {κ : ℝ} (hκ : κ ∈ Set.Icc 0 1)
    {D S : Finset Bytes} (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (scope : SigningScope D setup.pk S) (c : NonceCache) (served : List HashOutput)
    (n k : ℕ) {A : QReg} (E : QReg) (ports : A ≃ (Fin k → D × DigestBits) × E)
    {ρ : Matrix (A × Database D DigestBits) (A × Database D DigestBits) ℂ}
    (pos : ρ.PosSemidef) :
    let G := (1 : Matrix A A ℂ) ⊗ₖ goodProjector (projectedTargets D setup served)
    let post := ((compressedRuntime D DigestBits).batch.queryStep ((), k) E ports).branch ()
      (MatrixMap.conj G ρ)
    let K := kappaDatabaseScoreFactor κ liveParse 2 n (servedDisclosures served)
      (messageEligible D setup.pk c)
    let O := occupancyFactor (Y := DigestBits) (scope.unsigned c)
    (potential K post) ^ (2⁻¹ : ℝ) ≤ (potential K ρ) ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal (6 * (1 + κ) * liveMean n served * k * ρ.trace.re)) ^ (2⁻¹ : ℝ) ∧
      potential O post ≤ potential O ρ + k * ENNReal.ofReal ρ.trace.re := by
  intro G post K O
  have hG : IsStarProjection G := isStarProjection_one_kronecker_goodProjector _
  have hp : (MatrixMap.conj G ρ).PosSemidef := by
    rw [MatrixMap.conj_apply]
    exact pos.mul_mul_conjTranspose_same _
  have ht := projection_trace_le G hG pos
  have contract (M : Matrix (Database D DigestBits) (Database D DigestBits) ℂ)
      (comm : Commute (goodProjector (projectedTargets D setup served)) M) :
      potential M (MatrixMap.conj G ρ) ≤ potential M ρ := by
    refine potential_conj_le_of_commute M G hG.norm_le ?_ pos
    unfold G
    rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul, comm.eq]
  constructor
  · have hK := commute_goodProjector_kappaDatabaseScoreFactor_messageEligible setup separated
      served c κ liveParse 2 n (servedDisclosures served) (D := D)
    refine (Batch.liveScore_queryStep_le liveParse 2 n (servedDisclosures served)
      (messageEligible D setup.pk c) hκ k E ports hp).trans (add_le_add
        (ENNReal.rpow_le_rpow (contract K hK) (by norm_num)) ?_)
    rw [liveMean_eq]
    have hm := meanCandidatePotential_nonneg liveParse n (servedDisclosures served)
    have hk := hκ.1
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left ht (by positivity))) (by norm_num)
  · have hO : Commute (goodProjector (projectedTargets D setup served)) O :=
      commute_goodProjector_occupancyFactor _ _ fun _ hx =>
        projectedTargets_eq_none_of_mem_messageCells setup separated served
          (scope.unsigned_subset_messageCells c hx)
    exact (Batch.occupancy_batch_queryStep (scope.unsigned c) k E ports hp).trans
      (add_le_add (contract O hO) (mul_le_mul_right (ENNReal.ofReal_le_ofReal ht) _))

/-- A projected base batch followed by a fresh call to the compiled signing port.
The score sums over the installed nonce and actual replies. Its entire right hand
side uses the state before projection. -/
theorem projected_batch_then_sign_le {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1)
    {B : ℕ} {D S : Finset Bytes} (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
    (setup : Setup) (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (scope : SigningScope D setup.pk S) (c : NonceCache) (served : List HashOutput)
    (n k : ℕ) {A : QReg} (E : QReg) (ports : A ≃ (Fin k → D × DigestBits) × E)
    (m : Message) (W : QReg)
    (e : (QReg.of ((Fin k → D × DigestBits) × E)) ≃ Unit × W) (f : scope.frames)
    (valid : m.frame = some f.val) (absent : c f.val = none)
    (hn : n ≤ 2 ^ 64) (live : servedLoadGuard served = false)
    (ρ : SubState (A × Database D DigestBits)) :
    let post := projectedBatchPost setup served k E ports ρ
    let addr := signingFamily setup.pk f.val (scope.raw f.val f.property)
    let eligible := messageEligible D setup.pk c
    let mask := scope.unsigned c
    let d := servedDisclosures served
    let K := kappaDatabaseScoreFactor κ liveParse 2 (n + 1) d eligible
    let O := occupancyFactor (Y := DigestBits) mask
    let rate := kappaGuardRate κ
    deferredSigningWeight inside setup m W e c served S f.val (signingDigestScore
      (fun r y db =>
        kappaDatabaseScore κ liveParse 2 n (disclose d (liveParse y)) (eligible.erase (addr r)) db +
          rate * occupiedCount (mask \ Finset.univ.map addr) db)) post ≤
      ((potential K ρ.matrix) ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal (6 * (1 + κ) * liveMean (n + 1) served * k * ρ.matrix.trace.re))
          ^ (2⁻¹ : ℝ)) ^ 2 +
        ENNReal.ofReal rate * (potential O ρ.matrix + k * ENNReal.ofReal ρ.matrix.trace.re) := by
  intro post addr eligible mask d K O rate
  have sign := (signingPortWeight_fresh_kappa_bounds inside setup m W e c served valid
    (scope.raw f.val f.property) hκ eligible mask (scope.signingFamily_mem_unsigned c f absent) S
    (scope.tape f.property) absent n hn live 2 post).1
  simp only [← liveParse_apply, ← kappaGuardRate_eq] at sign
  have hc : κ ∈ Set.Icc 0 1 := ⟨hκ.1.le, hκ.2⟩
  have nn db : 0 ≤ kappaDatabaseScore κ liveParse 2 (n + 1) d eligible db :=
    (kappaDatabaseScore_mem_Icc hc ..).1
  have split := ofReal_databaseWeight_add_mul
    (W := QReg.of ((Fin k → D × DigestBits) × E)) _ _
    nn (occupiedCount_nonneg mask)
    (kappaGuardRate_nonneg hκ.1) post.posSemidef
  have bound := projected_fors_batch_le hc setup separated scope c served (n + 1) k E ports
    ρ.posSemidef
  refine sign.trans (split.le.trans (add_le_add ?_ (mul_le_mul_right bound.2 _)))
  have sq (z : ℝ≥0∞) : z = (z ^ (2⁻¹ : ℝ)) ^ 2 := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  exact (sq (potential K post.matrix)).le.trans (pow_le_pow_left₀ (by positivity) bound.1 _)

end SLHDSA.SHAKE128s.CanonicalOverlay
