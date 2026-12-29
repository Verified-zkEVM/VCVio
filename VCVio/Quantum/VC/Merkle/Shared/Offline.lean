/-
Copyright (c) 2026 Quang Dao, Shared Merkle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Shared Merkle contributors
-/

module

public import VCVio.Quantum.VC.Merkle.Shared.Comparison
public import VCVio.Quantum.VC.Merkle.Shared.Collision

/-!
# Offline security of the shared extractor

Combine binding on the clean sector with collision weight and the two-batch comparison.
The localized rule supplies the IV implication for the public verifier.
-/

public section

open Quantum OracleSpec MerkleTreeHashing Matrix MeasureTheory
open scoped ENNReal Kronecker

namespace SharedMerkle.Localized
universe v w
variable {X Y LeafRole Msg Stmt Z : Type} {k plainLen dmax : ℕ}
  [Fintype X] [DecidableEq X] [Fintype Y] [LinearOrder Y] [AddCommGroup Y]
  [Fintype Msg] [LinearOrder Msg] [Fintype Z] [DecidableEq Z] [AddGroup Z]
  (enc : QueryEncoding X LeafRole Unit Msg Y)
  (role : Fin k → LeafRole)
  (rule : RoundShapeRule k plainLen dmax X Y Msg Stmt)
  (ivValid : ∀ (_hk : 1 ≤ k) (_s : Option Stmt) (_cm : RoundCm Msg Y plainLen)
      (σ : RoundShape dmax), PartialVec (roundLenOf plainLen σ) Msg → Bool)
  (hiv : RoundIVSound enc role rule ivValid)
  (code : TpDCode k (ShapedDm (roundShapedFamily k plainLen dmax enc role)) Z)

include hiv in
theorem offline_amplitude :
    ShapedOfflineExtractable.{v, w} (roundShapedFamily k plainLen dmax enc role)
      rule.toShapedRule (ivCheck enc role rule ivValid) (sharedCompressedVCOracle X Y)
      (multiExtract enc role (localizeIV enc rule)) code (fun t wVC _ qs =>
        SaltedMerkle.merkleOfflineAmplitudeError (Fintype.card Y) dmax t wVC qs) := by
  classical
  intro hk t qs wVC wME A W x claim ρ hx hw _
  let ME := multiExtract enc role (localizeIV enc rule)
  let R := (sharedCompressedVCOracle X Y).mixedExtractRuntime ME code
  let σ := fun p : Σ B, W B => R.jointPost .instruments x.liftOrdinary ρ p
  let Q := diagonal fun D : Database X Y => if D.CollisionFree then (0 : ℂ) else 1
  let a := fun p : Σ B, W B => ENNReal.ofReal (MatrixMap.conj
    ((1 : Matrix p.1 p.1 ℂ) ⊗ₖ Q) (σ p).matrix).trace.re
  let b := fun p => 4 * (((qs * (dmax + 1) : ℕ) : ℝ≥0∞) / Fintype.card Y) *
    ENNReal.ofReal (σ p).matrix.trace.re
  let chal := fun B y => shapedOfflineChallenger (roundShapedFamily k plainLen dmax enc role)
    rule.toShapedRule (ivCheck enc role rule ivValid) code hk qs (claim B y) B
  have hh := rpow_inv_two_tsum_le_of_le_add
    (t := fun p : Σ B, W B => (R.run₂ .instruments (chal p.1 p.2)).outcomeMeasure (σ p) {true})
    (a := a) (b := b) (fun p =>
      shaped_amplitude enc role rule ivValid hiv code hk qs (claim p.1 p.2) p.1 (σ p))
  have hrun : R.run .instruments x.liftOrdinary =
      ((sharedCompressedVCOracle X Y).withExtract ME code).coherent.toRuntime.run
        .instruments x := by
    unfold R SharedVCOracle.mixedExtractRuntime
    erw [QuantumRuntime.run_liftOrdinary]
  have hinit : R.init = (sharedCompressedVCOracle X Y).init := by
    simp only [R, SharedVCOracle.mixedExtractRuntime, EmulatedOracle.coherent]
    rfl
  have ha : ∑' p, a p ≤ SaltedMerkle.merkleOfflineBadError (Fintype.card Y) t wVC := by
    have h := shared_collision_le ME code t wVC x ρ hx hw
    simp only [a, σ, QuantumRuntime.matrix_jointPost, hrun, hinit]
    unfold QuantumRuntime.eventWeight at h
    convert h using 1
    rfl
  have hb : ∑' p, b p ≤ 4 * (((qs * (dmax + 1) : ℕ) : ℝ≥0∞) / Fintype.card Y) :=
    tsum_weighted_trace_le _ (R.tsum_jointPost_trace_le_one .instruments x.liftOrdinary ρ) _
  have hr : (4 : ℝ≥0∞) ^ (2⁻¹ : ℝ) = 2 := by
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal (2 ^ 2 : ℝ) by norm_num,
      ENNReal.ofReal_rpow_inv_two, Real.sqrt_sq (by norm_num)]
    norm_num
  unfold SaltedMerkle.merkleOfflineAmplitudeError
  apply le_min (R.outcomeLawWith_le_one .instruments (experiment x.liftOrdinary chal)
    ρ Sigma.snd {true})
  rw [evalDistMap_experiment_true_eq_tsum, ← ENNReal.rpow_natCast]
  apply (ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2)).mp
  refine hh.trans (add_le_add (ENNReal.rpow_le_rpow ha (by norm_num)) ?_)
  exact (ENNReal.rpow_le_rpow hb (by norm_num)).trans_eq (by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hr])

include hiv in
/-- Property P4 for the localized extractor and original opening verifier. -/
theorem offline_correct (kc : ℕ) :
    ShapedOfflineExtractable.{v, w} (roundShapedFamily k plainLen dmax enc role)
      rule.toShapedRule (ivCheck enc role rule ivValid) (sharedCompressedVCOracle X Y)
      (multiExtract enc role (localizeIV enc rule)) code
      (sharedMerkleErrors (Fintype.card Y) kc dmax).offline := by
  intro hk t qs wVC wME A W x claim ρ hx hw he
  exact (offline_amplitude enc role rule ivValid hiv code hk t qs wVC wME x claim ρ hx hw he).trans
    (SaltedMerkle.merkleOfflineAmplitudeError_le Fintype.card_pos dmax t wVC qs)

end SharedMerkle.Localized
