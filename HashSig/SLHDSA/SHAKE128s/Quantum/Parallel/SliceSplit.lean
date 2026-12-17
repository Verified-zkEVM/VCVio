/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SliceForgery
import all VCVio.Quantum.Oracle.Compressed.TotalTable
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.RunBudget

/-!
# Disjoint terminal accounting on the projected execution

Assign every covered row to the existing FORS measurement. The remaining
term contains only uncovered rows of the joint verifier event. Total-table
support justifies this partition through each projected batch.
-/

public section
open Quantum Matrix MeasureTheory OracleComp OracleSpec
open scoped ENNReal ComplexOrder Kronecker
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumRuntime QuantumComp ForsCoverage SLHDSA.SHAKE128s.CanonicalGraph

variable {B : ℕ} {D : Finset Bytes} {A : QReg}
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D) (setup : Setup)
local notation "DB" => Database D DigestBits
local notation "Addr" => QuantumGame.Address B

/-- The part of the verifier event left after fresh FORS coverage is charged. -/
@[expose] noncomputable def uncoveredTest (D : Finset Bytes) : Terminal D :=
  rowTest fun F y h log => jointEvent setup D F y h log && !(coverageRow setup D F y h log)

private theorem split_leaf (y : Game.Forgery) (c : NonceCache) (h : List HashOutput)
    (log : Game.SigningLog) (ρ : SubState (A × DB)) (total : CompressedTotalTable ρ.matrix) :
    jointTest setup D A y c h log ρ.matrix =
      coverageTest setup D A y c h log ρ.matrix + uncoveredTest setup D A y c h log ρ.matrix := by
  classical
  obtain ⟨π, eq⟩ := compressedTotalTable_iff.mp total
  have hp : π.PosSemidef := by
    let K := compressAll D DigestBits *
      basisMatrix (Database.ofFun : (D → DigestBits) → DB)
    have b := (MatrixMap.isCP_conj ((1 : Matrix A A ℂ) ⊗ₖ K)ᴴ).posSemidef ρ.posSemidef
    unfold K at b
    rw [eq, compressTotalTable, MatrixMap.amplifyLeft_conj,
      ← LinearMap.comp_apply, ← MatrixMap.conj_mul,
      conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
      conjTranspose_compressAll_mul_basisMatrix_mul_self,
      one_kronecker_one, MatrixMap.conj_one] at b
    exact b
  unfold jointTest uncoveredTest
  rw [eq, rowTest_readsRows _ A y c h log π hp, coverageTest_readsRows setup A y c h log π hp,
    rowTest_readsRows _ A y c h log π hp, ← tsum_add]
  refine tsum_congr fun F => ?_
  by_cases cov : coverageRow setup D F y h log = true
  · have joint : jointEvent setup D F y h log = true := by
      unfold jointEvent
      exact decide_eq_true (Or.inr (Or.inr (Or.inr (of_decide_eq_true cov))))
    simp [joint, cov]
  · simp [cov]

/-- The split holds along all projected histories, with no assumption on the query caps. -/
theorem projected_joint_split (S : Finset Bytes) (p : Program B A)
    (c : NonceCache) (h : List HashOutput) (log : Game.SigningLog)
    (ρ : SubState (A × DB)) (total : CompressedTotalTable ρ.matrix) :
    graphRun inside setup S .projected (jointTest setup D) p c h log ρ.matrix =
      graphRun inside setup S .projected (coverageTest setup D) p c h log ρ.matrix +
      graphRun inside setup S .projected (uncoveredTest setup D) p c h log ρ.matrix := by
  induction p using QuantumComp.inductionOn generalizing c h log with
  | pure A y => exact split_leaf setup y c h log ρ total
  | primBind A o next ih =>
    let op := LocalSig.Interp.instruments o.val
    let out := fun test => ∑' z, graphRun inside setup S .projected test (next z) c h log
      ((op.frame DB).post ρ z).matrix
    change out (jointTest setup D) = out (coverageTest setup D) + out (uncoveredTest setup D)
    unfold out
    rw [← tsum_add]
    exact tsum_congr fun z => ih z c h log _ (total_frame op ρ total z)
  | queryBind A i E e next ih =>
    cases i with
    | inl k =>
      let input := ((SubInstrument.relabel e).frame DB).post ρ ()
      have kept := total_frame (A := A) (SubInstrument.relabel e) ρ total ()
      have b := ih () c h log _ (total_overlay inside setup h k E input kept)
      erw [overlayPost_eq_conj inside setup h k E input] at b
      exact b
    | inr m =>
      let out := fun test => withSigningNonce S c m.frame fun c' =>
        ∑' z : SigningResult, graphRun inside setup S .projected test (next z.2)
          c' (referenceLedger Addr (.inr m) z h) (log ++ [⟨m, z.2⟩])
          (deferredPortPost inside setup (.inr m) E e c' h ρ z).matrix
      change out (jointTest setup D) = out (coverageTest setup D) + out (uncoveredTest setup D)
      unfold out
      rw [← withSigningNonce_add]
      apply congrArg (withSigningNonce S c m.frame)
      funext c'
      rw [← tsum_add]
      exact tsum_congr fun z => ih z.2 _ _ _ _ (total_sign inside setup m E e c' h ρ total z)

/-- Only the uncovered verifier term remains alongside the certified FORS mean. -/
theorem meanGraph_joint_split (p : PublicKey → Program B A) (initial : SubState A) :
    meanGraph p initial .projected jointTest =
      meanMass p initial + meanGraph p initial .projected uncoveredTest := by
  rw [← meanGraph_projected_coverage]
  unfold meanGraph
  simp only [lintegral_evalDist_eq_tsum]
  rw [← tsum_add]
  refine tsum_congr fun z => ?_
  rw [← mul_add]
  apply congrArg (_ * ·)
  let s : Setup := ⟨z.1.1, z.1.2, z.2⟩
  let prog := p s.pk
  exact projected_joint_split (inside s.pk prog) s (frames prog) prog (fun _ => none)
    [] [] _ (compressedTotalTable_prod_init initial)

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
