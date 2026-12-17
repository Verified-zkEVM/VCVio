/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.ProjectedReference
public import VCVio.Quantum.Comp.HistoryTraceLoss
import VCVio.Quantum.Foundations.ProjectedDisagreement

/-!
# Surviving trace of the projected reference

A direct call discards exactly the weight outside the current good projector.
A signing call preserves trace even when several digest branches report the
same signing result. Summing the direct losses at their actual arrivals gives
the exact missing mass of the reference when local operations preserve trace.
-/

public section

open Quantum Matrix SLHDSA.SHAKE128s.CanonicalGraph SLHDSA.SHAKE128s.ForsCoverage
open scoped ENNReal Kronecker ComplexOrder

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumRuntime

variable (D : Finset Bytes) {X : Type} [Fintype X] [DecidableEq X] (address : X → D)

/-- Direct requests pay the weight outside the ledger's good subspace.
Signing requests have zero loss. -/
@[expose]
noncomputable def projectedLoss (X : Type) [Fintype X] [DecidableEq X] (setup : Setup)
    (served : List HashOutput) (i : (referenceSpec X).Port)
    (ρ : Matrix ((referenceSpec X).In i × Database D DigestBits)
      ((referenceSpec X).In i × Database D DigestBits) ℂ) : ℝ≥0∞ :=
  if referenceDirect X i then potential (1 - goodProjector (projectedTargets D setup served)) ρ
  else 0

/-- The open overlay is isometric after projection. -/
theorem projectedLoss_add_direct_trace (setup : Setup) (served : List HashOutput)
    {ρ : Matrix ((X × DigestBits) × Database D DigestBits)
      ((X × DigestBits) × Database D DigestBits) ℂ} (hp : ρ.PosSemidef) :
    potential (1 - goodProjector (projectedTargets D setup served)) ρ +
      ENNReal.ofReal (MatrixMap.conj (projectedDirectKraus D address setup served) ρ).trace.re =
      ENNReal.ofReal ρ.trace.re := by
  set G := (1 : Matrix (X × DigestBits) (X × DigestBits) ℂ) ⊗ₖ
    goodProjector (projectedTargets D setup served)
  have hg : IsStarProjection G := isStarProjection_one_kronecker_goodProjector _
  have hk := conjTranspose_projectedDirectKraus_mul_self D address setup served
  rw [MatrixMap.trace_conj_apply, hk,
    potential_one_sub_eq (isStarProjection_goodProjector _),
    ← ENNReal.ofReal_add (MatrixMap.re_trace_mul_nonneg hg.one_sub hp)
      (MatrixMap.re_trace_mul_nonneg hg hp), ← Complex.add_re, ← Matrix.trace_add,
    ← Matrix.add_mul, sub_add_cancel, Matrix.one_mul]

private theorem trace_sum_of_lossless {A B R : Type*} [Fintype A] [Fintype B]
    {T : SubInstrument A B R} (ht : T.Lossless) {ρ : Matrix A A ℂ} (hp : ρ.PosSemidef) :
    ∑' b, ENNReal.ofReal (((T.branch b) ρ).trace.re) = ENNReal.ofReal ρ.trace.re := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun b => T.trace_re_branch_apply_nonneg b hp)
    (T.isCPTNIFamily.summable_trace_re_apply hp), ← T.isCPTNIFamily.re_tsum_trace_apply,
    ht.tsum_trace_eq]

/-- Each step accounts for its entire input trace between the surviving
outcomes and the direct projection loss. -/
theorem projectedLoss_add_trace (setup : Setup) (memo : Bytes → Digest)
    (served : List HashOutput) (i : (referenceSpec X).Port)
    (ρ : Matrix ((referenceSpec X).In i × Database D DigestBits)
      ((referenceSpec X).In i × Database D DigestBits) ℂ) (hp : ρ.PosSemidef) :
    projectedLoss D X setup served i ρ +
      ∑' r, ENNReal.ofReal (((projectedSteps D address setup memo served i).branch r ρ).trace.re) =
    ENNReal.ofReal ρ.trace.re := by
  cases i with
  | inr request =>
    simp only [projectedLoss, referenceDirect_inr, Bool.false_eq_true, ↓reduceIte, zero_add,
      projectedSteps_inr]
    exact trace_sum_of_lossless (signStep_lossless D setup memo request) hp
  | inl u =>
    cases u
    simp only [projectedLoss, referenceDirect_inl, ite_true, projectedSteps_kraus,
      projectedKraus_inl]
    change potential _ ρ + (∑' _ : Unit, ENNReal.ofReal
      (MatrixMap.conj (projectedDirectKraus D address setup served) ρ).trace.re) = _
    rw [tsum_fintype, Fintype.sum_unique]
    exact projectedLoss_add_direct_trace D address setup served hp

/-- The accumulated direct projection loss and the surviving terminal mass sum
to the starting trace. The signing schedule may depend on previous results. -/
theorem projectedLoss_add_terminal_trace (setup : Setup) (memo : Bytes → Digest)
    {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    {x : QuantumComp L (referenceSpec X) Z A} (hx : x.Lossless I)
    (served : List HashOutput) {ρ : Matrix (A × Database D DigestBits)
      (A × Database D DigestBits) ℂ} (hp : ρ.PosSemidef) :
    historyArrivalWeight (D := QReg.of (Database D DigestBits)) I (fun _ _ h => h)
        (referenceLedger X) (SubState.basis Database.empty)
        (projectedSteps D address setup memo) (projectedLoss D X setup) x served ρ +
      ∑' b, ENNReal.ofReal ((runWithRuntimeHistory (D := QReg.of (Database D DigestBits)) I
        (fun _ _ h => h) (referenceLedger X) (SubState.basis Database.empty)
        (projectedSteps D address setup memo) x served).branch b ρ).trace.re =
      ENNReal.ofReal ρ.trace.re :=
  historyArrivalWeight_add_trace_eq (D := QReg.of (Database D DigestBits)) I (fun _ _ h => h)
    (referenceLedger X) (SubState.basis Database.empty) (projectedSteps D address setup memo)
    (projectedLoss D X setup) (projectedLoss_add_trace D address setup memo) hx served hp

end SLHDSA.SHAKE128s.CanonicalOverlay
