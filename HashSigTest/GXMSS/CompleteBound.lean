/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Security.Unforgeability
import all HashSigTest.GXMSS.SplicedView
import HashSigTest.GXMSS.FilteredView

/-! # Exact and relaxed complete-tree coefficients

At height three with two chains and radix four, the exact positive-position
coefficients are 48 for preimage resistance and 144 for undetectability. The separate
power-of-two relaxation uses 64 and 256. A signing interaction at epoch three checks that
the first request consumes the epoch on both success and refusal. Replaying a successful
signature loses the strong game. The same test fixture wins after a refused first request.
-/

public section

namespace GXMSS.CompleteBoundTest

open ENNReal Unforgeability

/-- Evaluating the numerical bound isolates each exact and relaxed chain coefficient. -/
theorem coefficients :
    reductionBound 3 2 2 0 0 0 0 0 1 = 48 ∧
    reductionBound 3 2 2 0 0 0 0 1 0 = 144 ∧
    powerOfTwoReductionBound 3 2 2 0 0 0 0 0 1 = 64 ∧
    powerOfTwoReductionBound 3 2 2 0 0 0 0 1 0 = 256 := by
  norm_num [reductionBound, powerOfTwoReductionBound]

/-- Distinct height, width and chain count exercise their order in both bounds. -/
private theorem mixed_coefficients :
    reductionBound 4 3 2 1 2 4 8 3 2 = 5167 ∧
    powerOfTwoReductionBound 4 3 2 1 2 4 8 3 2 = 6671 := by
  norm_num [reductionBound, powerOfTwoReductionBound]

/-- Eight epochs, each with two chains of three positive steps, use 48 chain targets.
The fifteen tree nodes bring the Merkle budget to 63. The paper allows 128. -/
private theorem merkle_targets {PP T X H : Type} (P : HashInstance PP T X H 3 2 2) :
    (GXMSS.Reductions.merkleTcrProblem P).numTargets = 63 ∧ 2 * 2^3 * 2 * 2^2 = 128 := by
  exact ⟨rfl, by decide⟩

/-- A height-zero tree with no chains still registers its root. The positive-chain
hypothesis on the comparison with the paper budget is necessary. -/
private theorem zero_chains {PP T X H : Type} (P : HashInstance PP T X H 0 0 0) :
    (GXMSS.Reductions.merkleTcrProblem P).numTargets = 1 ∧ 2 * 2^0 * 0 * 2^0 = 0 := by
  exact ⟨rfl, by decide⟩

open SyncSignatureAlg IncomparableEncoding OracleComp OracleSpec
open IntervalMerkle SplicedViewProbe FilteredViewProbe

private def replay (firstMsg : Bool) : UnforgeableAdversary unifSpec (GXMSS.PublicKey Unit Bool)
    (Fin 8) Bool (GXMSS.Signature Unit Bool 3 1) where
  forge _ := do
    let s ← signingQuery 3 firstMsg
    let repeatAnswer ← signingQuery 3 true
    pure (3, !repeatAnswer.isSome, s.getD ⟨(), fun _ => false, fun _ => false⟩)

/-- The 23-target fixture meets the capacity hypothesis with equality. Selecting exactly 23
slots or the paper's 32 slots preserves the experiment with a refused first signing request. -/
private theorem exact_and_paper_capacity :
    TweakableHash.SM_DT_TCR_Experiment
        (Interval.Unforgeability.merkleTargetCollisionAdversaryAtCapacity
          hash lowEncoding 1 (Interval.full 3) (replay false) 23) =
      TweakableHash.SM_DT_TCR_Experiment
        (Interval.Unforgeability.merkleTargetCollisionAdversaryAtCapacity
          hash lowEncoding 1 (Interval.full 3) (replay false) 32) := by
  rw [Interval.Unforgeability.merkleTargetCollisionAdversaryAtCapacity_experiment_eq
        _ _ _ _ _ (capacity := 23) (by decide),
      Interval.Unforgeability.merkleTargetCollisionAdversaryAtCapacity_experiment_eq
        _ _ _ _ _ (capacity := 32) (by decide)]

private def firstAnswer (firstMsg : Bool) (sk : GXMSS.SecretKey Unit Bool 3 1) :
    Option (GXMSS.Signature Unit Bool 3 1) :=
  if firstMsg then some (GXMSS.signatureOfWord hash sk 3 (fun _ => 0, ())) else none

private def expectedView (pk : GXMSS.PublicKey Unit Bool) (sk : GXMSS.SecretKey Unit Bool 3 1)
    (firstMsg : Bool) : ExperimentResult (GXMSS.PublicKey Unit Bool) (Fin 8) Bool
      (GXMSS.Signature Unit Bool 3 1) :=
  let ans := firstAnswer firstMsg sk
  (pk, (3, true, ans.getD ⟨(), fun _ => false, fun _ => false⟩),
    Function.update emptyHistory 3 (some (firstMsg, ans)))

/-- The repeat receives no signature. The history retains the first response at the epoch. -/
private theorem repeated_view (pk : GXMSS.PublicKey Unit Bool) (sk : GXMSS.SecretKey Unit Bool 3 1)
    (firstMsg : Bool) :
    (GXMSS.scheme hash lowEncoding 1).interactionWithKeys (replay firstMsg) pk sk =
      (do
        let _ ← ($ᵗ Unit : ProbComp Unit)
        pure (expectedView pk sk firstMsg)) := by
  cases firstMsg <;> rfl

/-- The full-range game accepts the fallback after refusal and rejects an exact replay. -/
private theorem replay_result (firstMsg : Bool) :
    (GXMSS.Interval.intervalScheme hash lowEncoding 1 (Interval.full 3)).strongUnforgeableExperiment
      (replay firstMsg) = (do
        let _ ← GXMSS.sampleStarts Bool 3 1
        let _ ← ($ᵗ Unit : ProbComp Unit)
        pure (!firstMsg)) := by
  rw [GXMSS.Interval.strongUnforgeableExperiment_full]
  unfold strongUnforgeableExperiment
  rw [interaction_eq_keygen_bind]
  simp only [repeated_view, map_bind, map_pure]
  change ((GXMSS.keygen hash) >>= _) = _
  simp only [GXMSS.keygen, show hash.thf.seedGen = pure () from rfl, pure_bind, bind_assoc]
  apply bind_congr
  intro starts
  apply bind_congr
  intro r
  cases firstMsg
  · simp [expectedView, firstAnswer, strongValid, strongFresh, Function.update, GXMSS.scheme,
      GXMSS.verify, lowEncoding]
    rfl
  · simp [expectedView, firstAnswer, strongValid, strongFresh, Function.update]

end GXMSS.CompleteBoundTest
