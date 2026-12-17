/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.TargetMean
import all HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SliceCanonical

/-!
# Parallel strong unforgeability of the SHAKE-128s wire scheme

The oracle work and depth caps apply to direct batches on every branch.
The signing cap counts classical requests, including failures and repeats.
All prices are explicit functions of these resources and proof parameters.
-/

public section
open Quantum
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open ForsCoverage RandomizerGate

variable {A : QReg} {B : ℕ} (p : PublicKey → Program B A) (initial : SubState A)

/-- A rational upper bound for the combined hidden and structural verifier cost. -/
@[expose] noncomputable def verifierAllowance (Q : ℕ) : ℝ≥0∞ :=
  2 * (2000000000000000001 / 10 ^ 18 / 2 ^ 128 * Q + 3824 / 2 ^ 128) +
    (3824 / 2 ^ 128 + 1 / 2 ^ 165)

/-- Work-depth forgery bound for a given projected FORS coverage estimate. -/
@[expose] noncomputable def forgeryBound (d Q s : ℕ) (coverage : ℝ≥0∞) : ℝ≥0∞ :=
  (((2 ^ 128 : ℝ≥0∞)⁻¹ * ((s + 1 : ℕ) + 1 : ℝ≥0∞) +
    ((coverage + verifierAllowance Q) ^ (2⁻¹ : ℝ) +
      graphCharge d Q ^ (2⁻¹ : ℝ)) ^ 2) ^ (2⁻¹ : ℝ) +
    ((2 ^ 128 : ℝ≥0∞)⁻¹ * (d * (4 * Q))) ^ (2⁻¹ : ℝ)) ^ 2 + 1 / 2 ^ 165

/-- The public forgery bound accepts any certified FORS price on the projected run. -/
theorem publicForgery_le_of_coverage {d Q s : ℕ}
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds d)
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q)
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests s)
    {price : ℝ≥0∞} (cov : meanMass p initial ≤ price) :
    publicForgery p initial (closeRandomizerDomain (jointDomain p)) ≤ forgeryBound d Q s price := by
  rw [publicForgery_eq_canonical p initial _ (domain_subset_joint p)]
  refine (canonicalForgery_le_separated initial p).trans (add_le_add ?_ le_rfl)
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2)]
  refine (separatedStock_root_le initial p depth work sign).trans
    (add_le_add (ENNReal.rpow_le_rpow (add_le_add le_rfl ?_) (by norm_num)) le_rfl)
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2)]
  have h := meanGraph_le p initial jointTest (fun _ _ => rowTest_comparison _) depth work
  rw [meanGraph_joint_split] at h
  have v : verifierPrice Q ≤ verifierAllowance Q := by
    unfold verifierPrice targetPrice verifierAllowance
    gcongr
    exact projectionRate_le_sharp
  exact h.trans (add_le_add (ENNReal.rpow_le_rpow
    (add_le_add cov ((meanGraph_uncovered_le_price p initial work).trans v)) (by norm_num)) le_rfl)

/-- In the single-key FIPS byte game with one ideal hash table, suppose every public key allows at
most `d` direct rounds, `Q` direct evaluations and `s ≤ 2^64` signing attempts. For `0 < κ ≤
1` and `m + d ≤ 5183219916972321704`, the strong-forgery probability is at most `forgeryBound
d Q s (adaptivePrice κ m d Q)`. -/
theorem publicForgery_le_parallel {d Q s : ℕ}
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds d)
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q)
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests s)
    (cap : s ≤ 2 ^ 64) {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1)
    (m : ℕ) (hm : m + d ≤ 5183219916972321704) :
    publicForgery p initial (closeRandomizerDomain (jointDomain p)) ≤
      forgeryBound d Q s (adaptivePrice κ m d Q) :=
  publicForgery_le_of_coverage p initial depth work sign
    (meanMass_le_adaptivePrice p initial depth work sign cap hκ m hm)

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
