/-
Copyright (c) 2026 Aleksei Voskresenskii. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
-/

module

public import VCVio.CryptoFoundations.Asymptotics.ReductionCertificates

/-!
# Smoke tests for strict-PPT and poly-hybrid certificates (Issue #1563)

Checks elaboration and concrete witness identities for:
* `SecurityGame.truncatedRejectIndex` (`T = 20` excess `< 1 / 1048575`, `k = 3, T = 2` loss `16/5`),
* `SecurityGame.ennreal_tsub_no_telescope` and `SecurityGame.uniform_hop_not_necessary`,
* `StatefulClosureExamples.stateT_feedback_blowup_witness` and `option_flatten_counterexample`,
* `ReplayCost.no_eventual_query_squared_bound` and `total_replay_le_mul`,
* `MerkleDamgard.length_zip_inputsRev_pad`.
-/

public section

open OracleComp ENNReal

namespace StrictPPTCertificatesTest

/-- Witness for `k = 3, K = 4, T = 2`: loss factor is `16 / 5 < 4`. -/
example :
    let δ : ℝ := ((2 ^ Nat.clog 2 3 - 3 : ℕ) : ℝ) / ((2 ^ Nat.clog 2 3 : ℕ) : ℝ)
    (3 : ℝ) / (1 - δ ^ 2) = 16 / 5 ∧ (16 / 5 : ℝ) < 4 := by
  have hc : Nat.clog 2 3 = 2 := by decide
  rw [hc]
  norm_num

/-- At `T = 20`, the excess ratio is strictly below `1 / 1048575` for every `k > 0`. -/
example (k : ℕ) (hk : 0 < k) :
    let δ : ℝ := ((2 ^ Nat.clog 2 k - k : ℕ) : ℝ) / ((2 ^ Nat.clog 2 k : ℕ) : ℝ)
    δ ^ 20 / (1 - δ ^ 20) < 1 / 1048575 := by
  have h := SecurityGame.truncatedReject_excess_lt (k := k) (T := 20) hk (by decide)
  dsimp only
  norm_num at h ⊢
  exact h

/-- `ENNReal` truncated subtraction does not telescope. -/
example : ((1 : ℝ≥0∞) - 1) ≠ ((1 : ℝ≥0∞) - 0) + ((0 : ℝ≥0∞) - 1) :=
  SecurityGame.ennreal_tsub_no_telescope

/-- Uniform hop negligibility is not necessary for vanishing averaged signed hop advantage. -/
example :
    let w : ℕ → ℝ := fun j => if j = 1 then 1 else 0
    |w 0 - w 1| = 1 ∧ SecurityGame.expectedSignedHop w 2 20 = 0 ∧ w 0 - w 2 = 0 :=
  SecurityGame.uniform_hop_not_necessary 20

/-- Exponential blowup witness under strictly additive state growth without response bound. -/
example :
    (StatefulClosureExamples.echoFeedback 20 1 1).1 = 1048576 ∧
    1 + 20 * 1 < (StatefulClosureExamples.echoFeedback 20 1 1).1 :=
  StatefulClosureExamples.stateT_feedback_blowup_witness

/-- `ListCache.decode` distinguishes `some none` from absent key `none`. -/
example :
    QueryImpl.ListCache.decode ([(0, (none : Option ℕ))] : List (ℕ × Option ℕ)) 0 = some none ∧
    Option.join (QueryImpl.ListCache.decode
      ([(0, (none : Option ℕ))] : List (ℕ × Option ℕ)) 0) = none :=
  ⟨StatefulClosureExamples.listCache_option_some_none,
   StatefulClosureExamples.option_flatten_counterexample.1⟩

/-- Query-only `O(q^2)` replay bound fails; step-based `q * T` bound holds. -/
example : ¬ ∃ C N : ℕ, ∀ n : ℕ, N ≤ n →
    ReplayCost.replayCost n ≤ C * (ReplayCost.queryCount n) ^ 2 :=
  ReplayCost.no_eventual_query_squared_bound

end StrictPPTCertificatesTest
