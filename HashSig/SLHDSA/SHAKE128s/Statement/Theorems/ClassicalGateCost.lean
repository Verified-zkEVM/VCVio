/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Statement.Theorems.StrongUnforgeability
import HashSig.SLHDSA.SHAKE128s.Bridge.Wire.QueryBudget

/-!
# Classical gate budget for SHAKE-128s

The ideal-oracle comparison uses a lower gate charge for each reserved direct hash call.
The proof accounts for the signing allowance and the final verifier through the classical
joint-work bound.
-/

public section

open OracleComp SignatureAlg
open scoped ENNReal

namespace SLHDSA.SHAKE128s

/-- The classical forgery probability is below one half at a `2 ^ 143` gate budget
if each reserved direct hash call is charged at least 131073 gates. The adversary has a
syntactic signing cap within the signing lifetime, and the joint-work bound reserves
3824 additional calls for the verifier. The gate charge is a hypothesis of the model. -/
theorem slhDsa_sufCma_lt_half_of_gate_budget
    (adv : Game.Adversary FIPS205.Answer (PublicKeyCore FIPS205.core)) {q s g G : ℕ}
    (cap : ∀ pk, IsQueryBoundP (adv.main pk)
        (IsHashQuery (hs := RandomOracleModel.HashSpec Bytes FIPS205.Answer)
          (M := Message) (S := Option Bytes)) q ∧
      IsQueryBoundP (adv.main pk)
        (IsSignQuery (hs := RandomOracleModel.HashSpec Bytes FIPS205.Answer)
          (M := Message) (S := Option Bytes)) s)
    (hs : s ≤ signingLimit) (hg : 131073 ≤ g) (charged : g * q ≤ G) (gates : G ≤ 2 ^ 143) :
    (Game.securityGame FIPS205.scheme).advantage () adv < (1 : ℝ≥0∞) / 2 := by
  let room : ℕ := 2 ^ 126 - (2 ^ 64 + Bridge.verifierCap)
  have hq : q ≤ room := by
    by_contra! h
    have exceeds : 2 ^ 143 < 131073 * (room + 1) := by norm_num [room, Bridge.verifierCap_eq]
    exact (exceeds.trans_le ((Nat.mul_le_mul hg h).trans (charged.trans gates))).false
  have work : q + s + Bridge.verifierCap ≤ 2 ^ 126 := by
    simp only [room, Bridge.verifierCap_eq] at hq
    rw [Bridge.verifierCap_eq]
    unfold signingLimit at hs
    omega
  have bounds := Game.almostSure_bounds FIPS205.scheme adv cap
    (fun pk forgery => Bridge.isTotalQueryBound_FIPS205_verify pk forgery.message forgery.signature)
  refine (slhDsa_sufCma_le adv _ (bounds.1 hs) bounds.2).trans_lt ?_
  by_cases low : q + s + Bridge.verifierCap < 569
  · rw [jointWorkBound_of_lt_569 low]
    exact (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp (by norm_num)
  have high : q + s + Bridge.verifierCap < 2 ^ 127 := work.trans_lt (by norm_num)
  refine (jointWorkBound_lt_of_middle (Nat.le_of_not_gt low) high).trans_le ?_
  calc
    _ ≤ ((2 ^ 126 : ℕ) : ℝ≥0∞) / 2 ^ 127 := by gcongr
    _ = _ := by
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      norm_num

end SLHDSA.SHAKE128s
