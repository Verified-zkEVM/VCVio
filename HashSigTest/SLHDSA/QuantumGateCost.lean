/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

import HashSig

/-!
# Gate-budget threshold for the quantum SHAKE-128s bound

An ordinary import suffices to apply the half-success gate-budget corollary. The examples pin
the smallest sufficient per-call charge on both sides, at the modeled half-success AES budget
for depth `2 ^ 96` and at the published high-success budget for that depth.
-/

public section

namespace SLHDSA.SHAKE128s.QuantumGateCostTest

/-- Modeled half-success AES work at depth `2 ^ 96`, about `2 ^ 82.417` gates. -/
def aesHalfSuccessDeep : ℕ := 6458115787070335784871420

/-- A charge of 2,035,014 gates per direct call certifies the modeled AES budget. -/
example : aesHalfSuccessDeep < 2035014 * (qromHalfSuccessQueryCap + 1) := by
  norm_num [aesHalfSuccessDeep, qromHalfSuccessQueryCap]

/-- One gate less per call does not certify it through the named cap. -/
example : 2035013 * (qromHalfSuccessQueryCap + 1) ≤ aesHalfSuccessDeep := by
  norm_num [aesHalfSuccessDeep, qromHalfSuccessQueryCap]

/-- The published high-success budget `1.34 * 2 ^ 83` needs 4,083,720 gates per call. -/
example : 134 * 2 ^ 83 < 100 * (4083720 : ℕ) * (qromHalfSuccessQueryCap + 1) := by
  norm_num [qromHalfSuccessQueryCap]

/-- One gate less per call does not certify the published high-success budget. -/
example : 100 * (4083719 : ℕ) * (qromHalfSuccessQueryCap + 1) ≤ 134 * 2 ^ 83 := by
  norm_num [qromHalfSuccessQueryCap]

/-- The corollary applies at the modeled AES budget with a charge of 2,035,014 gates per call. -/
example {B : ℕ} {E : Quantum.QReg}
    (adv : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s G : ℕ}
    (cap : ∀ pk, (adv.main pk).Within q s) (hs : s ≤ 2 ^ 64)
    (charged : 2035014 * q ≤ G) (budget : G ≤ aesHalfSuccessDeep) :
    QuantumGame.advantage adv < 1 / 2 :=
  slhDsa_qrom_sufCma_lt_half_of_gate_budget adv cap hs charged
    (budget.trans_lt (by norm_num [aesHalfSuccessDeep, qromHalfSuccessQueryCap]))

end SLHDSA.SHAKE128s.QuantumGateCostTest
