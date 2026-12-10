/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

import HashSig

/-!
# Gate-budget threshold for the quantum SHAKE-128s bound

An ordinary import suffices to apply the half-success gate-budget corollary
`slhDsa_qrom_sufCma_lt_half_of_gate_budget`. The examples pin the smallest sufficient per-call
charge on both sides at two budgets for maximum depth `2 ^ 96`:

* the modeled half-success AES-128 work `6458115787070335784871420` fixed in the corollary,
  computed from the AES-128 Grover oracles of Jaques, Naehrig, Roetteler and Virdia
  (arXiv:1910.01700, Table 8);
* the published near-certain-success G-cost `1.34 * 2 ^ 83` for AES-128 at that depth
  (Jaques, Naehrig, Roetteler and Virdia, arXiv:1910.01700, Table 13(a)).
-/

public section

namespace SLHDSA.SHAKE128s.QuantumGateCostTest

/-- At a charge of 2,035,014 gates per direct call, the modeled AES budget pays for at most
`qromHalfSuccessQueryCap` calls. -/
example (q G : ℕ) (charged : 2035014 * q ≤ G) (gates : G ≤ 6458115787070335784871420) :
    q ≤ qromHalfSuccessQueryCap := by
  unfold qromHalfSuccessQueryCap
  omega

/-- At one gate less per call, the modeled AES budget pays for `qromHalfSuccessQueryCap + 1`
calls. At that charge the budget hypotheses do not imply the named cap. -/
example : 2035013 * (qromHalfSuccessQueryCap + 1) ≤ 6458115787070335784871420 := by
  norm_num [qromHalfSuccessQueryCap]

/-- The corollary applies at the modeled AES budget with a charge of 2,035,014 gates per call. -/
example {B : ℕ} {E : Quantum.QReg}
    (adv : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s G : ℕ}
    (cap : ∀ pk, (adv.main pk).Within q s) (hs : s ≤ 2 ^ 64)
    (charged : 2035014 * q ≤ G) (gates : G ≤ 6458115787070335784871420) :
    QuantumGame.advantage adv < 1 / 2 :=
  slhDsa_qrom_sufCma_lt_half_of_gate_budget adv cap hs le_rfl charged gates

/-- At a charge of 4,083,720 gates per direct call, the published high-success budget
`1.34 * 2 ^ 83` pays for at most `qromHalfSuccessQueryCap` calls. -/
example (q G : ℕ) (charged : 4083720 * q ≤ G) (gates : 100 * G ≤ 134 * 2 ^ 83) :
    q ≤ qromHalfSuccessQueryCap := by
  unfold qromHalfSuccessQueryCap
  norm_num at gates
  omega

/-- At one gate less per call, the published high-success budget pays for
`qromHalfSuccessQueryCap + 1` calls. -/
example : 100 * (4083719 * (qromHalfSuccessQueryCap + 1)) ≤ 134 * 2 ^ 83 := by
  norm_num [qromHalfSuccessQueryCap]

/-- The query-cap theorem gives the half-success bound at the published high-success budget with
a charge of 4,083,720 gates per call. -/
example {B : ℕ} {E : Quantum.QReg}
    (adv : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s G : ℕ}
    (cap : ∀ pk, (adv.main pk).Within q s) (hs : s ≤ 2 ^ 64)
    (charged : 4083720 * q ≤ G) (gates : 100 * G ≤ 134 * 2 ^ 83) :
    QuantumGame.advantage adv < 1 / 2 :=
  slhDsa_qrom_sufCma_lt_half adv cap
    (by unfold qromHalfSuccessQueryCap; norm_num at gates; omega) hs

end SLHDSA.SHAKE128s.QuantumGateCostTest
