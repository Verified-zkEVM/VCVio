/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module
public import LatticeCrypto.MLKEM.SecurityINDCPA
public import LatticeCrypto.MLKEM.Concrete.Encoding
public import LatticeCrypto.MLKEM.Concrete.NTT

/-!
# Tests for the one-time IND-CPA bound of the ideal K-PKE

At ML-KEM-768 with the FIPS 203 NTT and encoding, a bound on the Module-LWE advantages of the two
named reductions gives a bound on the one-time IND-CPA advantage of the ideal K-PKE.
-/

public section

open OracleComp ENNReal

namespace MLKEM.SecurityINDCPATest

/-! ## ML-KEM-768

The bound used as a downstream consumer would use it: at ML-KEM-768 with
`Concrete.concreteNTTRingOps` and `Concrete.concreteEncoding`, an assumed bound `ε` on the
advantage of each reduction gives the bound `4 * ε`. The ideal scheme's types are written at
rank `k = 3`. This test fails if the bound gains a hypothesis that the concrete transform or
encoding does not meet, if its constants change, or if the scheme stops elaborating at the
concrete encoding through ordinary imports. -/

example (ε : ℝ≥0∞)
    (adv : AsymmEncAlg.IND_CPA_OneTime_Adversary
      (idealKPKE mlkem768 Concrete.concreteNTTRingOps (Concrete.concreteEncoding mlkem768) :
        AsymmEncAlg ProbComp Message
          (TqMatrix 3 3 × (Concrete.concreteEncoding mlkem768).EncodedTHat)
          (KPKE.SecretKey mlkem768 (Concrete.concreteEncoding mlkem768))
          (KPKE.Ciphertext mlkem768 (Concrete.concreteEncoding mlkem768))))
    (hkeys : LearningWithErrors.advantage (mlkemMLWEKeys mlkem768 Concrete.concreteNTTRingOps)
      (idealKPKE.keysReduction adv) ≤ ε)
    (henc : LearningWithErrors.advantage (mlkemMLWEEnc mlkem768 Concrete.concreteNTTRingOps)
      (idealKPKE.encReduction adv) ≤ ε) :
    AsymmEncAlg.IND_CPA_OneTime_Advantage
        (idealKPKE mlkem768 Concrete.concreteNTTRingOps (Concrete.concreteEncoding mlkem768))
        ProbCompRuntime.probComp adv ≤ 4 * ε :=
  calc _ ≤ 2 * LearningWithErrors.advantage
          (mlkemMLWEKeys mlkem768 Concrete.concreteNTTRingOps) (idealKPKE.keysReduction adv) +
        2 * LearningWithErrors.advantage
          (mlkemMLWEEnc mlkem768 Concrete.concreteNTTRingOps) (idealKPKE.encReduction adv) :=
        idealKPKE.IND_CPA_OneTime_Advantage_le adv
    _ ≤ 2 * ε + 2 * ε := by gcongr
    _ = 4 * ε := by ring

end MLKEM.SecurityINDCPATest
