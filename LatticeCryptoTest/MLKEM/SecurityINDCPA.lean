/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module
public import LatticeCrypto.MLKEM.SecurityINDCPA
public import LatticeCrypto.MLKEM.Concrete.Encoding
public import LatticeCrypto.MLKEM.Concrete.NTT
public import VCVio.OracleComp.RunIO

/-!
# Tests for the ideal K-PKE and its one-time IND-CPA bound

At ML-KEM-768 with the FIPS 203 NTT and encoding, a bound on the Module-LWE advantages of the two
named reductions gives a bound on the one-time IND-CPA advantage of the ideal K-PKE. At
ML-KEM-512 the encryption noise has the widths of FIPS 203, and decryption recovers the message
(`run`, called by `lake exe algorithm_tests`). The open reductions are also checked with an
empty adversary state type and an arbitrary noise handler.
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

/-! ## Open reductions

With no possible answer to `chooseMessages`, the key reduction can make only the first two
queries. The encryption reduction cannot reach `distinguish`. Swapping the two adversary
capabilities preserves their counts for nonempty states but breaks the zero budget here.
-/

section
open idealKPKE
variable {params : Params} {encoding : Encoding params} {ring : NTTRingOps}

example (sample : TqMatrix params.k params.k × TqVec params.k) (n : ℕ) :
    IsTotalQueryBound (keysReductionOpen (encoding := encoding) ring Empty sample) n ↔ 2 ≤ n := by
  rw [isTotalQueryBound_def]
  change (0 < n ∧ ∀ _ : Bool, 0 < n - 1 ∧ ∀ _ : Message × Message × Empty, _) ↔ _
  simp
  omega

example (sample : (TqMatrix params.k params.k × TqVec params.k) × (RqVec params.k × Rq)) :
    IsQueryBoundP (encReductionOpen (encoding := encoding) Empty sample)
      (fun op => reductionCapability op = .adversary .distinguish) 0 := by
  change _ ∧ ∀ _ : Bool, _ ∧ ∀ _ : Message × Message × Empty, _
  simp [reductionCapability, OracleSpec.query]

-- Closing the encryption reduction by `simp` must work even with an abstract noise handler.
example (adv : AsymmEncAlg.IND_CPA_OneTime_Adversary (idealKPKE params ring encoding))
    (noise : QueryImpl (Unit →ₒ (RqVec params.k × RqVec params.k × Rq)) ProbComp)
    (sample : (TqMatrix params.k params.k × TqVec params.k) × (RqVec params.k × Rq)) :
    simulateQ (AsymmEncAlg.oneTimeINDCPAImpl adv + uniformSampleImpl (spec := coinSpec) +
        noise) (encReductionOpen adv.State sample) = encReduction adv sample := by
  simp

end

/-! ## Encryption noise at ML-KEM-512

The encryption noise at ML-KEM-512, the approved parameter set with `η₁ = 3 ≠ η₂ = 2`. No
theorem's statement depends on it. This test fails if `y` and `(e₁, e₂)` are drawn with the
wrong one of `η₁` and `η₂`. -/

example : idealKPKE.encryptNoise mlkem512 =
    (do
      let y ← cbdVec 3 2
      let e1 ← cbdVec 2 2
      let e2 ← Concrete.cbdSample 2
      return (y, e1, e2)) := rfl

/-! ## Decryption at ML-KEM-512

Key generation, encryption and decryption of the ideal K-PKE at ML-KEM-512 with the FIPS 203 NTT
and encoding, run with `OracleComp.runIO` from a fixed seed (`IO.setRandSeed`), so every run draws
the same keys and coins and a failure can be reproduced. No theorem's statement depends on
decryption. This test fails if decryption does not recover the message, for example with
`decrypt := fun _ _ => return none`. FIPS 203 Table 1 gives the ML-KEM-512 decapsulation failure
rate `2^-138.8`. Run `lake exe algorithm_tests`. -/

/-- Generate an ideal K-PKE key pair at ML-KEM-512, encrypt `msg` and decrypt the ciphertext;
throw unless decryption returns `msg`. -/
def roundTrip (msg : Message) : IO Unit := do
  let scheme := idealKPKE mlkem512 Concrete.concreteNTTRingOps (Concrete.concreteEncoding mlkem512)
  let (pk, sk) ← OracleComp.runIO scheme.keygen
  let c ← OracleComp.runIO (scheme.encrypt pk msg)
  let decrypted ← OracleComp.runIO (scheme.decrypt sk c)
  unless decrypted == some msg do
    throw (IO.userError "ideal K-PKE decryption at ML-KEM-512 did not return the message")

/-- Round trips of an all-zero, an all-ones and a varying message, from a fixed seed. -/
def run : IO Unit := do
  IO.setRandSeed 203
  roundTrip (Vector.replicate 32 0)
  roundTrip (Vector.replicate 32 0xff)
  roundTrip (Vector.ofFn fun i => (0x40 + i.val % 17).toUInt8)
  IO.println "ideal K-PKE round trip at ML-KEM-512: PASS (3 messages)"

end MLKEM.SecurityINDCPATest
