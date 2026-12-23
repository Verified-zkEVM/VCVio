/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.FujisakiOkamoto.Defs

/-!
# One-wayness canaries for the Fujisaki-Okamoto definitions

The OW-PCVA validity oracle refuses the challenge ciphertext (HHK17, Definition 2.1 and Figure 3).
Against identity encryption, an adversary that guesses the challenge ciphertext when the validity
oracle accepts it, and its complement otherwise, loses with probability one; it would win with
probability one if the oracle decrypted the challenge.

A toy scheme whose decryption flips the plaintext separates the usual win condition `m' = m*`
from the plaintext-checking win condition `Dec(sk, c*) = m'` of HHK17: echoing the challenge wins
the first and loses the second, and the decryption error is one.

A scheme that fails on one message, chosen by the key, separates the two correctness notions:
each fixed message fails with probability `1 / 2`, but under every key some message always fails.
-/

public section

open OracleComp OracleSpec

namespace FujisakiOkamotoOneWayTest

/-- Identity encryption of a bit, with decryption returning the ciphertext. -/
@[expose, simps]
def idAlg : AsymmEncAlg ProbComp Bool Unit Unit Bool where
  keygen := pure ((), ())
  encrypt _ msg := pure msg
  decrypt _ c := pure (some c)

/-- Identity encryption of a bit whose decryption flips the ciphertext, so that every honest
ciphertext decrypts to the wrong plaintext. -/
@[expose, simps]
def flipAlg : AsymmEncAlg ProbComp Bool Unit Unit Bool where
  keygen := pure ((), ())
  encrypt _ msg := pure msg
  decrypt _ c := pure (some (!c))

/-- The validity oracle answers `false` on the challenge ciphertext. -/
example (cStar : Bool) : OW_PCVA_queryImpl idAlg () cStar (.inr (.inr cStar)) = pure false := by
  simp

/-- The validity oracle still decrypts every other ciphertext. -/
example : OW_PCVA_queryImpl idAlg () true (.inr (.inr false)) = pure true := by
  simp [OW_PCVA_queryImpl]

/-- The plaintext-checking oracle answers on the challenge ciphertext. -/
example : OW_PCVA_queryImpl idAlg () true (.inr (.inl (true, true))) = pure true := by
  simp [OW_PCVA_queryImpl]

/-- Query the validity oracle on the challenge and guess the challenge exactly when it answers
`true`. -/
@[expose]
def validityEchoAdv : OW_PCVA_Adversary idAlg := fun _ cStar => do
  let valid ← (OW_PCVA_oracleSpec idAlg).query (.inr (.inr cStar))
  return cond valid cStar (!cStar)

/-- The refused validity query makes the echoing adversary lose. -/
example : OW_PCVA_Advantage ProbCompRuntime.probComp validityEchoAdv = 0 := by
  simp [OW_PCVA_Advantage, OW_PCVA_Experiment, validityEchoAdv]

/-- Guess the challenge ciphertext itself. -/
@[expose]
def echoAdv : OW_PCVA_Adversary flipAlg := fun _ cStar => pure cStar

/-- Echoing the challenge wins the usual OW-PCVA game against the flipping scheme. -/
example : OW_PCVA_Advantage ProbCompRuntime.probComp echoAdv = 1 := by
  simp [OW_PCVA_Advantage, OW_PCVA_Experiment, echoAdv]

/-- Echoing the challenge loses the HHK17 OW-PCVA game against the flipping scheme. -/
example : OW_PCVA_PcoAdvantage ProbCompRuntime.probComp echoAdv = 0 := by
  simp [OW_PCVA_PcoAdvantage, OW_PCVA_PcoExperiment, echoAdv]

/-- The flipping scheme always decrypts the challenge incorrectly. -/
example : OW_PCVA_DecryptionError ProbCompRuntime.probComp echoAdv = 1 := by
  simp [OW_PCVA_DecryptionError, OW_PCVA_DecryptionErrorExperiment, echoAdv]

/-- The explicit-coins flipping scheme, with unit coins. -/
@[expose, simps]
def flipPKE : AsymmEncAlg.ExplicitCoins ProbComp Bool Unit Unit Unit Bool where
  keygen := pure ((), ())
  encrypt _ msg _ := msg
  decrypt _ c := some (!c)

/-- Guess the OW-CPA challenge ciphertext itself. -/
@[expose]
def cpaEchoAdv : flipPKE.OW_CPA_Adversary := fun _ c => pure c

/-- Echoing the challenge wins the usual OW-CPA game against the flipping scheme. -/
example : flipPKE.OW_CPA_Advantage cpaEchoAdv = 1 := by
  simp [AsymmEncAlg.ExplicitCoins.OW_CPA_Advantage, AsymmEncAlg.ExplicitCoins.OW_CPA_Experiment,
    cpaEchoAdv]

/-- Echoing the challenge loses the HHK17 OW-CPA game against the flipping scheme. -/
example : flipPKE.OW_CPA_PcoAdvantage cpaEchoAdv = 0 := by
  simp [AsymmEncAlg.ExplicitCoins.OW_CPA_PcoAdvantage,
    AsymmEncAlg.ExplicitCoins.OW_CPA_PcoExperiment, cpaEchoAdv]

/-- Identity encryption of a bit whose secret key is a uniform bit that does not decrypt. -/
@[expose, simps]
def lockedPKE : AsymmEncAlg.ExplicitCoins ProbComp Bool Unit Bool Unit Bool where
  keygen := Prod.mk () <$> ($ᵗ Bool)
  encrypt _ msg _ := msg
  decrypt sk c := if c = sk then none else some c

/-- A message fixed before key generation is the locked one with probability `1 / 2`. -/
example : lockedPKE.deltaCorrectPerMessage (1 / 2) := by
  intro msg
  rw [← prEvent_eq_evalDist_singleton]
  simp only [prEvent_norm, lockedPKE_keygen]
  refine (prEvent_bind_map_swap ($ᵗ Bool) ($ᵗ Unit) _).trans_le ?_
  cases msg <;> simp [Finset.filter_eq']

/-- The largest failure probability over messages is one under every key, so per-message
correctness does not give the `δ`-correctness of HHK17. -/
example : ¬ lockedPKE.deltaCorrect (1 / 2) := by
  have h : ∀ ks : Unit × Bool, (⨆ msg : Bool, Pr{let r ← $ᵗ Unit}[
      lockedPKE.decrypt ks.2 (lockedPKE.encrypt ks.1 msg r) ≠ some msg]) = 1 := fun ks =>
    le_antisymm (iSup_le fun _ => prEvent_le_one _) (le_iSup_of_le ks.2 (by simp))
  simp only [AsymmEncAlg.ExplicitCoins.deltaCorrect, h]
  simp

end FujisakiOkamotoOneWayTest
