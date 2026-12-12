/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig

/-!
# Public SHAKE-128s serial QROM security statements

A consumer of the library umbrella can use the serial bound, its evaluation at the query cap
`serialHalfSuccessQueryCap` with the stock adversary type and the two syntactic query caps, and
the gate-budget form of that cap.
-/

public section

open Quantum SLHDSA.SHAKE128s
open scoped ENNReal

open CanonicalOverlay.Serial in
example (q s : ℕ) : referenceTerm q s =
    (7649 : ℝ) / 2 ^ 128 + ((s : ℝ) + 1) / 2 ^ 128 + potentialTerm q + 2 * √(potentialTerm q) := by
  simp only [referenceTerm, Bridge.verifierCap_eq, Nat.cast_ofNat]
  norm_num

example :
    ∀ {B : ℕ} {E : QReg} {κ : ℝ}, κ ∈ Set.Ioc 0 1 →
      ∀ (a : QuantumGame.Adversary B E (SLHDSA.PublicKeyCore FIPS205.core)) {q s : ℕ},
        (∀ pk, (a.main pk).Within q s) → s ≤ 2 ^ 64 →
        QuantumGame.advantage a ≤
          ENNReal.ofReal ((√(CanonicalOverlay.Serial.additiveTerm κ q s) +
              √(CanonicalOverlay.Serial.chargeTerm κ q)) ^ 2) +
            (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞)) :=
  @slhDsa_qrom_sufCma_serial_le

example :
    ∀ {B : ℕ} {E : QReg} (a : QuantumGame.Adversary B E (SLHDSA.PublicKeyCore FIPS205.core))
      {q s : ℕ}, (∀ pk, (a.main pk).Within q s) → q ≤ serialHalfSuccessQueryCap → s ≤ 2 ^ 64 →
        QuantumGame.advantage a < 1 / 2 :=
  @slhDsa_qrom_sufCma_serial_lt_half

example : serialHalfSuccessQueryCap = 5183219916972321704 := rfl

example :
    ∀ {B : ℕ} {E : QReg} (a : QuantumGame.Adversary B E (SLHDSA.PublicKeyCore FIPS205.core))
      {q s g G : ℕ}, (∀ pk, (a.main pk).Within q s) → s ≤ 2 ^ 64 → 1245966 ≤ g → g * q ≤ G →
        G ≤ 6458115787070335784871420 → QuantumGame.advantage a < 1 / 2 :=
  @slhDsa_qrom_sufCma_serial_lt_half_of_gate_budget
