/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig

/-!
# Public SHAKE-128s QROM security statement

A consumer of the library umbrella can use the concrete bound with the
stock adversary type and the two syntactic query caps.
-/

public section

open Quantum SLHDSA.SHAKE128s
open scoped ENNReal

example :
    ∀ {B : ℕ} {E : QReg} (a : QuantumGame.Adversary B E (SLHDSA.PublicKeyCore FIPS205.core))
      {q s : ℕ}, (∀ pk, (a.main pk).Within q s) → q ≤ 2 ^ 48 → s ≤ 2 ^ 64 →
        QuantumGame.advantage a < (1 : ℝ≥0∞) / 2 ^ 27 :=
  @slhDsa_qrom_sufCma_27
