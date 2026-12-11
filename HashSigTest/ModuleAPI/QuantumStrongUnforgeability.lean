/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig

/-!
# Public SHAKE-128s QROM security statements

A consumer of the library umbrella can use the concrete benchmark and both
parameterized bounds with the stock adversary type and the two syntactic query caps.
-/

public section

open Quantum SLHDSA.SHAKE128s
open scoped ENNReal

example :
    ∀ {B : ℕ} {E : QReg} (a : QuantumGame.Adversary B E (SLHDSA.PublicKeyCore FIPS205.core))
      {q s : ℕ}, (∀ pk, (a.main pk).Within q s) → q ≤ 2 ^ 48 → s ≤ 2 ^ 64 →
        QuantumGame.advantage a < (1 : ℝ≥0∞) / 2 ^ 27 :=
  @slhDsa_qrom_sufCma_27

example :
    ∀ {B : ℕ} {E : QReg} (a : QuantumGame.Adversary B E (SLHDSA.PublicKeyCore FIPS205.core))
      {q s : ℕ}, (∀ pk, (a.main pk).Within q s) → s ≤ 2 ^ 64 →
        QuantumGame.advantage a ≤
          ((ENNReal.ofReal (CanonicalOverlay.loadGuardEnvelope q s) +
              (((3929 : ℝ≥0∞) / 2 ^ 128) ^ (2⁻¹ : ℝ) +
                2 * (q : ℝ≥0∞) / 2 ^ 64) ^ (2 : ℕ) +
              3929 / 2 ^ 128 + ((s : ℝ≥0∞) + 1) / 2 ^ 128) ^ (2⁻¹ : ℝ) +
            2 * (q : ℝ≥0∞) / 2 ^ 64) ^ (2 : ℕ) +
            (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞)) :=
  @slhDsa_qrom_sufCma_le

example :
    ∀ {B : ℕ} {E : QReg} (a : QuantumGame.Adversary B E (SLHDSA.PublicKeyCore FIPS205.core))
      {q s : ℕ}, (∀ pk, (a.main pk).Within q s) → s ≤ 2 ^ 64 →
        let reserve : ℝ := 5 * (q : ℝ) / 2 ^ 128
        let fors := (Real.sqrt reserve + ((q : ℝ) * Real.sqrt 12 + 1) *
          Real.sqrt (2 * (20732504062 / 2 ^ 168) + 5 * (q : ℝ) / 2 ^ 219)) ^ 2 +
            (2 / 2 ^ 60 + reserve)
        let queryRoot := 2 * (q : ℝ≥0∞) / 2 ^ 64
        let verify := (3929 : ℝ≥0∞) / 2 ^ 128
        QuantumGame.advantage a ≤
          ((ENNReal.ofReal fors + (verify ^ (2⁻¹ : ℝ) + queryRoot) ^ (2 : ℕ) +
              verify + ((s : ℝ≥0∞) + 1) / 2 ^ 128) ^ (2⁻¹ : ℝ) + queryRoot) ^ (2 : ℕ) +
            (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞)) :=
  @slhDsa_qrom_sufCma_le_closed

example :
    ∀ {B : ℕ} {E : QReg} {κ : ℝ}, κ ∈ Set.Ioc 0 1 →
      ∀ (a : QuantumGame.Adversary B E (SLHDSA.PublicKeyCore FIPS205.core))
      {q s : ℕ}, (∀ pk, (a.main pk).Within q s) → s ≤ 2 ^ 64 →
        let reserve : ℝ := AdaptiveFors.kappaReserve κ * (q : ℝ) / 2 ^ 128
        let fors := (Real.sqrt reserve + ((q : ℝ) * Real.sqrt (6 * (1 + κ)) + 1) *
          Real.sqrt ((1 + κ) * (20732504062 / 2 ^ 168) +
            AdaptiveFors.kappaReserve κ * (q : ℝ) / 2 ^ 219)) ^ 2 +
            (2 / 2 ^ 60 + 5 * (q : ℝ) / 2 ^ 128)
        let queryRoot := 2 * (q : ℝ≥0∞) / 2 ^ 64
        let verify := (3929 : ℝ≥0∞) / 2 ^ 128
        QuantumGame.advantage a ≤
          ((ENNReal.ofReal fors + (verify ^ (2⁻¹ : ℝ) + queryRoot) ^ (2 : ℕ) +
              verify + ((s : ℝ≥0∞) + 1) / 2 ^ 128) ^ (2⁻¹ : ℝ) + queryRoot) ^ (2 : ℕ) +
            (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞)) :=
  @slhDsa_qrom_sufCma_le_closed_kappa

example (g : Game.Forgery) :
    let a : QuantumGame.Adversary 4 (QReg.of Unit) (SLHDSA.PublicKeyCore FIPS205.core) :=
      { initial := SubState.basis ((⟨0, fun i => Fin.elim0 i⟩, Vector.replicate _ 0), ())
        main := fun _ => .hash (.finish g) }
    QuantumGame.advantage a < (1 : ℝ≥0∞) / 2 ^ 27 := by
  intro a
  exact slhDsa_qrom_sufCma_27 a (q := 1) (s := 0)
    (fun _ => ⟨Nat.one_pos, trivial⟩) (by norm_num) (by norm_num)
