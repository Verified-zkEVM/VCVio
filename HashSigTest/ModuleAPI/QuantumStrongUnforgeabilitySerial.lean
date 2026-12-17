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

These checks fail if the affine bound requires trace-preserving local operations or if the
expanded verifier cross term changes.
-/

public section

open Quantum SLHDSA.SHAKE128s
open scoped ENNReal

/-! ## Verifier estimates

A caller can keep the cap symbolic in the coarse inequality. This test detects a change
that forces the caller to expand the cap or supply a query bound.
-/

open CanonicalOverlay CanonicalOverlay.Serial in
example (q : ℕ) :
    (ENNReal.ofReal (Fintype.card (Fin Bridge.verifierCap) * 2⁻¹ ^ 128) ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal transitionConstant * q) ^ (2⁻¹ : ℝ)) ^ 2 ≤
      ENNReal.ofReal ((Bridge.verifierCap : ℝ) / 2 ^ 128 +
        potentialTerm q + 2 * √(potentialTerm q)) :=
  sq_rpow_add_le_referenceTerm q

open CanonicalOverlay.Serial in
example (q s : ℕ) : referenceTerm q s =
    (2 * (3824 : ℝ)) / 2 ^ 128 + ((s : ℝ) + 1) / 2 ^ 128 +
      potentialTerm q + 2 * (63 / 2 ^ 64) * √(potentialTerm q) := by
  rw [referenceTerm, Bridge.verifierCap_eq, Nat.cast_ofNat]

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

open SLHDSA.SHAKE128s.CanonicalOverlay.Serial
open SLHDSA.SHAKE128s.CanonicalGraph (Padding)
open OracleComp MeasureTheory

/-! ## Two-outcome comparison and affine certificates

The first example permits arbitrary local instruments and initial substates.
Requiring unit trace would break that example. The others detect an extra query
or a weaker threshold at either of the two affine budgets.
-/
example {B : ℕ} {E : QReg} (a : QuantumGame.Adversary B E (SLHDSA.PublicKeyCore FIPS205.core))
    {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s) :
    let : MeasurableSpace Digest := ⊤
    let : MeasurableSpace Padding := ⊤
    QuantumGame.advantage a ≤ (∫⁻ seed, ∫⁻ pad, ENNReal.ofReal (curvedCost a.complete seed pad q)
      ∂𝒟[$ᵗ Padding] ∂𝒟[$ᵗ Digest]) +
      (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞)) :=
  advantage_le_mean_curve_complete a cap

example :
    ∀ {B : ℕ} {E : QReg} (a : QuantumGame.Adversary B E (SLHDSA.PublicKeyCore FIPS205.core))
      {q s : ℕ}, (∀ pk, (a.main pk).Within q s) → q ≤ 5708000000000000000 → s ≤ 2 ^ 64 →
        QuantumGame.advantage a < 499735 / 1000000 :=
  @slhDsa_qrom_sufCma_serial_affine_lt_at_cap

example {B : ℕ} {E : QReg} (a : QuantumGame.Adversary B E (SLHDSA.PublicKeyCore FIPS205.core))
    {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ 5708000000000000000)
    (hs : s ≤ 2 ^ 64) : QuantumGame.advantage a < 1 / 2 := by
  refine (slhDsa_qrom_sufCma_serial_affine_lt_at_cap a cap hq hs).trans ?_
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  norm_num

example {B : ℕ} {E : QReg} (a : QuantumGame.Adversary B E (SLHDSA.PublicKeyCore FIPS205.core))
    {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s) (hq : q ≤ 5709800000000000000)
    (hs : s ≤ 2 ^ 64) : QuantumGame.advantage a < 1 / 2 := by
  refine (slhDsa_qrom_sufCma_serial_affine_lt a cap hq hs).trans ?_
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  norm_num

example :
    ∀ {B : ℕ} {E : QReg} (a : QuantumGame.Adversary B E (SLHDSA.PublicKeyCore FIPS205.core))
      {q s g G : ℕ}, (∀ pk, (a.main pk).Within q s) → s ≤ 2 ^ 64 → 1245966 ≤ g → g * q ≤ G →
        G ≤ 7114216666800000001245965 → QuantumGame.advantage a < 499995 / 1000000 :=
  @slhDsa_qrom_sufCma_serial_affine_lt_of_gate_budget

section

variable {B : ℕ} {E : QReg} (a : QuantumGame.Adversary B E (SLHDSA.PublicKeyCore FIPS205.core))
  {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s) (hs : s ≤ 2 ^ 64)

include cap hs

example (hq : q ≤ 5710422276499121504) : QuantumGame.advantage a < 1 / 2 :=
  slhDsa_qrom_sufCma_serial_touchard_lt_half a cap hq hs

example {g G : ℕ} (hg : 1245966 ≤ g) (charged : g * q ≤ G)
    (gates : G ≤ 7114992002160504425098829) : QuantumGame.advantage a < 1 / 2 :=
  slhDsa_qrom_sufCma_serial_touchard_lt_half_of_gate_budget a cap hs hg charged gates

example (hq : q ≤ 2 ^ 32) : QuantumGame.advantage a < 602 / 10 ^ 20 :=
  slhDsa_qrom_sufCma_serial_lt_32 a cap hq hs

example (hq : q ≤ 2 ^ 40) : QuantumGame.advantage a < 2846 / 10 ^ 17 :=
  slhDsa_qrom_sufCma_serial_lt_40 a cap hq hs

example (hq : q ≤ 2 ^ 48) : QuantumGame.advantage a < 1453 / 10 ^ 12 :=
  slhDsa_qrom_sufCma_serial_lt_48 a cap hq hs

example (hq : q ≤ 639366002172023) : QuantumGame.advantage a < 1 / 2 ^ 27 :=
  slhDsa_qrom_sufCma_serial_lt_two_pow_neg_27 a cap hq hs

example (hq : q ≤ 2 ^ 48) : QuantumGame.advantage a < 1 / 2 ^ 29 := by
  refine (slhDsa_qrom_sufCma_serial_lt_48 a cap hq hs).trans ?_
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  norm_num

/-- The rational threshold test also covers the empty direct-query schedule. -/
example (hq : q ≤ 0) : QuantumGame.advantage a < 18 / 10 ^ 19 := by
  apply slhDsa_qrom_sufCma_serial_lt_of_budget a cap hq hs (by norm_num) (by finiteness)
  norm_num [additiveBudget, chargeBudget]

end

/-- One further call exceeds the rational test for the `2⁻²⁷` target. -/
example :
    let n := 639366002172024
    let r := 1 / 2 ^ 27 - (1 / 2 ^ 128 + 1 / 2 ^ 165) - additiveBudget n - chargeBudget n
    r ^ 2 < 4 * additiveBudget n * chargeBudget n := by
  norm_num [additiveBudget, chargeBudget]
