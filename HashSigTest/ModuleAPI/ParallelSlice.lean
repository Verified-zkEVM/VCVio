/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ProgramForgery
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SliceAgreement
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SliceCanonical
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SliceCertificate
public import HashSig.SLHDSA.SHAKE128s.Statement.Theorems.QuantumStrongUnforgeabilityParallel

/-!
# Regressions for the parallel randomizer slice

The public API must handle zero direct depth and the certified budgets.
A positive-depth premise or a separate work premise on the width corollary breaks these tests.
-/

public section
open Quantum SLHDSA.SHAKE128s
open CanonicalOverlay CanonicalOverlay.Wire
open scoped ENNReal

variable {B : ℕ} {A : QReg} (p : PublicKey → Program B A) (initial : SubState A)
    (outside : Bytes → HashOutput)

/-! ## The common domain and terminal test

The structural theorem must accept the same closed domain as the signing tape.
A test that distinguishes an empty cache from a completed one must fail the stability check.
At depth zero both comparison costs vanish, leaving just the alias allowance.
-/

open RandomizerGate OracleComp OracleSpec

example {d Q b : ℕ} (depth : ∀ pk, (p pk).IsQueryChargeBound rounds d)
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q) (h : d * Q ≤ b ^ 2) :
    structuralMass p initial (closeRandomizerDomain (jointDomain p)) ≤
      ((63 : ℝ≥0∞) / 2 ^ 64 + 2 * b / 2 ^ 64) ^ (2 : ℕ) :=
  structuralMass_le p initial _ (canonical_subset_joint p) depth work h

example (pk : PublicKey) (key seed : Digest) (f : frames (p pk)) :
    (framedAddress (jointDomain p) key seed
      ⟨f.val, frames_subset_joint p pk f.property⟩).val =
        Hashing.randomizerInput key seed f.val :=
  framedAddress_val _ _ _ _

example (D : Finset Bytes) (y : Game.Forgery) :
    ¬ Terminal.IgnoresCache (D := D)
      (fun _ _ c _ _ _ => if c [] = none then 1 else 0) := by
  intro stable
  have eq := congrFun (stable (QReg.of Unit) y (fun _ => none) (fun _ => some 0) [] []) 0
  simp at eq

example {Q s : ℕ} (depth : ∀ pk, (p pk).IsQueryChargeBound rounds 0)
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q)
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests s)
    {price : ℝ≥0∞} (bound : meanGraph p initial .projected coverageTest ≤ price) :
    expectMass ($ᵗ (framedSuffixes (jointDomain p) → HashOutput))
      (fun t => sliceCoverage p initial
        (extendTable (R := fun _ : Bytes => HashOutput) (framedSuffixes (jointDomain p)) t))
      ^ (2⁻¹ : ℝ) ≤
      ((2 ^ 128 : ℝ≥0∞)⁻¹ * ((s + 1 : ℕ) + 1 : ℝ≥0∞) + price) ^ (2⁻¹ : ℝ) := by
  have sq : (price ^ (2⁻¹ : ℝ)) ^ (2 : ℕ) = price := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  simpa [graphCharge, sliceCoverage, sq] using
    meanSlice_le_of_projected p initial coverageTest (fun _ _ _ _ _ _ _ _ => rfl)
      (fun setup D => coverageTest_comparison (D := D) setup)
      ($ᵗ (framedSuffixes (jointDomain p) → HashOutput))
      (extendTable (R := fun _ : Bytes => HashOutput) (framedSuffixes (jointDomain p)))
      depth work sign bound

/-! ## Coverage certificates

Preserve the fixed outside-table interface and the four rational bounds under specialization.
-/

example {Q s : ℕ} (depth : ∀ pk, (p pk).IsQueryChargeBound rounds 0)
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q)
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests s) :
    sliceCoverage p initial outside ^ (2⁻¹ : ℝ) ≤
      ((2 ^ 128 : ℝ≥0∞)⁻¹ * ((s + 1 : ℕ) + 1 : ℝ≥0∞) +
        canonicalCoverage p initial) ^ (2⁻¹ : ℝ) := by
  simpa using sliceCoverage_root_le p initial outside depth work sign

example (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 32))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 64))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    sliceCoverage p initial outside < 53344 / 10 ^ 13 :=
  sliceCoverage_work64_depth32 p initial outside depth work sign

example (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 40))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 64))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    sliceCoverage p initial outside < 136527 / 10 ^ 11 :=
  sliceCoverage_work64_depth40 p initial outside depth work sign

example (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 40))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 72))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    sliceCoverage p initial outside < 34953 / 10 ^ 8 :=
  sliceCoverage_work72_depth40 p initial outside depth work sign

example (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 40))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 80))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    sliceCoverage p initial outside < 90266 / 10 ^ 6 :=
  sliceCoverage_work80_depth40 p initial outside depth work sign

/-! ## Public key generation

Adding unused addresses must preserve the exact mass without a budget assumption.
The public bound must keep the same projected term and constants as the canonical one.
-/

example (extra : Finset Bytes) :
    publicForgery p initial (closeRandomizerDomain (jointDomain p) ∪ extra) =
    publicForgery p initial (closeRandomizerDomain (jointDomain p)) := by
  rw [publicForgery_eq_canonical p initial _
      (fun k => (domain_subset_joint p k).trans Finset.subset_union_left),
    publicForgery_eq_canonical p initial _ (domain_subset_joint p)]

example (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 40))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 64))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    publicForgery p initial (closeRandomizerDomain (jointDomain p)) ≤
      (((2 ^ 128 : ℝ≥0∞)⁻¹ * ((2 ^ 64 + 1 : ℕ) + 1 : ℝ≥0∞) +
        ((adaptivePrice (1 / 2 ^ 12) (2 ^ 28) (2 ^ 40) (2 ^ 64) +
          meanGraph p initial .projected uncoveredTest) ^ (2⁻¹ : ℝ) +
          graphCharge (2 ^ 40) (2 ^ 64) ^ (2⁻¹ : ℝ)) ^ 2) ^ (2⁻¹ : ℝ) +
        ((2 ^ 128 : ℝ≥0∞)⁻¹ * ((↑(2 ^ 40 : ℕ)) * (4 * ↑(2 ^ 64 : ℕ)))) ^ (2⁻¹ : ℝ)) ^ 2 +
      1 / 2 ^ 165 :=
  publicForgery_le p initial depth work sign le_rfl (κ := 1 / 2 ^ 12)
    (by constructor <;> norm_num) (2 ^ 28) (by norm_num)

/-! ## Public forgery probabilities -/

example (width : ∀ pk, (p pk).IsQueryChargeBound (widthExcess (2 ^ 40)) 0)
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 40))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    publicForgery p initial (closeRandomizerDomain (jointDomain p)) < 9026527 / 10 ^ 8 :=
  slhDsa_qrom_sufCma_parallel_width40_depth40 p initial width depth sign

example (depth : ∀ pk, (p pk).IsQueryChargeBound rounds 0)
    (width : ∀ pk, (p pk).IsQueryChargeBound (widthExcess 17) 0) :
    ∀ pk, (p pk).IsQueryChargeBound points 0 :=
  fun pk => points_le_width_mul_depth (p pk) (width pk) (depth pk)

example (width : ∀ pk, (p pk).IsQueryChargeBound (widthExcess (2 ^ 32)) 0)
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 40))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 80))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    publicForgery p initial (closeRandomizerDomain (jointDomain p)) ≤
      forgeryBound (2 ^ 40) (2 ^ 72) (2 ^ 64)
        (adaptivePrice (1 / 2 ^ 12) (2 ^ 28) (2 ^ 40) (2 ^ 72)) := by
  have h := slhDsa_qrom_sufCma_parallel_le p initial width depth work sign le_rfl
    (κ := 1 / 2 ^ 12) (by constructor <;> norm_num) (2 ^ 28) (by norm_num)
  rw [show min (2 ^ 80) (2 ^ 32 * 2 ^ 40 : ℕ) = 2 ^ 72 by decide] at h
  exact h
