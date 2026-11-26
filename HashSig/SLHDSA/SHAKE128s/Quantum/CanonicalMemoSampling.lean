/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalOpenExperiment
public import HashSig.SLHDSA.SHAKE128s.Quantum.RandomizerDomain
import all HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalOpenExperiment

/-!
# Sampling the signing memo in the open SLH-DSA game

A uniform base table with its own signing memo has the same joint distribution as an
independent raw suffix tape and base table, with the tape written into the randomizer
slice of the table. All phases use the open overlay of the programmed base table. The
signing memo truncates the tape, and coherent queries retain every answer bit.
-/

public section

open Quantum OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumGame RandomizerGate ShareGame
open SLHDSA.SHAKE128s.CanonicalGraph (Cells Padding)

variable {B : ℕ} {E : QReg}

local notation "extendHashTable" => OracleComp.extendTable (R := fun _ : Bytes => HashOutput)

private abbrev MemoDraw (D : Finset Bytes) :=
  (suffixDomain D → HashOutput) × ((closeRandomizerDomain D → HashOutput) × (Cells × Padding))

/-- Sample the suffix tape, raw table and canonical labels independently, then write the
entire tape into the table's randomizer slice. -/
private noncomputable def patchedMemoDraw (D : Finset Bytes) (prf seed : Digest) :
    ProbComp (MemoDraw D) := do
  let tape ← $ᵗ (suffixDomain D → HashOutput)
  let table ← $ᵗ (closeRandomizerDomain D → HashOutput)
  let labels ← $ᵗ (Cells × Padding)
  pure (tape, replaceTableSlice (suffixEmbedding D prf seed) tape table, labels)

open Classical in
/-- The open-game mass with the suffix-tape sampler, restricted to good setups. -/
noncomputable def meanPatchedMemoWireWinMass
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (D : Finset Bytes) : ℝ≥0∞ :=
  let : MeasurableSpace (Digest × Digest) := ⊤
  let : MeasurableSpace (MemoDraw D) := ⊤
  ∫⁻ seeds, ∫⁻ p, (
    let setup : Setup := ⟨seeds.1, seeds.2, p.2.2⟩
    if setup.Good then
      openWireWinMass a setup (extendHashTable (closeRandomizerDomain D) p.2.1)
        (Hashing.truncate ∘ extendHashTable (suffixDomain D) p.1)
    else 0)
      ∂𝒟[patchedMemoDraw D seeds.1 seeds.2] ∂𝒟[$ᵗ (Digest × Digest)]

private theorem replaceSuffixSlice_self (D : Finset Bytes) (prf seed : Digest)
    (table : closeRandomizerDomain D → HashOutput) :
    replaceTableSlice (suffixEmbedding D prf seed) (table ∘ suffixEmbedding D prf seed) table =
      table := by
  funext input
  by_cases hi : input ∈ Set.range (suffixEmbedding D prf seed)
  · obtain ⟨suffix, rfl⟩ := hi
    rw [replaceTableSlice_apply]
    rfl
  · exact replaceTableSlice_of_not_mem _ _ _ hi

private theorem baseMemo_eq_suffixTape (D : Finset Bytes) (prf seed : Digest)
    (table : closeRandomizerDomain D → HashOutput) :
    baseMemo prf seed (extendHashTable (closeRandomizerDomain D) table) =
      Hashing.truncate ∘
        extendHashTable (suffixDomain D) (table ∘ suffixEmbedding D prf seed) := by
  funext suffix
  have read := extendTable_replaceSuffixSlice_randomizerInput D prf seed
    (table ∘ suffixEmbedding D prf seed) table suffix
  rw [replaceSuffixSlice_self] at read
  exact congrArg Hashing.truncate read

/-- On a closed raw domain, sampling the suffix tape and writing it into the base table
preserves the open-game mass with its base-table memo exactly. -/
theorem meanOpenWireWinMass_eq_meanPatchedMemoWireWinMass
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (D : Finset Bytes) :
    meanOpenWireWinMass a (closeRandomizerDomain D) baseMemo =
      meanPatchedMemoWireWinMass a D := by
  classical
  let : MeasurableSpace (Digest × Digest) := ⊤
  let : MeasurableSpace (MemoDraw D) := ⊤
  let : MeasurableSpace ((closeRandomizerDomain D → HashOutput) × (Cells × Padding)) := ⊤
  let : MeasurableSpace (closeRandomizerDomain D → HashOutput) := ⊤
  let : MeasurableSpace (Cells × Padding) := ⊤
  unfold meanOpenWireWinMass meanCanonicalMass meanPatchedMemoWireWinMass
  refine lintegral_congr fun seeds => ?_
  let observe (tape : suffixDomain D → HashOutput)
      (table : closeRandomizerDomain D → HashOutput) : ProbComp (MemoDraw D) := do
    let labels ← $ᵗ (Cells × Padding)
    pure (tape, table, labels)
  have sampling :
      𝒟[patchedMemoDraw D seeds.1 seeds.2] =
        𝒟[do
          let table ← $ᵗ (closeRandomizerDomain D → HashOutput)
          observe (table ∘ suffixEmbedding D seeds.1 seeds.2) table] :=
    evalDist_replaceSuffixSlice D seeds.1 seeds.2 observe
  rw [sampling, SampleableType.uniformSample_prod_eq_bind,
    lintegral_evalDist_bind_of_discrete _ _ .of_discrete,
    lintegral_evalDist_bind_of_discrete _ _ .of_discrete]
  refine lintegral_congr fun table => ?_
  unfold observe
  rw [lintegral_evalDist_eq_tsum, lintegral_evalDist_eq_tsum, tsum_prEvent_bind_mul,
    tsum_prEvent_bind_mul]
  simp only [tsum_prEvent_pure_mul, baseMemo_eq_suffixTape]

/-- The stock advantage reduces to the open game sampled with a full suffix tape.
The raw domain is closed under the seed prefixes before sampling. -/
theorem advantage_le_meanPatchedMemoWireWinMass
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (D : Finset Bytes)
    (hc : canonicalDomain ⊆ D) (ha : analysisDomain FIPS205.scheme a ⊆ D)
    (q s : ℕ) (cap : ∀ pk, (a.main pk).Within q s) :
    advantage a ≤
      ((meanPatchedMemoWireWinMass a D) ^ (2⁻¹ : ℝ) + wireHiddenRootCharge q) ^ (2 : ℕ) +
        (1 / ((2 ^ 128 : Nat) : ℝ≥0∞) + 1 / ((2 ^ 165 : Nat) : ℝ≥0∞)) := by
  rw [← meanOpenWireWinMass_eq_meanPatchedMemoWireWinMass]
  exact advantage_le_meanOpenWireWinMass a (closeRandomizerDomain D)
    (hc.trans (subset_closeRandomizerDomain D)) (ha.trans (subset_closeRandomizerDomain D))
    q s cap

end SLHDSA.SHAKE128s.CanonicalOverlay
