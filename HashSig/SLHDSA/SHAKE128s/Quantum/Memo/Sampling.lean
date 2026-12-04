/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.OpenExperiment
public import HashSig.SLHDSA.SHAKE128s.Quantum.Randomizer.Domain
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.OpenExperiment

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

open QuantumGame RandomizerGate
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

/-! ## Averaging the slice key last -/

private noncomputable def commonMemoDraw (D : Finset Bytes) :
    ProbComp (Digest × MemoDraw D) := do
  let seed ← $ᵗ Digest
  let tape ← $ᵗ (suffixDomain D → HashOutput)
  let table ← $ᵗ (closeRandomizerDomain D → HashOutput)
  let labels ← $ᵗ (Cells × Padding)
  pure (seed, tape, table, labels)

private noncomputable def applyMemoPatch (D : Finset Bytes) (key : Digest)
    (data : Digest × MemoDraw D) : (Digest × Digest) × MemoDraw D :=
  ((key, data.1), data.2.1,
    replaceTableSlice (suffixEmbedding D key data.1) data.2.1 data.2.2.1, data.2.2.2)

private theorem patchedMemoDraw_key_last (D : Finset Bytes) :
    (do
      let seeds ← $ᵗ (Digest × Digest)
      let data ← patchedMemoDraw D seeds.1 seeds.2
      pure (seeds, data)) =ᵈ (do
      let data ← commonMemoDraw D
      let key ← $ᵗ Digest
      pure (applyMemoPatch D key data)) := by
  refine EvalDistEq.trans ?_
    (EvalDistEq.bind_bind_swap ($ᵗ Digest : ProbComp Digest) (commonMemoDraw D)
      (fun key data => pure (applyMemoPatch D key data)))
  simp only [SampleableType.uniformSample_prod_eq_bind Digest Digest, patchedMemoDraw,
    commonMemoDraw, applyMemoPatch, bind_assoc, pure_bind]
  exact EvalDistEq.refl _

open Classical in
private noncomputable def meanMemoKeyLast (D : Finset Bytes)
    (mass : Digest → Digest → (suffixDomain D → HashOutput) →
      (closeRandomizerDomain D → HashOutput) → (Cells × Padding) → ℝ≥0∞) : ℝ≥0∞ :=
  let : MeasurableSpace (Digest × MemoDraw D) := ⊤
  ∫⁻ data, (∑' key : Digest, (2 ^ 128 : ℝ≥0∞)⁻¹ *
    mass key data.1 data.2.1 data.2.2.1 data.2.2.2) ∂𝒟[commonMemoDraw D]

open Classical in
private theorem meanPatchedMemoWireWinMass_eq_lintegral_key_last
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (D : Finset Bytes) :
    meanPatchedMemoWireWinMass a D =
      meanMemoKeyLast D fun key seed tape table labels =>
        let setup : Setup := ⟨key, seed, labels⟩
        if setup.Good then openWireWinMass a setup
          (extendHashTable (closeRandomizerDomain D)
            (replaceTableSlice (suffixEmbedding D key seed) tape table))
          (Hashing.truncate ∘ extendHashTable (suffixDomain D) tape)
        else 0 := by
  classical
  let : MeasurableSpace (Digest × Digest) := ⊤
  let : MeasurableSpace (MemoDraw D) := ⊤
  let : MeasurableSpace (Digest × MemoDraw D) := ⊤
  let : MeasurableSpace ((Digest × Digest) × MemoDraw D) := ⊤
  let : MeasurableSpace Digest := ⊤
  let observe (z : (Digest × Digest) × MemoDraw D) : ℝ≥0∞ :=
    let setup : Setup := ⟨z.1.1, z.1.2, z.2.2.2⟩
    if setup.Good then openWireWinMass a setup
      (extendHashTable (closeRandomizerDomain D) z.2.2.1)
      (Hashing.truncate ∘ extendHashTable (suffixDomain D) z.2.1)
    else 0
  have left :
      meanPatchedMemoWireWinMass a D = ∫⁻ z, observe z ∂𝒟[do
        let seeds ← $ᵗ (Digest × Digest)
        let data ← patchedMemoDraw D seeds.1 seeds.2
        pure (seeds, data)] := by
    unfold meanPatchedMemoWireWinMass
    rw [lintegral_evalDist_bind_of_discrete _ _ .of_discrete]
    refine lintegral_congr fun seeds => ?_
    rw [lintegral_evalDist_bind_of_discrete _ _ .of_discrete]
    simp [observe]
  rw [left, (patchedMemoDraw_key_last D).evalDist_eq, meanMemoKeyLast,
    lintegral_evalDist_bind_of_discrete _ _ .of_discrete]
  refine lintegral_congr fun data => ?_
  rw [lintegral_evalDist_eq_tsum, tsum_prEvent_bind_mul]
  simp only [tsum_prEvent_pure_mul, SampleableType.prEvent_uniformSample_eq_singleton,
    observe, applyMemoPatch, show Fintype.card Digest = 2 ^ 128 from Fintype.card_bitVec _,
    Nat.cast_pow, Nat.cast_ofNat]

/-- Average a nonnegative payoff over the canonical setup, base table and memo.
The public seed, labels, raw table and suffix tape are independent uniform draws.
The memo truncates the tape answers. The sampler sets the PRF field to the public
seed. The independent-memo signer reads its randomizers from the tape. -/
noncomputable def meanIndependentMemoMass (D : Finset Bytes)
    (mass : Setup → (Bytes → HashOutput) → (Bytes → Digest) → ℝ≥0∞) : ℝ≥0∞ :=
  let : MeasurableSpace (Digest × MemoDraw D) := ⊤
  ∫⁻ data, mass ⟨data.1, data.1, data.2.2.2⟩
    (extendHashTable (closeRandomizerDomain D) data.2.2.1)
    (Hashing.truncate ∘ extendHashTable (suffixDomain D) data.2.1) ∂𝒟[commonMemoDraw D]

/-- Average the open-game outcome with a uniform finite suffix tape independent of the
raw base table. The memo truncates each raw tape answer. -/
noncomputable def meanIndependentMemoWireWinMass
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (D : Finset Bytes) : ℝ≥0∞ :=
  meanIndependentMemoMass D (openWireWinMass a)

open Classical in
/-- Joint open-game winning mass on publicly separated keys, with a uniform finite
suffix tape independent of the raw base table. The setup's PRF field remains a
placeholder since the signer uses the memo to draw randomizers. -/
noncomputable def meanPrefixSeparatedIndependentMemoWireWinMass
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (D : Finset Bytes) : ℝ≥0∞ :=
  meanIndependentMemoMass D fun setup base memo =>
    if ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root) then
      openWireWinMass a setup base memo
    else 0

private theorem rpow_inv_two_meanMemoKeyLast_le_add (D : Finset Bytes)
    (p : Digest → Digest → (suffixDomain D → HashOutput) →
      (closeRandomizerDomain D → HashOutput) → (Cells × Padding) → ℝ≥0∞)
    (a : Digest → (suffixDomain D → HashOutput) →
      (closeRandomizerDomain D → HashOutput) → (Cells × Padding) → ℝ≥0∞)
    (aliasCharge charge : ℝ≥0∞)
    (h : ∀ seed tape table labels,
      (∑' key : Digest, (2 ^ 128 : ℝ≥0∞)⁻¹ * p key seed tape table labels) ^ (2⁻¹ : ℝ) ≤
        (a seed tape table labels + aliasCharge) ^ (2⁻¹ : ℝ) + charge) :
    let : MeasurableSpace (Digest × MemoDraw D) := ⊤
    (meanMemoKeyLast D p) ^ (2⁻¹ : ℝ) ≤
      ((∫⁻ data, a data.1 data.2.1 data.2.2.1 data.2.2.2 ∂𝒟[commonMemoDraw D]) + aliasCharge) ^
        (2⁻¹ : ℝ) + charge := by
  intro
  let value (data : Digest × MemoDraw D) :=
    ∑' key : Digest, (2 ^ 128 : ℝ≥0∞)⁻¹ * p key data.1 data.2.1 data.2.2.1 data.2.2.2
  have bound := rpow_inv_two_lintegral_evalDist_le_add (commonMemoDraw D)
    value (fun data => a data.1 data.2.1 data.2.2.1 data.2.2.2 + aliasCharge) charge
    (fun data => h data.1 data.2.1 data.2.2.1 data.2.2.2)
  rw [lintegral_add_right _ measurable_const, lintegral_const, evalDist_apply_univ_eq_one,
    mul_one] at bound
  exact bound

open Classical in
private theorem rpow_inv_two_meanPatchedMemoWireWinMass_le_of_pointwise
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (D : Finset Bytes)
    (baseline : Setup → (Bytes → HashOutput) → (Bytes → Digest) → ℝ≥0∞)
    (aliasCharge charge : ℝ≥0∞)
    (h : ∀ (seed : Digest) (labels : Cells × Padding) (tape : suffixDomain D → HashOutput)
      (table : closeRandomizerDomain D → HashOutput),
      let base := extendHashTable (closeRandomizerDomain D) table
      let patched := fun key => extendHashTable (closeRandomizerDomain D)
        (replaceTableSlice (suffixEmbedding D key seed) tape table)
      let memo := Hashing.truncate ∘ extendHashTable (suffixDomain D) tape
      (∑' key : Digest, (2 ^ 128 : ℝ≥0∞)⁻¹ *
        if (⟨key, seed, labels⟩ : Setup).Good then
          openWireWinMass a (⟨key, seed, labels⟩ : Setup) (patched key) memo
        else 0) ^ (2⁻¹ : ℝ) ≤
          (baseline ⟨seed, seed, labels⟩ base memo + aliasCharge) ^ (2⁻¹ : ℝ) + charge) :
    (meanPatchedMemoWireWinMass a D) ^ (2⁻¹ : ℝ) ≤
      (meanIndependentMemoMass D baseline + aliasCharge) ^ (2⁻¹ : ℝ) + charge := by
  rw [meanPatchedMemoWireWinMass_eq_lintegral_key_last, meanIndependentMemoMass]
  exact rpow_inv_two_meanMemoKeyLast_le_add D _ _ aliasCharge charge
    (fun seed tape table labels => h seed labels tape table)

end SLHDSA.SHAKE128s.CanonicalOverlay
