/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Randomizer.Table
public import VCVio.OracleComp.QueryTracking.RandomOracle.FreshQuery
import HashSig.SLHDSA.SHAKE128s.Proof.KeygenUniform

/-!
# A common suffix domain for the `PRF_msg` slice

Closing a finite raw address domain under changes of the two randomizer seed blocks gives
one suffix type for every key. It includes suffixes of arbitrary byte inputs, so the slice
replaces every affected raw answer even if its suffix does not parse as a framed message.
The resulting randomizer reads use the suffix tape, whose truncations form a uniform memo.
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.SHAKE128s.RandomizerGate

/-- The bytes after the two seed blocks of a `PRF_msg` input. -/
def prfSuffix (input : Bytes) : Bytes := input.drop (2 * n)

/-- Dropping the prefix of an encoded randomizer input recovers its suffix. -/
@[simp] theorem prfSuffix_randomizerInput (prf publicSeed : Digest) (suffix : Bytes) :
    prfSuffix (Hashing.randomizerInput prf publicSeed suffix) = suffix := by
  unfold prfSuffix Hashing.randomizerInput
  rw [List.append_assoc, two_mul, ← List.drop_drop, List.drop_left' (length_bytesBE n prf),
    List.drop_left' (length_bytesBE n publicSeed)]

/-- The set of suffixes represented in the original finite raw domain. -/
def suffixDomain (D : Finset Bytes) : Finset Bytes := D.image prfSuffix

/-- Add every encoding of each represented suffix, at every pair of seed blocks. -/
noncomputable def closeRandomizerDomain (D : Finset Bytes) : Finset Bytes := by
  classical
  let seeds : Finset Digest := Finset.univ
  exact D ∪ (seeds ×ˢ (seeds ×ˢ suffixDomain D)).image
    (fun p => Hashing.randomizerInput p.1 p.2.1 p.2.2)

/-- Closure retains every original raw address. -/
theorem subset_closeRandomizerDomain (D : Finset Bytes) : D ⊆ closeRandomizerDomain D := by
  rw [closeRandomizerDomain]
  exact Finset.subset_union_left

/-- Every represented suffix has a raw address in the closure under every key pair. -/
theorem randomizerInput_mem_closeRandomizerDomain (D : Finset Bytes) (prf publicSeed : Digest)
    {suffix : Bytes} (hs : suffix ∈ suffixDomain D) :
    Hashing.randomizerInput prf publicSeed suffix ∈ closeRandomizerDomain D := by
  classical
  rw [closeRandomizerDomain, Finset.mem_union]
  right
  rw [Finset.mem_image]
  refine ⟨(prf, publicSeed, suffix), ?_, rfl⟩
  simp only [Finset.mem_product, Finset.mem_univ, true_and]
  exact hs

/-- Enlarging the raw domain leaves its suffix domain unchanged. -/
@[simp] theorem suffixDomain_closeRandomizerDomain (D : Finset Bytes) :
    suffixDomain (closeRandomizerDomain D) = suffixDomain D := by
  classical
  apply Finset.Subset.antisymm
  · intro suffix h
    rw [suffixDomain, Finset.mem_image] at h
    obtain ⟨input, hinput, rfl⟩ := h
    rw [closeRandomizerDomain, Finset.mem_union] at hinput
    rcases hinput with hi | hi
    · exact Finset.mem_image_of_mem prfSuffix hi
    · rw [Finset.mem_image] at hi
      obtain ⟨⟨prf, seed, msg⟩, hm, rfl⟩ := hi
      simp only [Finset.mem_product, Finset.mem_univ, true_and] at hm
      simpa only [prfSuffix_randomizerInput] using hm
  · exact Finset.image_subset_image (subset_closeRandomizerDomain D)

/-- Embed the common suffix type into the complete raw slice for a fixed key pair. -/
noncomputable def suffixEmbedding (D : Finset Bytes) (prf publicSeed : Digest) :
    suffixDomain D ↪ closeRandomizerDomain D where
  toFun suffix := ⟨Hashing.randomizerInput prf publicSeed suffix,
    randomizerInput_mem_closeRandomizerDomain D prf publicSeed suffix.property⟩
  inj' := fun _ _ eq =>
    Subtype.ext (Hashing.randomizerInput_injective (congrArg Subtype.val eq)).2.2

/-- The embedding covers every in-domain input with the given seed prefix. -/
theorem mem_range_suffixEmbedding (D : Finset Bytes) (prf publicSeed : Digest)
    {input : closeRandomizerDomain D} :
    input ∈ Set.range (suffixEmbedding D prf publicSeed) ↔
      ∃ suffix, input.1 = Hashing.randomizerInput prf publicSeed suffix := by
  constructor
  · rintro ⟨suffix, rfl⟩
    exact ⟨suffix, rfl⟩
  · rintro ⟨suffix, h⟩
    have hs : prfSuffix input.1 ∈ suffixDomain D := by
      rw [← suffixDomain_closeRandomizerDomain D]
      exact Finset.mem_image_of_mem prfSuffix input.property
    rw [h, prfSuffix_randomizerInput] at hs
    exact ⟨⟨suffix, hs⟩, Subtype.ext h.symm⟩

/-- Full raw answers on the shared suffix type can be sampled independently of the seed
pair and base table before programming the corresponding slice. -/
theorem evalDist_replaceSuffixSlice {α : Type} [MeasurableSpace α] (D : Finset Bytes)
    (prf publicSeed : Digest)
    (observe : (suffixDomain D → HashOutput) → (closeRandomizerDomain D → HashOutput) →
      ProbComp α) :
    𝒟[do
      let tape ← $ᵗ (suffixDomain D → HashOutput)
      let table ← $ᵗ (closeRandomizerDomain D → HashOutput)
      observe tape (replaceTableSlice (suffixEmbedding D prf publicSeed) tape table)] =
      𝒟[do
        let table ← $ᵗ (closeRandomizerDomain D → HashOutput)
        observe (fun suffix => table (suffixEmbedding D prf publicSeed suffix)) table] :=
  evalDist_replaceTableSlice (suffixEmbedding D prf publicSeed) observe

local notation "extendHashTable" => OracleComp.extendTable (R := fun _ : Bytes => HashOutput)

/-- Every randomizer read of the programmed table reads the common suffix tape. Both extensions
use the same fixed raw answer outside their finite domains. -/
theorem extendTable_replaceSuffixSlice_randomizerInput (D : Finset Bytes)
    (prf publicSeed : Digest) (tape : suffixDomain D → HashOutput)
    (table : closeRandomizerDomain D → HashOutput) (suffix : Bytes) :
    extendHashTable (closeRandomizerDomain D)
        (replaceTableSlice (suffixEmbedding D prf publicSeed) tape table)
        (Hashing.randomizerInput prf publicSeed suffix) =
      extendHashTable (suffixDomain D) tape suffix := by
  classical
  by_cases hs : suffix ∈ suffixDomain D
  · let m : suffixDomain D := ⟨suffix, hs⟩
    have hraw : (suffixEmbedding D prf publicSeed m).val =
        Hashing.randomizerInput prf publicSeed suffix := rfl
    rw [← hraw, extendTable_subtype, replaceTableSlice_apply]
    exact (extendTable_subtype (R := fun _ : Bytes => HashOutput) (suffixDomain D) tape m).symm
  · have hraw : Hashing.randomizerInput prf publicSeed suffix ∉ closeRandomizerDomain D := by
      intro hi
      apply hs
      have mem : prfSuffix (Hashing.randomizerInput prf publicSeed suffix) ∈
          suffixDomain (closeRandomizerDomain D) := Finset.mem_image_of_mem prfSuffix hi
      simpa only [prfSuffix_randomizerInput, suffixDomain_closeRandomizerDomain] using mem
    simp only [extendTable, hs, hraw, dite_false]

/-- A query outside the `PRF_msg` format retains the extended base table's answer. -/
theorem extendTable_replaceSuffixSlice_of_not_format (D : Finset Bytes)
    (prf publicSeed : Digest) (tape : suffixDomain D → HashOutput)
    (table : closeRandomizerDomain D → HashOutput) {input : Bytes}
    (agree : ¬ ∃ suffix, input = Hashing.randomizerInput prf publicSeed suffix) :
    extendHashTable (closeRandomizerDomain D)
        (replaceTableSlice (suffixEmbedding D prf publicSeed) tape table) input =
      extendHashTable (closeRandomizerDomain D) table input := by
  classical
  by_cases hinput : input ∈ closeRandomizerDomain D
  · let point : closeRandomizerDomain D := ⟨input, hinput⟩
    have outside : point ∉ Set.range (suffixEmbedding D prf publicSeed) :=
      fun mem => agree ((mem_range_suffixEmbedding D prf publicSeed).mp mem)
    simp only [extendTable, hinput, dite_true]
    exact replaceTableSlice_of_not_mem _ _ _ outside
  · simp only [extendTable, hinput, dite_false]

open Classical in
/-- At any raw address, at most one candidate key programs that address. -/
theorem card_suffixSlice_keys_le_one (D : Finset Bytes) (publicSeed : Digest)
    (input : closeRandomizerDomain D) :
    (Finset.univ.filter (fun seed => input ∈ Set.range
      (suffixEmbedding D seed publicSeed))).card ≤ 1 := by
  simpa only [mem_range_suffixEmbedding, mem_range_sliceEmbedding] using
    card_slice_seeds_le_one (closeRandomizerDomain D) publicSeed input

/-- Truncating every raw word of a uniform tape gives a uniform tape of digests. -/
theorem truncateTape_uniform (ι : Type) [Fintype ι] :
    ((fun tape : ι → HashOutput => Hashing.truncate ∘ tape) <$>
      ($ᵗ (ι → HashOutput) : ProbComp _)) =ᵈ ($ᵗ (ι → Digest) : ProbComp _) := by
  classical
  let coordinate : HashOutput ≃ Digest × BitVec 112 :=
    Equiv.ofBijective KeygenUniform.splitOutput KeygenUniform.splitOutput_bijective
  let split : (ι → HashOutput) ≃ (ι → Digest) × (ι → BitVec 112) :=
    (Equiv.piCongrRight (fun _ => coordinate)).trans
      (Equiv.arrowProdEquivProdArrow ι (fun _ => Digest) (fun _ => BitVec 112))
  have uniform : split <$> ($ᵗ (ι → HashOutput) : ProbComp _) =ᵈ
      ($ᵗ ((ι → Digest) × (ι → BitVec 112)) : ProbComp _) :=
    SampleableType.map_uniformSample_evalDistEq_of_bijective split.bijective
  have project := uniform.map Prod.fst
  rw [Functor.map_map] at project
  refine project.trans (EvalDistEq.of_forall_prEvent_eq fun p => ?_)
  rw [prEvent_map]
  exact SampleableType.prEvent_uniformSample_fst p

end SLHDSA.SHAKE128s.RandomizerGate
