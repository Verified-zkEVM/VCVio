/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Randomizer.Gate
public import VCVio.OracleComp.QueryTracking.RandomOracle.TableSlice

/-!
# The memo randomizer slice of the raw oracle table

For fixed seeds, each raw `PRF_msg` input in the finite analysis domain belongs to the slice.
Independent full responses on that slice can replace a uniform table's corresponding entries
while preserving the joint law of the table and its slice. Repeated uses of a raw input read the
same value. The table remains available for coherent queries over the full analysis domain.
-/

public section

namespace SLHDSA.SHAKE128s.RandomizerGate

/-- Raw addresses with the specified `PRF_msg` prefix, including every suffix in the domain. -/
abbrev Slice (domain : Finset Bytes) (prfSeed publicSeed : Digest) :=
  {input : domain // ∃ suffix, input.1 = Hashing.randomizerInput prfSeed publicSeed suffix}

/-- Include the raw slice in the finite analysis domain. -/
def sliceEmbedding (domain : Finset Bytes) (prfSeed publicSeed : Digest) :
    Slice domain prfSeed publicSeed ↪ domain :=
  ⟨Subtype.val, Subtype.val_injective⟩

/-- A raw input belongs to the slice precisely when it has the required prefix. -/
theorem mem_range_sliceEmbedding {domain : Finset Bytes} {prfSeed publicSeed : Digest}
    {input : domain} :
    input ∈ Set.range (sliceEmbedding domain prfSeed publicSeed) ↔
      ∃ suffix, input.1 = Hashing.randomizerInput prfSeed publicSeed suffix := by
  constructor
  · rintro ⟨⟨address, suffix, haddress⟩, rfl⟩
    exact ⟨suffix, haddress⟩
  · exact fun h => ⟨⟨input, h⟩, rfl⟩

/-- Every address in a secret's slice identifies that secret by its first block. -/
theorem prfGuess_sliceEmbedding {domain : Finset Bytes} {prfSeed publicSeed : Digest}
    (input : Slice domain prfSeed publicSeed) :
    prfGuess (sliceEmbedding domain prfSeed publicSeed input).1 = prfSeed := by
  obtain ⟨suffix, haddress⟩ := input.2
  change prfGuess input.1.1 = prfSeed
  rw [haddress, prfGuess_randomizerInput]

open Classical in
/-- A raw address belongs to at most one secret's slice at a fixed public seed. -/
theorem card_slice_seeds_le_one (domain : Finset Bytes) (publicSeed : Digest) (input : domain) :
    (Finset.univ.filter
      (fun seed => input ∈ Set.range (sliceEmbedding domain seed publicSeed))).card ≤ 1 := by
  calc
    _ ≤ ({prfGuess input.1} : Finset Digest).card := by
      apply Finset.card_le_card
      intro seed hseed
      obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hseed).2
      rw [← ha]
      exact Finset.mem_singleton.mpr (prfGuess_sliceEmbedding a).symm
    _ = 1 := Finset.card_singleton _

open Classical in
/-- Full raw answers on the randomizer slice and an independent base table give the exact
joint table law for these seeds. The observer may continue with a randomized experiment
for the supplied table. -/
theorem evalDist_replaceRandomizerSlice {α : Type} [MeasurableSpace α]
    (domain : Finset Bytes) (prfSeed publicSeed : Digest)
    (observe :
      (Slice domain prfSeed publicSeed → HashOutput) → (domain → HashOutput) → ProbComp α) :
    𝒟[do
      let tape ← $ᵗ (Slice domain prfSeed publicSeed → HashOutput)
      let table ← $ᵗ (domain → HashOutput)
      observe tape (OracleComp.replaceTableSlice
        (sliceEmbedding domain prfSeed publicSeed) tape table)] =
      𝒟[do
        let table ← $ᵗ (domain → HashOutput)
        observe (fun input => table (sliceEmbedding domain prfSeed publicSeed input)) table] :=
  OracleComp.evalDist_replaceTableSlice (sliceEmbedding domain prfSeed publicSeed) observe

end SLHDSA.SHAKE128s.RandomizerGate
