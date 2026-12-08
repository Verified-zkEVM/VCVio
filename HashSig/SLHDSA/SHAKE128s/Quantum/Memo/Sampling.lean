/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.OpenExperiment
public import HashSig.SLHDSA.SHAKE128s.Quantum.Randomizer.Domain

/-!
# Sampling the independent signing memo

The independent-memo experiments draw the public seed, a raw suffix tape, a raw base table on
the closed randomizer domain, and the canonical labels as independent uniform values. The
signing memo truncates the tape, and coherent queries read the base table with every answer
bit retained. `meanIndependentMemoMass` averages a payoff over this draw.
-/

public section

open Quantum OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumGame RandomizerGate
open SLHDSA.SHAKE128s.CanonicalGraph (Cells Padding)

local notation "extendHashTable" => OracleComp.extendTable (R := fun _ : Bytes => HashOutput)

/-- The suffix tape, raw base table and canonical labels drawn by `commonMemoDraw`. -/
abbrev MemoDraw (D : Finset Bytes) :=
  (suffixDomain D → HashOutput) × ((closeRandomizerDomain D → HashOutput) × (Cells × Padding))

/-- Sample the public seed, the suffix tape, the raw base table and the canonical labels
independently and uniformly. -/
@[expose]
noncomputable def commonMemoDraw (D : Finset Bytes) :
    ProbComp (Digest × MemoDraw D) := do
  let seed ← $ᵗ Digest
  let tape ← $ᵗ (suffixDomain D → HashOutput)
  let table ← $ᵗ (closeRandomizerDomain D → HashOutput)
  let labels ← $ᵗ (Cells × Padding)
  pure (seed, tape, table, labels)

/-- Average a nonnegative payoff over the canonical setup, base table and memo.
The public seed, labels, raw table and suffix tape are independent uniform draws.
The memo truncates the tape answers. The sampler sets the PRF field to the public
seed. The independent-memo signer reads its randomizers from the tape. -/
@[expose]
noncomputable def meanIndependentMemoMass (D : Finset Bytes)
    (mass : Setup → (Bytes → HashOutput) → (Bytes → Digest) → ℝ≥0∞) : ℝ≥0∞ :=
  let : MeasurableSpace (Digest × MemoDraw D) := ⊤
  ∫⁻ data, mass ⟨data.1, data.1, data.2.2.2⟩
    (extendHashTable (closeRandomizerDomain D) data.2.2.1)
    (Hashing.truncate ∘ extendHashTable (suffixDomain D) data.2.1) ∂𝒟[commonMemoDraw D]

end SLHDSA.SHAKE128s.CanonicalOverlay
