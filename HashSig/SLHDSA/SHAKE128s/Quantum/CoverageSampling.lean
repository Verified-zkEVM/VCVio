/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.CoverageTransport
import all HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalMemoSampling
import all HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalForgeryEvents
import all HashSig.SLHDSA.SHAKE128s.Quantum.CoverageCalls

/-!
# Compressed-oracle representation of the stock coverage term

The public seed, signing memo and canonical graph labels use the independent-memo
sampler. The compressed database implements exactly the uniform raw table remaining
after those draws, including all 240 answer bits.
-/

public section

open Quantum OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumGame ShareGame RandomizerGate ForsCoverage
open SLHDSA.SHAKE128s.CanonicalGraph (Cells Padding)

variable {B : ℕ} {E : QReg} (a : Adversary B E (PublicKeyCore FIPS205.core))

private theorem compressed_eq_rawAverage (T : Finset Bytes)
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ T) (setup : Setup) (memo : Bytes → Digest)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root)) :
    (compressedRuntime T DigestBits).evalDist₂ .instruments
        (wireCoverageProgram T inside setup memo a) a.initial {true} =
      ∑ t : T → HashOutput, (Fintype.card (T → HashOutput) : ℝ≥0∞)⁻¹ *
        openWireFreshCoveredDigestMass a setup
          (extendTable (R := fun _ : Bytes => HashOutput) T t) memo := by
  rw [wireCoverageProgram_compressed T inside setup memo separated, ← Finset.mul_sum]
  have card : Fintype.card HashOutput = Fintype.card DigestBits := Fintype.card_congr bitsEquiv
  rw [show Fintype.card (T → HashOutput) = Fintype.card DigestBits ^ Fintype.card T by
    rw [Fintype.card_fun, card], Nat.cast_pow]
  apply congrArg (fun z : ℝ≥0∞ => ((Fintype.card DigestBits : ℝ≥0∞) ^ Fintype.card T)⁻¹ * z)
  let e : (T → HashOutput) ≃ (T → DigestBits) := Equiv.arrowCongr (Equiv.refl T) bitsEquiv
  rw [← e.sum_comp (fun H => openWireFreshCoveredDigestMass a setup (rawBase T H) memo)]
  apply Finset.sum_congr rfl
  intro t _
  have eq : (fun x => bitsEquiv.symm (e t x)) = t := by
    funext x
    exact bitsEquiv.symm_apply_apply (t x)
  rw [rawBase, eq]

open Classical in
/-- The residual event uses only the public seed, suffix tape, and graph labels
outside the compressed quantum execution. Excluded setups contribute zero joint mass. -/
noncomputable def compressedFreshCoveredDigestMass : ℝ≥0∞ :=
  let D := forgeryFrameDomain a
  let T := closeRandomizerDomain D
  let inside := fun x => subset_closeRandomizerDomain D (Address.mem_forgeryFrameDomain a x)
  letI : MeasurableSpace Digest := ⊤
  letI : MeasurableSpace (suffixDomain D → HashOutput) := ⊤
  letI : MeasurableSpace (Cells × Padding) := ⊤
  ∫⁻ seed, ∫⁻ tape, ∫⁻ labels : Cells × Padding,
    let setup : Setup := ⟨seed, seed, labels⟩
    let memo := Hashing.truncate ∘
      extendTable (R := fun _ : Bytes => HashOutput) (suffixDomain D) tape
    if ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root) then
      (compressedRuntime T DigestBits).evalDist₂ .instruments
        (wireCoverageProgram T inside setup memo a) a.initial {true}
    else 0
    ∂𝒟[$ᵗ (Cells × Padding)] ∂𝒟[$ᵗ (suffixDomain D → HashOutput)] ∂𝒟[$ᵗ Digest]

/-- The remaining probability term in the stock strong-unforgeability bound equals
the success mass of the compiled wire program with an initially empty database.
The equality holds for every finite adversary window. -/
theorem meanPrefixSeparatedFreshCoveredDigestMass_eq_compressed :
    meanPrefixSeparatedFreshCoveredDigestMass a (forgeryFrameDomain a) =
      compressedFreshCoveredDigestMass a := by
  classical
  let D := forgeryFrameDomain a
  let T := closeRandomizerDomain D
  let : MeasurableSpace Digest := ⊤
  let : MeasurableSpace (suffixDomain D → HashOutput) := ⊤
  let : MeasurableSpace (T → HashOutput) := ⊤
  let : MeasurableSpace (Cells × Padding) := ⊤
  let : MeasurableSpace (Digest × MemoDraw D) := ⊤
  let draw : ProbComp (Digest × MemoDraw D) := do
    let seed ← $ᵗ Digest
    let tape ← $ᵗ (suffixDomain D → HashOutput)
    let labels ← $ᵗ (Cells × Padding)
    let table ← $ᵗ (T → HashOutput)
    pure (seed, tape, table, labels)
  have law : commonMemoDraw D =ᵈ draw := by
    unfold commonMemoDraw draw
    refine EvalDistEq.bind_right _ (fun seed => EvalDistEq.bind_right _ (fun tape => ?_))
    exact EvalDistEq.bind_bind_swap _ _ (fun t labels => pure (seed, tape, t, labels))
  unfold meanPrefixSeparatedFreshCoveredDigestMass meanIndependentMemoMass
    compressedFreshCoveredDigestMass
  dsimp only
  rw [law.evalDist_eq]
  unfold draw
  rw [lintegral_evalDist_bind_of_discrete _ _ .of_discrete]
  refine lintegral_congr fun seed => ?_
  rw [lintegral_evalDist_bind_of_discrete _ _ .of_discrete]
  refine lintegral_congr fun tape => ?_
  rw [lintegral_evalDist_bind_of_discrete _ _ .of_discrete]
  refine lintegral_congr fun labels => ?_
  rw [lintegral_evalDist_eq_tsum, tsum_prEvent_bind_mul]
  simp_rw [tsum_prEvent_pure_mul]
  simp only [SampleableType.prEvent_uniformSample_eq_singleton, tsum_fintype]
  let setup : Setup := ⟨seed, seed, labels⟩
  by_cases sep : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root)
  · simp only [show ¬ HashSeparation.Possible (seed, (⟨seed, seed, labels⟩ : Setup).pk.root)
        from sep]
    exact (compressed_eq_rawAverage a T _ setup _ sep).symm
  · simp [setup] at sep
    simp [sep]

end SLHDSA.SHAKE128s.CanonicalOverlay
