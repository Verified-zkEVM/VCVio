/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalMemoSampling
import all HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalMemoSampling
import all HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalOpenExperiment
import all HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalAverageHybrid

/-!
# Verifier hits after the independent-memo reference run

The terminal verifier can be evaluated on the full canonical table using the
forgery and freshness event of the open execution. A disagreement between the
two decisions costs the probability of a verifier query carrying a correct
guess of an unavailable cell.
-/

public section

open Quantum OracleComp OracleSpec MeasureTheory
open scoped ENNReal BigOperators

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumGame RandomizerGate ShareGame
open SLHDSA.SHAKE128s.CanonicalGraph (Cells Padding)

variable {B : ℕ} {E : QReg}

local notation "extendHashTable" => OracleComp.extendTable (R := fun _ : Bytes => HashOutput)

private noncomputable def wireVerifierHitMass (a : Adversary B E (PublicKeyCore FIPS205.core))
    (setup : Setup) (base : Bytes → HashOutput) (memo : Bytes → Digest) : ℝ :=
  verifierHitMass QuantumGame.Address.bytes base memo .instruments (program a) []
    (a.initial.prod (SubState.basis ())) (fun leaf => (wireOutput B E leaf).1) setup

private theorem meanIndependentMemoMass_eq_cells_last (D : Finset Bytes)
    (mass : Setup → (Bytes → HashOutput) → (Bytes → Digest) → ℝ≥0∞) :
    let : MeasurableSpace Digest := ⊤
    let : MeasurableSpace (suffixDomain D → HashOutput) := ⊤
    let : MeasurableSpace (closeRandomizerDomain D → HashOutput) := ⊤
    let : MeasurableSpace Padding := ⊤
    let : MeasurableSpace Cells := ⊤
    meanIndependentMemoMass D mass =
      ∫⁻ seed, ∫⁻ tape, ∫⁻ table, ∫⁻ padding, ∫⁻ cells,
        mass ⟨seed, seed, (cells, padding)⟩ (extendHashTable (closeRandomizerDomain D) table)
          (Hashing.truncate ∘ extendHashTable (suffixDomain D) tape)
        ∂𝒟[$ᵗ Cells] ∂𝒟[$ᵗ Padding] ∂𝒟[$ᵗ (closeRandomizerDomain D → HashOutput)]
          ∂𝒟[$ᵗ (suffixDomain D → HashOutput)] ∂𝒟[$ᵗ Digest] := by
  classical
  intro _ _ _ _ _
  let : MeasurableSpace (Digest × MemoDraw D) := ⊤
  let draw : ProbComp (Digest × MemoDraw D) := do
    let seed ← $ᵗ Digest
    let tape ← $ᵗ (suffixDomain D → HashOutput)
    let table ← $ᵗ (closeRandomizerDomain D → HashOutput)
    let padding ← $ᵗ Padding
    let cells ← $ᵗ Cells
    pure (seed, tape, table, cells, padding)
  have law : commonMemoDraw D =ᵈ draw := by
    unfold commonMemoDraw draw
    refine EvalDistEq.bind_right _ (fun seed => EvalDistEq.bind_right _ (fun tape =>
      EvalDistEq.bind_right _ (fun table => ?_)))
    simp only [SampleableType.uniformSample_prod_eq_bind Cells Padding, bind_assoc, pure_bind]
    exact EvalDistEq.bind_bind_swap ($ᵗ Cells : ProbComp _) ($ᵗ Padding : ProbComp _)
      (fun cells padding => pure (seed, tape, table, cells, padding))
  unfold meanIndependentMemoMass
  dsimp only
  rw [law.evalDist_eq]
  unfold draw
  rw [lintegral_evalDist_bind_of_discrete _ _ .of_discrete]
  refine lintegral_congr fun seed => ?_
  rw [lintegral_evalDist_bind_of_discrete _ _ .of_discrete]
  refine lintegral_congr fun tape => ?_
  rw [lintegral_evalDist_bind_of_discrete _ _ .of_discrete]
  refine lintegral_congr fun table => ?_
  rw [lintegral_evalDist_bind_of_discrete _ _ .of_discrete]
  refine lintegral_congr fun padding => ?_
  rw [lintegral_evalDist_eq_tsum, lintegral_evalDist_eq_tsum, tsum_prEvent_bind_mul]
  simp only [tsum_prEvent_pure_mul]

private theorem meanIndependentMemoMass_le_of_cells (D : Finset Bytes)
    (mass : Setup → (Bytes → HashOutput) → (Bytes → Digest) → ℝ≥0∞) (bound : ℝ≥0∞)
    (cellBound : ∀ (seed : Digest) (pad : Padding) base memo,
      let : MeasurableSpace Cells := ⊤
      ∫⁻ cells, mass ⟨seed, seed, (cells, pad)⟩ base memo ∂𝒟[$ᵗ Cells] ≤ bound) :
    meanIndependentMemoMass D mass ≤ bound := by
  let : MeasurableSpace Digest := ⊤
  let : MeasurableSpace (suffixDomain D → HashOutput) := ⊤
  let : MeasurableSpace (closeRandomizerDomain D → HashOutput) := ⊤
  let : MeasurableSpace Padding := ⊤
  let : MeasurableSpace Cells := ⊤
  rw [meanIndependentMemoMass_eq_cells_last]
  calc
    _ ≤ ∫⁻ _ : Digest, ∫⁻ _ : suffixDomain D → HashOutput,
        ∫⁻ _ : closeRandomizerDomain D → HashOutput, ∫⁻ _ : Padding, bound
        ∂𝒟[$ᵗ Padding] ∂𝒟[$ᵗ (closeRandomizerDomain D → HashOutput)]
        ∂𝒟[$ᵗ (suffixDomain D → HashOutput)] ∂𝒟[$ᵗ Digest] :=
      lintegral_mono fun seed => lintegral_mono fun tape => lintegral_mono fun table =>
        lintegral_mono fun pad => cellBound seed pad _ _
    _ = _ := by simp only [lintegral_const, evalDist_apply_univ_eq_one, mul_one]

/-- The full-table verifier on the independent-memo reference output hits an unavailable
canonical cell with probability at most `3929 / 2 ^ 128`. This charge concerns final
verification alone. The signing and direct-query execution uses the open table. -/
private theorem meanIndependentMemoMass_verifierHit_le
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (D : Finset Bytes) :
    meanIndependentMemoMass D (fun setup base memo =>
      ENNReal.ofReal (wireVerifierHitMass a setup base memo)) ≤
      (3929 / 2 ^ 128 : ℝ≥0∞) := by
  apply meanIndependentMemoMass_le_of_cells
  intro seed padding base memo
  let : MeasurableSpace Cells := ⊤
  dsimp only
  rw [lintegral_evalDist_eq_tsum, tsum_fintype]
  simp only [SampleableType.prEvent_uniformSample_eq_singleton]
  unfold wireVerifierHitMass
  rw [← ofReal_expect_eq_sum_mul _ (fun cells =>
    verifierHitMass_nonneg QuantumGame.Address.bytes base memo .instruments (program a) []
      (a.initial.prod (SubState.basis ())) (fun leaf => (wireOutput B E leaf).1)
      ⟨seed, seed, (cells, padding)⟩)]
  have bound := expect_verifierHitMass_le QuantumGame.Address.bytes base memo .instruments
    (program a) [] (a.initial.prod (SubState.basis ())) (fun leaf => (wireOutput B E leaf).1)
    seed seed padding
  refine (ENNReal.ofReal_le_ofReal bound).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  calc
    _ ≤ (3929 : ℝ≥0∞) * (1 / 2 ^ 128) := by
      gcongr
      exact (ENNReal.ofReal_le_ofReal
        (a.initial.prod (SubState.basis ())).trace_re_le_one).trans_eq ENNReal.ofReal_one
    _ = _ := by rw [one_div, div_eq_mul_inv]

/-- The full-table verifier's winning mass without an unopened match on the open
execution's output. The signer and the adversary use the open table. -/
noncomputable def openWireFullVerifierNoHitWinMass (a : Adversary B E (PublicKeyCore FIPS205.core))
    (setup : Setup) (base : Bytes → HashOutput) (memo : Bytes → Digest) : ℝ≥0∞ :=
  let : MeasurableSpace (List HashOutput × WireLeaf B E) := ⊤
  (referenceTerminal QuantumGame.Address.bytes base memo .instruments setup
    (program a setup.pk) []).outcomeMeasure (a.initial.prod (SubState.basis ()))
      (wireAcceptanceEvent (fun leaf => (wireOutput B E leaf).1) setup
        (wireFresh B E) (fun _ => full setup base) ∩
        {b | ¬ VerifierHit base setup b.1 (wireOutput B E b.2).1})

open Classical in
/-- Winning mass with full-table verification of the open run, restricted to publicly
separated keys and outputs without an unopened match under the independent memo sampler. -/
noncomputable def meanPrefixSeparatedFullVerifierNoHitWinMass
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (D : Finset Bytes) : ℝ≥0∞ :=
  meanIndependentMemoMass D fun setup base memo =>
    if ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root) then
      openWireFullVerifierNoHitWinMass a setup base memo
    else 0

/-- Independent-memo open-verifier acceptance is bounded by full-verifier
acceptance without an unopened match, plus `3929 / 2 ^ 128`. Both decisions use
the same reference execution. -/
theorem meanPrefixSeparatedIndependentMemoWireWinMass_le_fullVerifierNoHit
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (D : Finset Bytes) :
    meanPrefixSeparatedIndependentMemoWireWinMass a D ≤
      meanPrefixSeparatedFullVerifierNoHitWinMass a D + (3929 / 2 ^ 128 : ℝ≥0∞) := by
  classical
  refine le_trans ?_ (add_le_add le_rfl (meanIndependentMemoMass_verifierHit_le a D))
  unfold meanPrefixSeparatedIndependentMemoWireWinMass meanPrefixSeparatedFullVerifierNoHitWinMass
    meanIndependentMemoMass
  dsimp only
  let : MeasurableSpace (Digest × MemoDraw D) := ⊤
  rw [← lintegral_add_right _ .of_discrete]
  apply lintegral_mono
  intro data
  dsimp only
  split_ifs
  · exact zero_le
  · exact (referenceTerminal_accept_le_add_verifierHitMass QuantumGame.Address.bytes _
      _ .instruments (program a) [] (a.initial.prod (SubState.basis ()))
      (fun leaf => (wireOutput B E leaf).1) _ (wireFresh B E)).2

end SLHDSA.SHAKE128s.CanonicalOverlay
