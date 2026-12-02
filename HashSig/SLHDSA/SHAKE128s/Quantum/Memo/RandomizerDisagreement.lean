/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Randomizer.Domain
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Hybrid
public import VCVio.Quantum.Comp.StopBeforeQuery
import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.RandomizerAlias
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.RankPrefix

/-!
# Direct-query weight of the randomizer slice

At a fixed signing ledger, replacing the randomizer slice in the open table can affect
a coherent call only at addresses whose first block identifies the slice key. The
key-averaged difference is bounded on any family of incoming states dominated by a
common reference state.
-/

public section

open Quantum Matrix
open scoped ComplexOrder ENNReal Kronecker

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open RandomizerGate

local notation "extendHashTable" => OracleComp.extendTable (R := fun _ : Bytes => HashOutput)

open Classical in
/-- Programming the raw suffix tape contributes at most `4 / 2 ^ 128` times the
common trace to the mean squared direct-query difference. This estimate allows
key-dependent substates, as arise after stopping before a signing alias. -/
theorem uniform_suffixSlice_disagreement_le {X E : Type} [Fintype X] [DecidableEq X]
    [Fintype E] [DecidableEq E]
    (address : X → Bytes) (D : Finset Bytes) (setup : Setup) (served : List HashOutput)
    (tape : suffixDomain D → HashOutput) (table : closeRandomizerDomain D → HashOutput)
    (ρ : Digest → Matrix ((X × ForsCoverage.DigestBits) × E)
      ((X × ForsCoverage.DigestBits) × E) ℂ)
    (common : Matrix ((X × ForsCoverage.DigestBits) × E)
      ((X × ForsCoverage.DigestBits) × E) ℂ)
    (common_pos : common.PosSemidef) (positive : ∀ key, (ρ key).PosSemidef)
    (dominated : ∀ key, (common - ρ key).PosSemidef) :
    let base := extendHashTable (closeRandomizerDomain D) table
    let patched := fun key => extendHashTable (closeRandomizerDomain D)
      (OracleComp.replaceTableSlice (suffixEmbedding D key setup.publicSeed) tape table)
    let f := fun x => ForsCoverage.bitsEquiv (reference setup served base (address x))
    let g := fun key x => ForsCoverage.bitsEquiv (reference setup served (patched key) (address x))
    (∑' key : Digest, (2 ^ 128 : ℝ≥0∞)⁻¹ * ENNReal.ofReal
      (MatrixMap.conj ((oracleUnitary f - oracleUnitary (g key)) ⊗ₖ
        (1 : Matrix E E ℂ)) (ρ key)).trace.re) ≤
      (4 / 2 ^ 128 : ℝ≥0∞) * ENNReal.ofReal common.trace.re := by
  classical
  intro base patched f g
  let S : Digest → Set X := fun key => {x | prfGuess (address x) = key}
  have off (key : Digest) (x : X) (hx : x ∉ S key) : f x = g key x := by
    apply congrArg ForsCoverage.bitsEquiv
    apply reference_eq_of_base_eq
    symm
    apply extendTable_replaceSuffixSlice_of_not_format
    rintro ⟨suffix, overlap⟩
    exact hx (by rw [Set.mem_ofPred_eq, overlap, prfGuess_randomizerInput])
  have unique (x : X) (k l : Digest) (hk : x ∈ S k) (hl : x ∈ S l) : k = l :=
    (show prfGuess (address x) = k from hk).symm.trans hl
  have h := uniform_oracle_disagreement_le (K := Digest) (X := X)
    (Y := ForsCoverage.DigestBits) (D := E) (fun _ => f) g S off unique ρ common
    common_pos positive dominated
  simpa only [show Fintype.card Digest = 2 ^ 128 from Fintype.card_bitVec _,
    Nat.cast_pow, Nat.cast_ofNat] using h

private theorem sub_kronecker_one {X : Type*} (U V : Matrix X X ℂ) :
    U ⊗ₖ (1 : Matrix Unit Unit ℂ) - V ⊗ₖ (1 : Matrix Unit Unit ℂ) =
      (U - V) ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
  ext a b
  simp [kroneckerMap_apply]

/-- For each direct-query rank of a stopped reference run, the key-averaged squared
Kraus difference is at most `4 / 2 ^ 128` times the initial trace. Both families
use the baseline signing response, and the reference before stopping is shared
across all slice keys. -/
theorem uniform_rankSuffixSliceWeight_le {X : Type} [Fintype X] [DecidableEq X]
    {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (address : X → Bytes) (D : Finset Bytes) (setup : Setup)
    (tape : suffixDomain D → HashOutput) (table : closeRandomizerDomain D → HashOutput)
    (memo : Bytes → Digest) (x : QuantumComp L (referenceSpec X) Z A)
    (stop : Digest → (referenceSpec X).Port → List HashOutput → Bool)
    (served : List HashOutput) (initial : SubState (A × Unit)) (rank : ℕ) :
    let base := extendHashTable (closeRandomizerDomain D) table
    let patched := fun key => extendHashTable (closeRandomizerDomain D)
      (OracleComp.replaceTableSlice (suffixEmbedding D key setup.publicSeed) tape table)
    let steps := fun h => (referenceRuntime address base memo setup h).step
    let operators := fun b h => tableKraus address (reference setup h b)
      (signingResult memo setup (reference setup h base))
    let cut := fun key =>
      x.stopBeforeQuery (fun _ _ h => h) (referenceLedger X) (stop key) served
    (∑' key : Digest, (2 ^ 128 : ℝ≥0∞)⁻¹ *
      QuantumRuntime.rankKrausWeight I (referenceDirect X) (fun _ _ h => h) (referenceLedger X)
        (SubState.basis ()) (s₀ := steps)
        (fun h i r => operators base h i r - operators (patched key) h i r)
        (cut key) served initial.matrix rank) ≤
      (4 / 2 ^ 128 : ℝ≥0∞) * ENNReal.ofReal initial.matrix.trace.re := by
  classical
  intro base patched steps operators cut
  let original := referencePrefix address base memo I setup x served rank
  let stopped := fun key => referencePrefix address base memo I setup (cut key) served rank
  have hd (key : Digest) (a : QueryArrival (referenceSpec X) (List HashOutput)) :
      (original.branch a initial.matrix - (stopped key).branch a initial.matrix).PosSemidef := by
    unfold original stopped referencePrefix cut
    exact QuantumComp.rankPrefix_sub_stopBeforeQuery_posSemidef _ _ (stop key) _ _ _
      (referenceDirect X) x served rank a initial.posSemidef
  simp only [QuantumRuntime.rankKrausWeight_eq, DSubInstrument.branchWeight_eq_tsum,
    ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  calc
    _ ≤ ∑' a, (4 / 2 ^ 128 : ℝ≥0∞) *
        ENNReal.ofReal (original.branch a initial.matrix).trace.re := by
      refine tsum_le_tsum fun a => ?_
      rcases a with ⟨h, B, i, E, e⟩
      cases i with
      | inl u =>
        cases u
        change B.carrier ≃ (X × ForsCoverage.DigestBits) × E.carrier at e
        let a : QueryArrival (referenceSpec X) (List HashOutput) := ⟨h, B, .inl (), E, e⟩
        let common := QuantumRuntime.callInput e Unit (original.branch a initial.matrix)
        let ρ := fun key => QuantumRuntime.callInput e Unit ((stopped key).branch a initial.matrix)
        have hc := QuantumRuntime.posSemidef_callInput e
          (original.posSemidef_branch_apply a initial.posSemidef)
        have hp (key : Digest) := QuantumRuntime.posSemidef_callInput e
          ((stopped key).posSemidef_branch_apply a initial.posSemidef)
        have hdom (key : Digest) : (common - ρ key).PosSemidef := by
          dsimp only [common, ρ]
          rw [← map_sub]
          exact QuantumRuntime.posSemidef_callInput e (hd key a)
        have bound := uniform_suffixSlice_disagreement_le address D setup h tape table
          ρ common hc hp hdom
        dsimp only [common] at bound
        rw [QuantumRuntime.trace_callInput] at bound
        simp only [QuantumRuntime.arrivalKrausWeight_eq]
        change (∑' key : Digest, (2 ^ 128 : ℝ≥0∞)⁻¹ *
          ∑' r : Unit, ENNReal.ofReal (MatrixMap.conj
            (operators base h (.inl ()) r - operators (patched key) h (.inl ()) r)
            (ρ key)).trace.re) ≤ _
        have sumUnit (g : Unit → ℝ≥0∞) : (∑' r, g r) = g () := by simp [tsum_fintype]
        simp only [sumUnit]
        refine le_trans (le_of_eq (tsum_congr fun key => ?_)) bound
        apply congrArg ((2 ^ 128 : ℝ≥0∞)⁻¹ * ·)
        apply congrArg (fun U => ENNReal.ofReal (MatrixMap.conj U (ρ key)).trace.re)
        simp only [operators, tableKraus_direct]
        exact sub_kronecker_one _ _
      | inr request =>
        let a : QueryArrival (referenceSpec X) (List HashOutput) := ⟨h, B, .inr request, E, e⟩
        let weight (key : Digest) :=
          QuantumRuntime.arrivalKrausWeight (D := QReg.of Unit)
            (fun h i r => operators base h i r - operators (patched key) h i r)
            a ((stopped key).branch a initial.matrix)
        change (∑' key, (2 ^ 128 : ℝ≥0∞)⁻¹ * weight key) ≤ _
        have zero (key : Digest) : weight key = 0 := by
          dsimp only [weight]
          rw [QuantumRuntime.arrivalKrausWeight_eq]
          change (∑' r : SigningResult, ENNReal.ofReal (MatrixMap.conj
            (operators base h (.inr request) r - operators (patched key) h (.inr request) r)
            (QuantumRuntime.callInput e Unit ((stopped key).branch a initial.matrix))).trace.re) = 0
          have eq (r : SigningResult) :
              operators base h (.inr request) r = operators (patched key) h (.inr request) r :=
            tableKraus_signing_eq address _ _ _ request r
          simp only [eq, sub_self, MatrixMap.conj_zero, LinearMap.zero_apply, Matrix.trace_zero,
            Complex.zero_re, ENNReal.ofReal_zero, tsum_zero]
        simp only [zero, mul_zero, tsum_zero]
        exact zero_le
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      gcongr
      exact original.isCPTNIFamily.tsum_ofReal_trace_re_le initial.posSemidef

/-- Averaging the enlarged stopped events over slice keys adds a root charge of
`2q / 2^64`. The compared programs use the same signing operations. -/
theorem rpow_inv_two_meanStoppedSliceEvent_le {X : Type} [Fintype X] [DecidableEq X]
    {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (address : X → Bytes) (D : Finset Bytes) (setup : Setup)
    (tape : suffixDomain D → HashOutput) (table : closeRandomizerDomain D → HashOutput)
    (memo : Bytes → Digest) (x : QuantumComp L (referenceSpec X) Z A)
    (stop : Digest → (referenceSpec X).Port → List HashOutput → Bool)
    (accept : Digest → List HashOutput × (Σ B, Z B ⊕ Unit) → Bool)
    (served : List HashOutput) (initial : SubState (A × Unit))
    (q : ℕ) (cap : x.IsQueryBoundAt (.inl ()) q) :
    let base := extendHashTable (closeRandomizerDomain D) table
    let patched := fun key => extendHashTable (closeRandomizerDomain D)
      (OracleComp.replaceTableSlice (suffixEmbedding D key setup.publicSeed) tape table)
    let steps := fun b h => (tableRuntime address (reference setup h b)
      (signingResult memo setup (reference setup h base))).step
    let cut := fun key =>
      x.stopBeforeQuery (fun _ _ h => h) (referenceLedger X) (stop key) served
    let mass b key :=
      QuantumComp.historyEventMass (fun _ _ h => h) (referenceLedger X) (QReg.of Unit)
        (fun o _ => (I o).frame Unit)
        (fun i E e h => (QuantumRuntime.mk (QReg.of Unit) (SubState.basis ()) (steps (b key) h)
          ).queryStep i E e)
        (accept key) (cut key) served initial.matrix
    (∑' key, (2 ^ 128 : ℝ≥0∞)⁻¹ * mass patched key) ^ (2⁻¹ : ℝ) ≤
      (∑' key : Digest, (2 ^ 128 : ℝ≥0∞)⁻¹ * mass (fun _ => base) key) ^ (2⁻¹ : ℝ) +
        2 * (q : ℝ≥0∞) / 2 ^ 64 := by
  intro base patched steps cut mass
  let operators := fun b h => tableKraus address (reference setup h b)
    (signingResult memo setup (reference setup h base))
  have kraus (b : Bytes → HashOutput) h i r :
      (steps b h i).branch r = MatrixMap.conj (operators b h i r) :=
    tableRuntime_step_eq_kraus address _ _ i r
  have same (key : Digest) h (i : (referenceSpec X).Port) r
      (hi : referenceDirect X i = false) :
      operators base h i r = operators (patched key) h i r := by
    cases i with
    | inl u => simp [referenceDirect] at hi
    | inr request => exact tableKraus_signing_eq address _ _ _ request r
  have selects (i : (referenceSpec X).Port) : referenceDirect X i = true ↔ i = .inl () := by
    cases i with
    | inl u => cases u; simp [referenceDirect]
    | inr request => simp [referenceDirect]
  have rank (n : ℕ) :
      (∑' key : Digest, (2 ^ 128 : ℝ≥0∞)⁻¹ *
        QuantumRuntime.rankKrausWeight I (referenceDirect X) (fun _ _ h => h) (referenceLedger X)
          (SubState.basis ()) (s₀ := steps base)
          (fun h i r => operators base h i r - operators (patched key) h i r)
          (cut key) served initial.matrix n) ≤ (4 / 2 ^ 128 : ℝ≥0∞) := by
    refine (uniform_rankSuffixSliceWeight_le I address D setup tape table memo x stop served
      initial n).trans ?_
    have htrace : ENNReal.ofReal initial.matrix.trace.re ≤ 1 := by
      simpa using ENNReal.ofReal_le_ofReal initial.trace_re_le_one
    calc
      _ ≤ (4 / 2 ^ 128 : ℝ≥0∞) * 1 := by gcongr
      _ = _ := mul_one _
  have h := QuantumRuntime.rpow_inv_two_meanHistoryEventMass_le I (referenceDirect X)
    (fun _ _ h => h) (referenceLedger X) (SubState.basis ()) (fun _ : Digest => (2 ^ 128 : ℝ≥0∞)⁻¹)
    (fun _ => kraus base) (fun key => kraus (patched key)) same accept cut served
    initial.posSemidef (.inl ()) selects q
    (fun key => cap.stopBeforeQuery _ _ (stop key) served) _ rank
  have charge : (4 / 2 ^ 128 : ℝ≥0∞) = (2 / 2 ^ 64 : ℝ≥0∞) ^ (2 : ℕ) := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num
  have root : (4 / 2 ^ 128 : ℝ≥0∞) ^ (2⁻¹ : ℝ) = 2 / 2 ^ 64 := by
    rw [charge, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [root] at h
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm] using h

end SLHDSA.SHAKE128s.CanonicalOverlay
