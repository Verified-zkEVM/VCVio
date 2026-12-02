/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.Sampling
public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.RandomizerDisagreement
import all HashSig.SLHDSA.SHAKE128s.Quantum.Memo.RandomizerAlias
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Terminal
import all HashSig.SLHDSA.SHAKE128s.Quantum.Memo.Sampling
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.OpenExperiment
import VCVio.Quantum.Comp.HistoryEventHybrid

/-!
# Comparing the patched and independent memo at fixed canonical data

Stop before the first signing request whose nonce equals the slice key. At a terminal
forgery give the same allowance to its parsed nonce. The two tables then give equal
honest responses throughout the stopped prefix, and the rank hybrid charges only the
adversary's direct calls.
-/

public section

open Quantum OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumGame QuantumComp RandomizerGate
open SLHDSA.SHAKE128s.CanonicalGraph (Cells Padding)

variable {B : ℕ} {E : QReg}

local notation "extendHashTable" => OracleComp.extendTable (R := fun _ : Bytes => HashOutput)

open Classical in
/-- At fixed public seed, canonical labels, tape and baseline raw table, replacing the
programmed randomizer slice by the baseline increases the root bound by the direct
query term. The bound adds a signing and terminal alias allowance to the independent-memo
winning mass. The setup filter applies to the patched side. -/
theorem rpow_inv_two_keyAverage_patchedMemo_le
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (D : Finset Bytes) (seed : Digest)
    (labels : Cells × Padding) (tape : suffixDomain D → HashOutput)
    (table : closeRandomizerDomain D → HashOutput) (q s : ℕ)
    (cap : ∀ pk, (a.main pk).Within q s) :
    let base := extendHashTable (closeRandomizerDomain D) table
    let patched := fun key => extendHashTable (closeRandomizerDomain D)
      (replaceTableSlice (suffixEmbedding D key seed) tape table)
    let memo := Hashing.truncate ∘ extendHashTable (suffixDomain D) tape
    (∑' key : Digest, (2 ^ 128 : ℝ≥0∞)⁻¹ *
      if (⟨key, seed, labels⟩ : Setup).Good then
        openWireWinMass a (⟨key, seed, labels⟩ : Setup) (patched key) memo
      else 0) ^ (2⁻¹ : ℝ) ≤
      (openWireWinMass a ⟨seed, seed, labels⟩ base memo +
        ((s : ℝ≥0∞) + 1) / 2 ^ 128) ^ (2⁻¹ : ℝ) + 2 * (q : ℝ≥0∞) / 2 ^ 64 := by
  classical
  intro base patched memo
  let setup : Setup := ⟨seed, seed, labels⟩
  let setupKey (key : Digest) : Setup := ⟨key, seed, labels⟩
  let x := program a setup.pk
  let initial := a.initial.prod (SubState.basis ())
  let loc := fun i (_ : WireHist) => signingNonce (B := B) memo i
  let stop := fun key i h => decide (loc i h = some key)
  let cut := fun key => x.stopBeforeQuery (fun _ _ h => h)
    (referenceLedger (QuantumGame.Address B)) (stop key) []
  let forge := fun leaf => (wireOutput B E leaf).1
  let fresh := wireFresh B E
  let event (setup : Setup) (table : Bytes → HashOutput) :=
    wireAcceptanceEvent forge setup fresh (fun served => reference setup served table)
  let accept (key : Digest) (b : WireOutcome B E) :=
    decide (b ∈ event setup base) || decide (forgeryNonce b.2 = some key)
  let w : ℝ≥0∞ := (2 ^ 128 : ℝ≥0∞)⁻¹
  let query (b h) := (tableRuntime (QuantumGame.Address.bytes (B := B)) (reference setup h b)
    (signingResult memo setup (reference setup h base)))
  let measure := fun b key => historyEventMass
    (fun _ _ h => h) (referenceLedger (QuantumGame.Address B)) (QReg.of Unit)
    (fun o _ => (LocalSig.Interp.instruments o).frame Unit)
    (fun i E e h => (query b h).queryStep i E e)
    (acceptStopped (accept key)) (cut key) [] initial.matrix
  have hq : x.IsQueryBoundAt (.inl ()) q := wireProgram_queryBound _ [] (cap _)
  have root := rpow_inv_two_meanStoppedSliceEvent_le .instruments QuantumGame.Address.bytes
    D setup tape table memo x stop (fun key => acceptStopped (accept key)) [] initial q hq
  have outside (key : Digest) (input : Bytes)
      (h : ¬ ∃ suffix, input = Hashing.randomizerInput key seed suffix) :
      patched key input = base input :=
    extendTable_replaceSuffixSlice_of_not_format D key seed tape table h
  have hPatched (key : Digest) :
      (if (setupKey key).Good then openWireWinMass a (setupKey key) (patched key) memo else 0)
        ≤ measure (patched key) key := by
    by_cases hgood : (setupKey key).Good
    · rw [ite_eq_left hgood]
      have point (b : WireOutcome B E) (win : b ∈ event (setupKey key) (patched key)) :
          accept key b = true := by
        by_cases hAlias : forgeryNonce b.2 = some key
        · simp [accept, hAlias]
        · have safe (parsed : Signature)
              (hp : Signature.fromBytes? (forge b.2).signature = some parsed) :
              parsed.randomizer ≠ key := by
            intro he
            apply hAlias
            simp [forgeryNonce, forge, hp, he]
          have agree := mem_wireAcceptanceEvent_iff_of_no_prf_alias (setupKey key) forge fresh
            (patched key) base b hgood.1 safe (outside key)
          have hwin : b ∈ event setup base := (agree.mp win)
          simp [accept, hwin]
      let patchStep := fun h => referenceRuntime (QuantumGame.Address.bytes (B := B)) (patched key)
        memo (setupKey key) h
      have sameCut := referenceTerminal_stopBeforeSigningAlias_eq .instruments
        QuantumGame.Address.bytes base (patched key) memo (setupKey key) x [] (outside key)
      have stopEq : stop key = fun i _ => signingAlias memo key i := by
        funext i h
        cases i <;> simp [stop, loc, signingNonce, signingAlias]
      have moveCut :
          referenceTerminal QuantumGame.Address.bytes (patched key) memo .instruments
            (setupKey key) (cut key) [] =
          runWithHistory (QReg.of Unit) (fun _ _ h => h)
            (referenceLedger (QuantumGame.Address B))
            (fun o _ => (LocalSig.Interp.instruments o).frame Unit)
            (fun i E e h => (query (patched key) h).queryStep i E e) (cut key) [] := by
        unfold cut
        rw [stopEq]
        exact sameCut
      let : MeasurableSpace (WireOutcome B E) := ⊤
      have asMass :
          historyEventMass (fun _ _ h => h) (referenceLedger (QuantumGame.Address B))
            (QReg.of Unit) (fun o _ => (LocalSig.Interp.instruments o).frame Unit)
            (fun i E e h => (patchStep h).queryStep i E e)
            (fun b => decide (b ∈ event (setupKey key) (patched key))) x [] initial.matrix =
            openWireWinMass a (setupKey key) (patched key) memo :=
        historyEventMass_eq_outcomeMeasure (fun _ _ h => h)
          (referenceLedger (QuantumGame.Address B)) (QReg.of Unit)
          (fun o _ => (LocalSig.Interp.instruments o).frame Unit)
          (fun i E e h => (patchStep h).queryStep i E e) (event (setupKey key) (patched key))
          (by trivial) x [] initial
      have mono := historyEventMass_mono (fun _ _ h => h)
        (referenceLedger (QuantumGame.Address B)) (QReg.of Unit)
        (fun o _ => (LocalSig.Interp.instruments o).frame Unit)
        (fun i E e h => (patchStep h).queryStep i E e)
        (accept := fun b => decide (b ∈ event (setupKey key) (patched key)))
        (accept' := accept key) (fun b hb => point b (of_decide_eq_true hb)) x [] initial.matrix
      have stopped := historyEventMass_le_stopBeforeQuery (fun _ _ h => h)
        (referenceLedger (QuantumGame.Address B)) (stop key) (QReg.of Unit)
        (fun o _ => (LocalSig.Interp.instruments o).frame Unit)
        (fun i E e h => (patchStep h).queryStep i E e)
        (accept key) x [] initial.posSemidef
      refine asMass.symm.le.trans (mono.trans (stopped.trans_eq ?_))
      unfold measure
      simp only [historyEventMass_eq_branchWeight]
      change (referenceTerminal QuantumGame.Address.bytes (patched key) memo .instruments
        (setupKey key) (cut key) []).branchWeight _ _ = _
      rw [moveCut]
    · rw [ite_eq_right hgood]
      exact zero_le
  -- The reference event is bounded by ordinary acceptance and the two alias allowances.
  have hBaseline : (∑' key : Digest, w * measure base key) ≤
      openWireWinMass a setup base memo + ((s : ℝ≥0∞) + 1) / 2 ^ 128 := by
    exact keyAverage_stoppedWireMass_le a setup base memo q s cap (event setup base)
  refine (ENNReal.rpow_le_rpow (tsum_le_tsum fun key => mul_le_mul_right (hPatched key) w)
    (by norm_num : (0 : ℝ) ≤ 2⁻¹)).trans (root.trans ?_)
  exact add_le_add (ENNReal.rpow_le_rpow hBaseline (by norm_num)) le_rfl

/-- The memo comparison retains the restriction to publicly separated keys as joint
winning mass in the independent game. A setup failing public separation contributes
zero on the patched side, since it fails `Setup.Good` for every slice key. -/
theorem rpow_inv_two_meanPatchedMemoWireWinMass_le_prefixSeparated
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (D : Finset Bytes) (q s : ℕ)
    (cap : ∀ pk, (a.main pk).Within q s) :
    (meanPatchedMemoWireWinMass a D) ^ (2⁻¹ : ℝ) ≤
      (meanPrefixSeparatedIndependentMemoWireWinMass a D + ((s : ℝ≥0∞) + 1) / 2 ^ 128) ^
        (2⁻¹ : ℝ) + 2 * (q : ℝ≥0∞) / 2 ^ 64 := by
  classical
  unfold meanPrefixSeparatedIndependentMemoWireWinMass
  refine rpow_inv_two_meanPatchedMemoWireWinMass_le_of_pointwise a D _ _ _ ?_
  intro seed labels tape table base patched memo
  by_cases separated : ¬ HashSeparation.Possible (seed, (⟨seed, seed, labels⟩ : Setup).pk.root)
  · simpa only [ite_eq_left separated] using
      rpow_inv_two_keyAverage_patchedMemo_le a D seed labels tape table q s cap
  · have excluded (key : Digest) : ¬ (⟨key, seed, labels⟩ : Setup).Good :=
      fun good => separated good.2
    simp only [excluded, ite_false, mul_zero, tsum_zero, ENNReal.zero_rpow_of_pos
      (by norm_num : (0 : ℝ) < 2⁻¹), zero_le]

/-- The stock wire advantage reduces to joint winning mass on publicly separated
keys in the independent-memo open game. The stock setup charge already accounts
for the excluded public keys. -/
theorem advantage_le_meanPrefixSeparatedIndependentMemoWireWinMass
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (D : Finset Bytes)
    (hc : canonicalDomain ⊆ D) (ha : analysisDomain FIPS205.scheme a ⊆ D)
    (q s : ℕ) (cap : ∀ pk, (a.main pk).Within q s) :
    advantage a ≤
      ((meanPrefixSeparatedIndependentMemoWireWinMass a D + ((s : ℝ≥0∞) + 1) / 2 ^ 128) ^
          (2⁻¹ : ℝ) + 2 * (q : ℝ≥0∞) / 2 ^ 64 + wireHiddenRootCharge q) ^ (2 : ℕ) +
        (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞)) := by
  refine (advantage_le_meanPatchedMemoWireWinMass a D hc ha q s cap).trans
    (add_le_add ?_ le_rfl)
  exact pow_le_pow_left' (add_le_add
    (rpow_inv_two_meanPatchedMemoWireWinMass_le_prefixSeparated a D q s cap) le_rfl) 2

end SLHDSA.SHAKE128s.CanonicalOverlay
