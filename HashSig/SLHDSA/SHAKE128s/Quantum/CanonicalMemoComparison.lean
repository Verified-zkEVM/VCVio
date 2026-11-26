/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalMemoSampling
public import HashSig.SLHDSA.SHAKE128s.Quantum.RandomizerDisagreement
import all HashSig.SLHDSA.SHAKE128s.Quantum.RandomizerAlias
import all HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalTerminal
import all HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalMemoSampling
import all HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalOpenExperiment
import all VCVio.Quantum.Comp.HistoryEventHybrid
import all VCVio.Quantum.Comp.HistoryHybrid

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

open QuantumGame QuantumComp RandomizerGate ShareGame
open SLHDSA.SHAKE128s.CanonicalGraph (Cells Padding)

variable {B : ℕ} {E : QReg}

local notation "extendHashTable" => OracleComp.extendTable (R := fun _ : Bytes => HashOutput)

private abbrev WireSpec (B : ℕ) := referenceSpec (QuantumGame.Address B)
private abbrev WireHist := List HashOutput
private abbrev WireOutcome (B : ℕ) (E : QReg) := WireHist × WireLeaf B E

private def forgeryNonce (leaf : WireLeaf B E) : Option Digest :=
  (Signature.fromBytes? (wireOutput B E leaf).1.signature).map Signature.randomizer

private def signingNonce (memo : Bytes → Digest) : (WireSpec B).Port → Option Digest
  | .inl _ => none
  | .inr request => request.frame.map memo

open Classical in
/-- The stopped reference run pays at most one uniform slice-key guess per signing
request and one for the parsed terminal nonce, for any ordinary acceptance event. -/
private theorem keyAverage_stoppedWireMass_le
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (setup : Setup)
    (base : Bytes → HashOutput) (memo : Bytes → Digest) (q s : ℕ)
    (cap : ∀ pk, (a.main pk).Within q s) (event : Set (WireOutcome B E)) :
    let : MeasurableSpace (WireOutcome B E) := ⊤
    let x := program a setup.pk
    let initial := a.initial.prod (SubState.basis ())
    let loc := fun i (_ : WireHist) => signingNonce (B := B) memo i
    let stop := fun key i h => decide (loc i h = some key)
    let cut := fun key => x.stopBeforeQuery (fun _ _ h => h)
      (referenceLedger (QuantumGame.Address B)) (stop key) []
    let accept (key : Digest) (b : WireOutcome B E) :=
      decide (b ∈ event) || decide (forgeryNonce b.2 = some key)
    let w : ℝ≥0∞ := (2 ^ 128 : ℝ≥0∞)⁻¹
    let measure := fun key => historyEventMass
      (fun _ _ h => h) (referenceLedger (QuantumGame.Address B)) (QReg.of Unit)
      (fun o _ => (LocalSig.Interp.instruments o).frame Unit)
      (fun i E e h =>
        (referenceRuntime QuantumGame.Address.bytes base memo setup h).queryStep i E e)
      (acceptStopped (accept key)) (cut key) [] initial.matrix
    (∑' key : Digest, w * measure key) ≤
      (referenceTerminal QuantumGame.Address.bytes base memo .instruments setup x []
        ).outcomeMeasure initial event + ((s : ℝ≥0∞) + 1) / 2 ^ 128 := by
  classical
  intro _ x initial loc stop cut accept w measure
  have hs := wireProgram_signingBound _ [] (cap (Bridge.pkMap setup.pk))
  let selected : (WireSpec B).Port → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let localHistory := fun {A : QReg} (o : (LocalSig.instruments).Op A)
    (_ : (LocalSig.instruments).Outcome o) (h : WireHist) => h
  let ledger := referenceLedger (QuantumGame.Address B)
  let localStep := fun {A : QReg} (o : (LocalSig.instruments).Op A) (_ : WireHist) =>
    (LocalSig.Interp.instruments o).frame Unit
  let queryStep := fun {A : QReg} (i : (WireSpec B).Port) (E : QReg)
    (e : A ≃ (WireSpec B).In i × E) (h : WireHist) =>
      (referenceRuntime QuantumGame.Address.bytes base memo setup h).queryStep i E e
  let ordinary := fun (b : WireOutcome B E) => decide (b ∈ event)
  let stoppedMass key := stopMass localHistory ledger (stop key) (QReg.of Unit) localStep
    queryStep x [] initial.matrix
  let mass ok := historyEventMass localHistory ledger (QReg.of Unit) localStep queryStep ok
    x [] initial.matrix
  have hstep (key : Digest) : measure key ≤ stoppedMass key + mass (accept key) := by
    change historyEventMass localHistory ledger (QReg.of Unit) localStep queryStep
      (acceptStopped (accept key)) (cut key) [] initial.matrix ≤ _
    rw [historyEventMass_acceptStopped_eq_add localHistory ledger (stop key) (QReg.of Unit)
      localStep queryStep (accept key) x [] initial.matrix]
    exact add_le_add le_rfl (historyEventMass_acceptUnstopped_le localHistory ledger (stop key)
      (QReg.of Unit) localStep queryStep (accept key) x [] initial.posSemidef)
  have trace_le : ENNReal.ofReal initial.matrix.trace.re ≤ 1 :=
    (ENNReal.ofReal_le_ofReal initial.trace_re_le_one).trans_eq ENNReal.ofReal_one
  have hit_signs (i : (WireSpec B).Port) (h : WireHist) (key : Digest)
      (hit : loc i h = some key) : selected i = true := by
    cases i with
    | inl u => simp [loc, signingNonce] at hit
    | inr request => rfl
  have charge_eq : (fun i => (selected i).toNat) = signingCharge (B := B) := by
    funext i
    cases i <;> rfl
  have hsigning : x.IsQueryChargeBound (fun i => (selected i).toNat) s := by
    rw [charge_eq]
    exact hs
  have hc : (Fintype.card Digest : ℝ≥0∞) = 2 ^ 128 := by
    rw [show Fintype.card Digest = 2 ^ 128 from Fintype.card_bitVec _,
      Nat.cast_pow, Nat.cast_ofNat]
  have sum_sign : (∑ key : Digest, w * stoppedMass key) ≤ (s : ℝ≥0∞) / 2 ^ 128 := by
    have hstop := average_key_stopMass_le localHistory ledger (QReg.of Unit) localStep
      queryStep selected loc hit_signs x [] initial.posSemidef hsigning
    rw [hc] at hstop
    refine hstop.trans ?_
    calc
      _ ≤ (s : ℝ≥0∞) * 1 / 2 ^ 128 := by gcongr
      _ = _ := by rw [mul_one]
  have sum_term : (∑ key : Digest, w * mass (accept key)) ≤ mass ordinary + 1 / 2 ^ 128 := by
    have hterm := uniform_historyEventMass_le_add_guess localHistory ledger (QReg.of Unit)
      localStep queryStep ordinary accept (fun b => forgeryNonce b.2) x []
      initial.posSemidef (fun k b h => by simpa [accept, ordinary] using h)
    rw [hc] at hterm
    refine hterm.trans ?_
    calc
      _ ≤ mass ordinary + (2 ^ 128 : ℝ≥0∞)⁻¹ * 1 := by gcongr
      _ = _ := by rw [mul_one, one_div]
  have mass_ordinary : mass ordinary =
      (referenceTerminal QuantumGame.Address.bytes base memo .instruments setup x []
        ).outcomeMeasure initial event := by
    let : MeasurableSpace (WireOutcome B E) := ⊤
    exact historyEventMass_eq_outcomeMeasure localHistory ledger (QReg.of Unit) localStep
      queryStep event (by trivial) x [] initial
  rw [tsum_fintype]
  calc
    _ ≤ ∑ key : Digest, w * (stoppedMass key + mass (accept key)) :=
      Finset.sum_le_sum fun key _ => mul_le_mul_right (hstep key) w
    _ = (∑ key : Digest, w * stoppedMass key) + ∑ key : Digest, w * mass (accept key) := by
      simp only [mul_add, Finset.sum_add_distrib]
    _ ≤ (s : ℝ≥0∞) / 2 ^ 128 + (mass ordinary + 1 / 2 ^ 128) :=
      add_le_add sum_sign sum_term
    _ = _ := by
      simp only [mass_ordinary, div_eq_mul_inv, add_mul]
      ac_rfl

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
      unfold measure historyEventMass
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

/-- The root comparison after sampling the independent memo and baseline table. The
signing and verifier alias allowance is one uniform key guess per request and one
for the terminal forgery. The direct-query charge depends only on the hash cap. -/
theorem rpow_inv_two_meanPatchedMemoWireWinMass_le
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (D : Finset Bytes) (q s : ℕ)
    (cap : ∀ pk, (a.main pk).Within q s) :
    (meanPatchedMemoWireWinMass a D) ^ (2⁻¹ : ℝ) ≤
      (meanIndependentMemoWireWinMass a D + ((s : ℝ≥0∞) + 1) / 2 ^ 128) ^ (2⁻¹ : ℝ) +
        2 * (q : ℝ≥0∞) / 2 ^ 64 :=
  rpow_inv_two_meanPatchedMemoWireWinMass_le_of_pointwise a D (openWireWinMass a) _ _
    (fun seed labels tape table => rpow_inv_two_keyAverage_patchedMemo_le
      a D seed labels tape table q s cap)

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

/-- The stock wire advantage is bounded by the open game with an independent finite
suffix tape, the alias allowance, the two root hybrid charges, and the excluded setup
mass. The finite tables use their fixed fallback outside their domains. -/
theorem advantage_le_meanIndependentMemoWireWinMass
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (D : Finset Bytes)
    (hc : canonicalDomain ⊆ D) (ha : analysisDomain FIPS205.scheme a ⊆ D)
    (q s : ℕ) (cap : ∀ pk, (a.main pk).Within q s) :
    advantage a ≤
      ((meanIndependentMemoWireWinMass a D + ((s : ℝ≥0∞) + 1) / 2 ^ 128) ^ (2⁻¹ : ℝ) +
        2 * (q : ℝ≥0∞) / 2 ^ 64 + wireHiddenRootCharge q) ^ (2 : ℕ) +
        (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞)) := by
  refine (advantage_le_meanPatchedMemoWireWinMass a D hc ha q s cap).trans
    (add_le_add ?_ le_rfl)
  exact pow_le_pow_left' (add_le_add (rpow_inv_two_meanPatchedMemoWireWinMass_le a D q s cap)
    le_rfl) 2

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
