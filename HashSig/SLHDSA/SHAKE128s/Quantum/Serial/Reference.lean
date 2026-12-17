/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Serial.Basic
public import HashSig.SLHDSA.SHAKE128s.Quantum.Serial.Constants
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.HarmonicBudget
import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.RandomizerAlias

/-!
# The serial bound: the reference terminal

On the projected reference, the stock terminal effect of a good key is paid by the leaf charges
of `JointProjectedCharges` and the target reads of the decompressed database
(`sum_projectedEffectMass_le`). This file states the per-leaf domination that connects the two as
the structure `StockTerminalDomination`, and proves from it the averaged reference bound
`sum_projectedEffectMass_le_of_domination`: over the cells and the good keys, the projected
effect mass is at most the FreshCoveredDigest mass of the publicly separated cells plus
`referenceTerm q s`.

`StockTerminalDomination` is an interface between the leaf analysis and the assembly. Its only
instance, `stockTerminalDomination` in `Serial.Domination`, is built from the first verifier read
of the decompressed database (`Serial.Witness`); the assembly in `Serial.Sides` and
`Serial.Assembly` takes the structure as an argument, so neither side imports the other.

## Main definitions

* `Serial.effectMass`: the stock effect mass of the stopped program under given runtime steps.
* `Serial.hitCharge`, `Serial.stopKeyCharge`, `Serial.freshCoveredCharge`: the leaf charges of the
  verifier hit, of the stopped and key-naming leaves, and of FreshCoveredDigest.
* `Serial.StockTerminalDomination`: the per-leaf domination of the stock effect on the projected
  leaf states.
-/

public section

open Quantum Matrix OracleComp
open scoped ENNReal ComplexOrder Kronecker

namespace SLHDSA.SHAKE128s.CanonicalOverlay.Serial

open QuantumGame QuantumComp QuantumRuntime ForsCoverage RandomizerGate
open SLHDSA.SHAKE128s.CanonicalGraph (Cells Padding)

variable {B : ℕ} {E : QReg} (a : Adversary B E (PublicKeyCore FIPS205.core))

/-- Runtime steps over the compressed database of the adversary's domain, chosen by the ledger. -/
abbrev Steps (a : Adversary B E (PublicKeyCore FIPS205.core)) :=
  ∀ (_ : List HashOutput) (i : (referenceSpec (QuantumGame.Address B)).Port),
    SubInstrument ((referenceSpec (QuantumGame.Address B)).In i ×
        QReg.of (Database (domain a) DigestBits))
      ((referenceSpec (QuantumGame.Address B)).Out i × QReg.of (Database (domain a) DigestBits))
      ((referenceSpec (QuantumGame.Address B)).Result i)

/-- The stock effect mass at the key `ck` under the runtime steps `steps`: the wire program,
stopped before a signing alias of the key, runs from the empty database, and each leaf pays the
stock effect of the tape at the key. -/
@[expose] noncomputable def effectMass (t : suffixes a → HashOutput) (seed : Digest)
    (pad : Padding) (ck : Cells × Digest) (steps : Steps a) : ℝ≥0∞ :=
  historyEffectMass (fun _ _ h => h) (referenceLedger (QuantumGame.Address B))
    (QReg.of (Database (domain a) DigestBits))
    (fun o _ => (LocalSig.Interp.instruments o).frame (QReg.of (Database (domain a) DigestBits)))
    (fun i E e h => (QuantumRuntime.mk (QReg.of (Database (domain a) DigestBits))
      (SubState.basis Database.empty) (steps h)).queryStep i E e)
    (stockEffect (domain a) (tape a t) (setup seed pad ck.1) ck.2)
    (cut a (memo a t) seed pad ck) [] (start a)

/-! ## The leaf charges -/

/-- The verifier-hit charge of a leaf: the weight of its projected leaf state on the decompressed
databases `f` whose full-table verifier, for the table `base key f`, queries an input matching an
unopened value. -/
@[expose] noncomputable def hitCharge
    (base : Digest → Database (domain a) DigestBits → Bytes → HashOutput)
    (forge : (Σ U, StockLeaf B E U ⊕ Unit) → Game.Forgery) (memo : Bytes → Digest)
    (seed : Digest) (pad : Padding) (ck : Cells × Digest)
    (b : List HashOutput × (Σ U, StockLeaf B E U ⊕ Unit)) : ℝ≥0∞ :=
  ENNReal.ofReal (verifierHitReadout (domain a) (base ck.2) (setup seed pad ck.1) b.1 (forge b.2)
    (projectedLeafState a memo seed pad ck b))

/-- The stop-and-key charge of a leaf: the trace of its projected leaf state when it is stopped,
or when `locate` names the key. -/
@[expose] noncomputable def stopKeyCharge
    (locate : List HashOutput × (Σ U, StockLeaf B E U) → Option Digest) (memo : Bytes → Digest)
    (seed : Digest) (pad : Padding) (ck : Cells × Digest)
    (b : List HashOutput × (Σ U, StockLeaf B E U ⊕ Unit)) : ℝ≥0∞ :=
  if acceptStopped (fun b => decide (locate b = some ck.2)) b then
    ENNReal.ofReal (projectedLeafState a memo seed pad ck b).trace.re else 0

/-- The FreshCoveredDigest charge of a leaf: the FreshCoveredDigest mass of its projected leaf
state at an ordinary leaf, and zero at a stopped leaf. -/
@[expose] noncomputable def freshCoveredCharge (memo : Bytes → Digest) (seed : Digest)
    (pad : Padding) (ck : Cells × Digest) (b : List HashOutput × (Σ U, StockLeaf B E U ⊕ Unit)) :
    ℝ≥0∞ :=
  unstoppedWeight (QReg.of (Database (domain a) DigestBits))
    (fun b => freshCoveredFinish (domain a) (setup seed pad ck.1) b.2.1 b.2.2 b.1) b
    (projectedLeafState a memo seed pad ck b)

/-! ## The domination interface -/

open Classical in
/-- **Domination of the stock terminal effect.** Fix the public seed, the padding and a suffix tape
`t`. The structure supplies tables `base`, leaf forgeries `forge`, a key locator `locate` and, for
each cell assignment and key, leaf and query index `m < 3824` of the verifier, a reader `reads` that
returns the cell of the decompressed database read at that index, if any. It asserts two facts at
every cell assignment and key `ck` whose setup `⟨key, seed, (cells, pad)⟩` is good, and at every
ordinary leaf `(h, w)` of the wire program stopped before a signing alias of the key.

* `reads_off`: a read that returns a cell still returns it when only that cell changes.
* `dominate`: on the leaf state of the projected reference with the memo of `t`, the trace of the
  stock effect of `t` at the key is at most the verifier-hit charge, the stop-and-key charge, the
  FreshCoveredDigest charge, and the trace of the readout of the databases on which some read
  returns a projected target cell holding a target value or blank. -/
structure StockTerminalDomination (t : suffixes a → HashOutput) (seed : Digest)
    (pad : Padding) where
  /-- The verifier tables, by key and decompressed database. -/
  base : Digest → Database (domain a) DigestBits → Bytes → HashOutput
  /-- The forgery of a leaf. -/
  forge : (Σ U, StockLeaf B E U ⊕ Unit) → Game.Forgery
  /-- The key named by an ordinary leaf, if any. -/
  locate : List HashOutput × (Σ U, StockLeaf B E U) → Option Digest
  /-- The cell of the decompressed database read for the first time at each query index of the
  verifier of a leaf. -/
  reads : Cells × Digest → List HashOutput × (Σ U, StockLeaf B E U) → Fin Bridge.verifierCap →
    Database (domain a) DigestBits → Option (domain a)
  reads_off : ∀ ck : Cells × Digest, (⟨ck.2, seed, (ck.1, pad)⟩ : Setup).Good →
    ∀ b m f f' p, reads ck b m f = some p → (∀ j, j ≠ p → f j = f' j) → reads ck b m f' = some p
  dominate : ∀ ck : Cells × Digest, (⟨ck.2, seed, (ck.1, pad)⟩ : Setup).Good →
    ∀ (h : List HashOutput) (U : QReg) (w : StockLeaf B E U),
      ENNReal.ofReal (MatrixMap.conj
          (stockEffect (domain a) (tape a t) (setup seed pad ck.1) ck.2 (h, ⟨U, .inl w⟩))
          (projectedLeafState a (memo a t) seed pad ck (h, ⟨U, .inl w⟩))).trace.re ≤
        hitCharge a base forge (memo a t) seed pad ck (h, ⟨U, .inl w⟩) +
          stopKeyCharge a locate (memo a t) seed pad ck (h, ⟨U, .inl w⟩) +
          freshCoveredCharge a (memo a t) seed pad ck (h, ⟨U, .inl w⟩) +
        ENNReal.ofReal (MatrixMap.conj ((1 : Matrix U U ℂ) ⊗ₖ
          readoutKraus (TargetRead (projectedTargets (domain a) (setup seed pad ck.1) h)
            (reads ck (h, ⟨U, w⟩))))
          (projectedLeafState a (memo a t) seed pad ck (h, ⟨U, .inl w⟩))).trace.re

/-! ## The reference bound -/

/-- The FreshCoveredDigest leaf sum of the projected reference with a fixed memo is the
FreshCoveredDigest mass of the projected run with that memo. -/
theorem tsum_freshCoveredFinish_eq_freshCoveredMass (seed : Digest) (pad : Padding)
    (memo : Bytes → Digest) (c : Cells) :
    ∑' b : List HashOutput × (Σ U, StockLeaf B E U),
        freshCoveredFinish (domain a) (setup seed pad c) b.2.1 b.2.2 b.1
          ((projectedHistoryRun (domain a) (address a) (setup seed pad c) memo
            LocalSig.Interp.instruments (program a (setup seed pad c).pk) []).branch b
              (start a)) =
      freshCoveredMass a seed pad memo c :=
  tsum_projectedHistoryRun_eq_deferredProjectedRun (domain a) (address a) (setup seed pad c) memo
    (fun U y h ρ => freshCoveredFinish (domain a) (setup seed pad c) U y h ρ)
    (fun U y h => freshCoveredFinish_zero (domain a) (setup seed pad c) U y h)
    (fun U y h _ g hg hpos => freshCoveredFinish_tsum (domain a) (setup seed pad c) U y h g hg hpos)
    (program a (setup seed pad c).pk) [] (start_posSemidef a)

/-- The verifier-cap and final-potential terms of `sum_projectedEffectMass_le` fit in
`3824 ε + Ψ + 2 · (63 / 2⁶⁴) √Ψ`. -/
theorem sq_rpow_add_le_verifier (q : ℕ) :
    (ENNReal.ofReal (Fintype.card (Fin Bridge.verifierCap) * 2⁻¹ ^ 128) ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal transitionConstant * q) ^ (2⁻¹ : ℝ)) ^ 2 ≤
      ENNReal.ofReal (3824 / 2 ^ 128 + potentialTerm q +
        2 * (63 / 2 ^ 64) * √(potentialTerm q)) := by
  have ht := transitionConstant_nonneg
  set u : ℝ := 3824 / 2 ^ 128
  set v : ℝ := transitionConstant * q
  have hu : Fintype.card (Fin Bridge.verifierCap) * (2 : ℝ)⁻¹ ^ 128 = u := by
    simp only [Fintype.card_fin, Bridge.verifierCap_eq, u, inv_pow]
    push_cast
    ring
  have hv₀ : 0 ≤ v := by positivity
  have hvψ : v ≤ potentialTerm q := by
    unfold potentialTerm
    nlinarith [releaseConstant_nonneg, (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  rw [hu, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul ht, ofReal_rpow_inv_two (by positivity),
    ofReal_rpow_inv_two hv₀, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsu : √u ≤ 63 / 2 ^ 64 := Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num [u]⟩
  have hsv : √v ≤ √(potentialTerm q) := Real.sqrt_le_sqrt hvψ
  rw [add_sq, Real.sq_sqrt (show 0 ≤ u by positivity), Real.sq_sqrt hv₀, add_right_comm]
  exact add_le_add (add_le_add le_rfl hvψ)
    (mul_le_mul (mul_le_mul_of_nonneg_left hsu (by positivity)) hsv (by positivity)
      (by positivity))

/-- A coarser estimate using only the unit upper bound for the verifier amplitude. -/
theorem sq_rpow_add_le_referenceTerm (q : ℕ) :
    (ENNReal.ofReal (Fintype.card (Fin Bridge.verifierCap) * 2⁻¹ ^ 128) ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal transitionConstant * q) ^ (2⁻¹ : ℝ)) ^ 2 ≤
      ENNReal.ofReal ((Bridge.verifierCap : ℝ) / 2 ^ 128 +
        potentialTerm q + 2 * √(potentialTerm q)) := by
  rw [show (Bridge.verifierCap : ℝ) = 3824 by norm_num [Bridge.verifierCap_eq]]
  refine (sq_rpow_add_le_verifier q).trans (ENNReal.ofReal_le_ofReal ?_)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))

open Classical in
/-- **The reference bound.** Assume the stock terminal effect is dominated on the projected leaf
states (`StockTerminalDomination`). For an adversary with at most `q` direct hash calls and `s`
signing requests, the stock effect mass of the projected reference with the memo of the tape,
averaged over the cells and the good keys, is at most the FreshCoveredDigest mass of the publicly
separated cells plus `referenceTerm q s`. -/
theorem sum_projectedEffectMass_le_of_domination (t : suffixes a → HashOutput) (seed : Digest)
    (pad : Padding) {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s)
    (dom : StockTerminalDomination a t seed pad) :
    ∑' ck, keyWeight seed pad ck * effectMass a t seed pad ck
        (projectedSteps (domain a) (address a) (setup seed pad ck.1) (memo a t)) ≤
      ∑' c, (if Separated seed pad c then cellWeight else 0) *
          freshCoveredMass a seed pad (memo a t) c +
        ENNReal.ofReal (referenceTerm q s) := by
  set m := memo a t
  let good := fun (c : Cells) (k : Digest) => (⟨k, seed, (c, pad)⟩ : Setup).Good
  let selected : (referenceSpec (QuantumGame.Address B)).Port → Bool :=
    Sum.elim (fun _ => false) (fun _ => true)
  have queryCap : ∀ pk, (program a pk).IsQueryBoundAt (.inl ()) q := fun pk =>
    wireProgram_queryBound _ _ (cap (Bridge.pkMap pk))
  have charge_eq : (fun i => (selected i).toNat) = signingCharge (B := B) := by
    funext i
    cases i <;> rfl
  have signCap : ∀ pk, (program a pk).IsQueryChargeBound (fun i => (selected i).toNat) s := by
    intro pk
    rw [charge_eq]
    exact wireProgram_signingBound _ _ (cap (Bridge.pkMap pk))
  let hit := hitCharge a dom.base dom.forge m seed pad
  let stopKey := stopKeyCharge a dom.locate m seed pad
  let fc := freshCoveredCharge a m seed pad
  -- the leaf charge: the three charges at a good key, the effect itself elsewhere
  let charge := fun (ck : Cells × Digest) (b : List HashOutput × (Σ U, StockLeaf B E U ⊕ Unit)) =>
    if good ck.1 ck.2 then hit ck b + stopKey ck b + fc ck b else
      ENNReal.ofReal (MatrixMap.conj
        (stockEffect (domain a) (tape a t) (setup seed pad ck.1) ck.2 b)
        (projectedLeafState a m seed pad ck b)).trace.re
  -- the reads at good keys and ordinary leaves
  let reads := fun (ck : Cells × Digest) (b : List HashOutput × (Σ U, StockLeaf B E U ⊕ Unit)) =>
    match b with
    | (h, ⟨U, .inl w⟩) => if good ck.1 ck.2 then dom.reads ck (h, ⟨U, w⟩) else fun _ _ => none
    | (_, ⟨_, .inr _⟩) => fun _ _ => none
  have off : ∀ ck b m f f' p, reads ck b m f = some p → (∀ j, j ≠ p → f j = f' j) →
      reads ck b m f' = some p := by
    rintro ck ⟨h, U, w | u⟩ n f f' p hp hoff
    · by_cases hg : good ck.1 ck.2
      · simp only [reads, hg, ite_true] at hp ⊢
        exact dom.reads_off ck hg _ n f f' p hp hoff
      · simp [reads, hg] at hp
    · simp [reads] at hp
  have dominate : ∀ ck b,
      ENNReal.ofReal (MatrixMap.conj
        (stockEffect (domain a) (tape a t) (setup seed pad ck.1) ck.2 b)
        (projectedLeafState a m seed pad ck b)).trace.re ≤
      charge ck b + ENNReal.ofReal (MatrixMap.conj ((1 : Matrix b.2.1 b.2.1 ℂ) ⊗ₖ
        readoutKraus (TargetRead (projectedTargets (domain a) (setup seed pad ck.1) b.1)
          (reads ck b))) (projectedLeafState a m seed pad ck b)).trace.re := by
    rintro ck ⟨h, U, w | u⟩
    · by_cases hg : good ck.1 ck.2
      · have hc : charge ck (h, ⟨U, .inl w⟩) =
            hit ck (h, ⟨U, .inl w⟩) + stopKey ck (h, ⟨U, .inl w⟩) + fc ck (h, ⟨U, .inl w⟩) :=
          ite_eq_left hg
        have hr : reads ck (h, ⟨U, .inl w⟩) = dom.reads ck (h, ⟨U, w⟩) := ite_eq_left hg
        rw [hc, hr]
        exact dom.dominate ck hg h U w
      · exact (le_self_add).trans_eq
          (by rw [show charge ck (h, ⟨U, .inl w⟩) = _ from ite_eq_right hg])
    · by_cases hg : good ck.1 ck.2
      · have hc : charge ck (h, ⟨U, .inr u⟩) =
            hit ck (h, ⟨U, .inr u⟩) + stopKey ck (h, ⟨U, .inr u⟩) + fc ck (h, ⟨U, .inr u⟩) :=
          ite_eq_left hg
        have hs : stopKey ck (h, ⟨U, .inr u⟩) =
            ENNReal.ofReal (projectedLeafState a m seed pad ck (h, ⟨U, .inr u⟩)).trace.re :=
          ite_eq_left (acceptStopped_inr _ h U u)
        rw [hc, hs, stockEffect_inr, MatrixMap.conj_apply, Matrix.one_mul, conjTranspose_one,
          Matrix.mul_one]
        exact le_self_add.trans' (le_self_add.trans' le_add_self)
      · exact (le_self_add).trans_eq
          (by rw [show charge ck (h, ⟨U, .inr u⟩) = _ from ite_eq_right hg])
  have main := sum_projectedEffectMass_le (domain a) (address a) m seed pad
    LocalSig.Interp.instruments (program a) (fun k i _ => signingAlias m k i) [] a.initial q
    queryCap good (fun _ _ h => h) (fun ck b => stockEffect (domain a) (tape a t)
      (setup seed pad ck.1) ck.2 b) charge reads off dominate
  have hitSum : ∑' ck, keyWeight seed pad ck * ∑' b, hit ck b ≤
      ENNReal.ofReal ((Bridge.verifierCap : ℝ) / 2 ^ 128) :=
    sum_projectedHitCharge_le (domain a) (address a) dom.base m seed pad
      LocalSig.Interp.instruments (program a) (fun k i _ => signingAlias m k i) [] a.initial
      good dom.forge
  rw [Bridge.verifierCap_eq, Nat.cast_ofNat] at hitSum
  have stopKeySum : ∑' ck, keyWeight seed pad ck * ∑' b, stopKey ck b ≤
      ENNReal.ofReal (((s : ℝ) + 1) / 2 ^ 128) :=
    sum_stopKeyCharge_le (domain a) (address a) m seed pad LocalSig.Interp.instruments
      (program a) selected (Sum.elim (fun _ _ => none) (fun r _ => r.frame.map m))
      (by rintro (_ | _) h k hk
          · simp at hk
          · rfl)
      (fun k i _ => signingAlias m k i)
      (by rintro k (_ | r) h <;> simp [signingAlias_inl, signingAlias_inr])
      dom.locate [] a.initial s signCap good
  have fcSum : ∑' ck, keyWeight seed pad ck * ∑' b, fc ck b ≤
      ∑' c, (if Separated seed pad c then cellWeight else 0) * freshCoveredMass a seed pad m c := by
    refine (sum_fcCharge_le (domain a) (address a) m seed pad LocalSig.Interp.instruments
      (program a) (fun k i _ => signingAlias m k i) [] a.initial good (fun _ _ h => h)).trans
      (le_of_eq (tsum_congr fun c => ?_))
    refine congrArg₂ (· * ·) ?_ (tsum_freshCoveredFinish_eq_freshCoveredMass a seed pad m c)
    unfold Separated cellWeight setup
    by_cases h : HashSeparation.Possible (seed, (⟨seed, seed, (c, pad)⟩ : Setup).pk.root) <;>
      simp only [h, not_true_eq_false, not_false_eq_true, ite_true, ite_false]
  have hcharge : ∑' ck, keyWeight seed pad ck * ∑' b, charge ck b =
      (∑' ck, keyWeight seed pad ck * ∑' b, hit ck b) +
        (∑' ck, keyWeight seed pad ck * ∑' b, stopKey ck b) +
        ∑' ck, keyWeight seed pad ck * ∑' b, fc ck b := by
    rw [← tsum_add, ← tsum_add]
    refine tsum_congr fun ck => ?_
    by_cases hg : good ck.1 ck.2
    · simp only [charge, hg, ite_true, tsum_add, mul_add]
    · simp only [keyWeight, good] at hg ⊢
      simp only [hg, ite_false, zero_mul, add_zero]
  calc
    _ ≤ (∑' ck, keyWeight seed pad ck * ∑' b, charge ck b) +
        (ENNReal.ofReal (Fintype.card (Fin Bridge.verifierCap) * 2⁻¹ ^ 128) ^ (2⁻¹ : ℝ) +
          (ENNReal.ofReal transitionConstant * q) ^ (2⁻¹ : ℝ)) ^ 2 := main
    _ ≤ (ENNReal.ofReal (3824 / 2 ^ 128) + ENNReal.ofReal (((s : ℝ) + 1) / 2 ^ 128) +
          ∑' c, (if Separated seed pad c then cellWeight else 0) *
            freshCoveredMass a seed pad m c) +
        ENNReal.ofReal (3824 / 2 ^ 128 + potentialTerm q +
          2 * (63 / 2 ^ 64) * √(potentialTerm q)) := by
      rw [hcharge]
      exact add_le_add (add_le_add (add_le_add hitSum stopKeySum) fcSum)
        (sq_rpow_add_le_verifier q)
    _ = ∑' c, (if Separated seed pad c then cellWeight else 0) * freshCoveredMass a seed pad m c +
        ENNReal.ofReal ((3824 : ℝ) / 2 ^ 128 + ((s : ℝ) + 1) / 2 ^ 128 +
          (3824 / 2 ^ 128 + potentialTerm q + 2 * (63 / 2 ^ 64) * √(potentialTerm q))) := by
      have := potentialTerm_nonneg q
      rw [ENNReal.ofReal_add (p := (3824 : ℝ) / 2 ^ 128 + ((s : ℝ) + 1) / 2 ^ 128)
        (q := 3824 / 2 ^ 128 + potentialTerm q + 2 * (63 / 2 ^ 64) * √(potentialTerm q))
          (by positivity)
        (by positivity), ENNReal.ofReal_add (p := (3824 : ℝ) / 2 ^ 128)
        (q := ((s : ℝ) + 1) / 2 ^ 128) (by positivity) (by positivity)]
      generalize ENNReal.ofReal ((3824 : ℝ) / 2 ^ 128) = u
      generalize ENNReal.ofReal (((s : ℝ) + 1) / 2 ^ 128) = v
      generalize ENNReal.ofReal (3824 / 2 ^ 128 + potentialTerm q +
        2 * (63 / 2 ^ 64) * √(potentialTerm q)) = w
      generalize ∑' c, (if Separated seed pad c then cellWeight else 0) *
        freshCoveredMass a seed pad m c = F
      ring
    _ = _ := by
      rw [referenceTerm, Bridge.verifierCap_eq, Nat.cast_ofNat]
      congr 2
      ring

end SLHDSA.SHAKE128s.CanonicalOverlay.Serial
