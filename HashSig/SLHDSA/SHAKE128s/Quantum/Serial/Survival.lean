/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Serial.Sides
public import VCVio.Quantum.Comp.HistoryMeasurement
import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.SetupCharge
import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.OpenExperiment

/-!
# Shared charge for projected survival and stock disagreement

For each tape, cell assignment and key, take the maximum of projection loss
and the total squared rank charges on the same stopped program. Average this
maximum with the good-key weights before integrating over the tape.
The survival inequality keeps the actual initial mass of eligible keys.
It includes stopped leaves and precedes terminal measurement.
-/

public section

open Quantum Matrix MeasureTheory OracleComp
open scoped ENNReal ComplexOrder

namespace SLHDSA.SHAKE128s.CanonicalOverlay.Serial

open QuantumGame QuantumComp QuantumRuntime ForsCoverage RandomizerGate
open SLHDSA.SHAKE128s.CanonicalGraph (Cells Padding)

variable {B : ℕ} {E : QReg} (a : Adversary B E (PublicKeyCore FIPS205.core))

/-- Total projection loss before the terminal measurement. -/
@[expose] noncomputable def discarded (t : suffixes a → HashOutput) (seed : Digest)
    (pad : Padding) (ck : Cells × Digest) : ℝ≥0∞ :=
  historyArrivalWeight (spec := referenceSpec (QuantumGame.Address B))
    (D := QReg.of (Database (domain a) DigestBits)) LocalSig.Interp.instruments
    (fun _ _ h => h) (referenceLedger _) (SubState.basis Database.empty)
    (projectedSteps (domain a) (address a) (setup seed pad ck.1) (memo a t))
    (projectedLoss (domain a) _ (setup seed pad ck.1))
    (cut a (memo a t) seed pad ck) [] (start a)

/-- Sum of the reference charges for the stock comparison, before Cauchy–Schwarz. -/
@[expose] noncomputable def stockRankCost (t : suffixes a → HashOutput) (seed : Digest)
    (pad : Padding) (ck : Cells × Digest) : ℝ≥0∞ :=
  ∑' n, rankKrausWeight (spec := referenceSpec (QuantumGame.Address B))
    (D := QReg.of (Database (domain a) DigestBits)) LocalSig.Interp.instruments
    (referenceDirect _) (fun _ _ h => h) (referenceLedger _) (SubState.basis Database.empty)
    (s₀ := projectedSteps (domain a) (address a) (setup seed pad ck.1) (memo a t))
    (fun h i r => projectedKraus (domain a) (address a) (setup seed pad ck.1) (memo a t) h i r -
      stockKraus (domain a) (address a) (setup seed pad ck.1) (memo a t)
        (framedStockOverlay (domain a) (address a) (tape a t) ck.2 (setup seed pad ck.1) h) i r)
    (cut a (memo a t) seed pad ck) [] (start a) n

/-- Both charges refer to the same key, cells, tape and stopped execution. -/
@[expose] noncomputable def jointBudget (t : suffixes a → HashOutput) (seed : Digest)
    (pad : Padding) : ℝ≥0∞ :=
  ∑' ck, keyWeight seed pad ck *
    max (stockRankCost a t seed pad ck) (discarded a t seed pad ck)

/-- The row bound covers the mean of the pointwise maximum. -/
theorem jointBudget_le (t : suffixes a → HashOutput) (seed : Digest) (pad : Padding)
    {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s) :
    jointBudget a t seed pad ≤ directChargeSum a seed pad (memo a t) :=
  average_max_rankCost_projectedLoss_le_messageCells (domain a) (address a)
    (memo a t) seed pad (framedStockOverlay (domain a) (address a) (tape a t))
    (framedStockOverlay_agree (domain a) (address a) (tape a t) seed pad)
    LocalSig.Interp.instruments (program a) (fun k i _ => signingAlias (memo a t) k i) [] a.initial
    q (fun _ => wireProgram_queryBound _ [] (cap _))
    (fun c k => (⟨k, seed, (c, pad)⟩ : Setup).Good) (fun _ _ h => h)

/-- The projection loss is charged before multiplying by the direct-query cap. -/
theorem lintegral_jointBudget_le (seed : Digest) (pad : Padding) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) :
    let : MeasurableSpace (suffixes a → HashOutput) := ⊤
    ∫⁻ t, jointBudget a t seed pad ∂𝒟[$ᵗ (suffixes a → HashOutput)] ≤
      ENNReal.ofReal (averagedChargeCoefficient / 2 ^ 128) * otherRowMass a seed pad +
        ENNReal.ofReal (4 / 2 ^ 128) * q * (2 ^ 8)⁻¹ := by
  intro _
  exact le_trans (lintegral_mono fun t => jointBudget_le a t seed pad cap)
    (lintegral_directChargeSum_unscaled_le a seed pad cap)

/-- Surviving trace includes the explicit outcome of a stop before an alias. -/
@[expose] noncomputable def surviving (t : suffixes a → HashOutput) (seed : Digest)
    (pad : Padding) (ck : Cells × Digest) : ℝ≥0∞ :=
  ∑' b, ENNReal.ofReal (projectedLeafState a (memo a t) seed pad ck b).trace.re

/-- Stopping before an alias causes no further trace loss for a lossless wire program. -/
theorem discarded_add_surviving (t : suffixes a → HashOutput) (seed : Digest)
    (pad : Padding) (ck : Cells × Digest)
    (hl : ∀ pk, (program a pk).Lossless LocalSig.Interp.instruments) :
    discarded a t seed pad ck + surviving a t seed pad ck =
      ENNReal.ofReal (start a).trace.re := by
  have hx : (cut a (memo a t) seed pad ck).Lossless LocalSig.Interp.instruments :=
    (hl _).stopBeforeQuery _ _ _ _
  exact projectedLoss_add_terminal_trace (domain a) (address a) (setup seed pad ck.1)
    (memo a t) LocalSig.Interp.instruments hx [] (start_posSemidef a)

/-- Average survival over eligible keys and tapes, with the row charge added
to the surviving mass. No conditioning on eligibility or division by q is needed. -/
theorem mean_start_le_survival_add_charge (seed : Digest) (pad : Padding) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s)
    (hl : ∀ pk, (program a pk).Lossless LocalSig.Interp.instruments) :
    let : MeasurableSpace (suffixes a → HashOutput) := ⊤
    (∑' ck, keyWeight seed pad ck * ENNReal.ofReal (start a).trace.re) ≤
      (∫⁻ t, ∑' ck, keyWeight seed pad ck * surviving a t seed pad ck
        ∂𝒟[$ᵗ (suffixes a → HashOutput)]) +
        (ENNReal.ofReal (averagedChargeCoefficient / 2 ^ 128) * otherRowMass a seed pad +
          ENNReal.ofReal (4 / 2 ^ 128) * q * (2 ^ 8)⁻¹) := by
  intro _
  refine le_trans ?_ (add_le_add le_rfl (lintegral_jointBudget_le a seed pad cap))
  rw [← lintegral_add_left .of_discrete]
  let μ := 𝒟[$ᵗ (suffixes a → HashOutput)]
  have const (r : ℝ≥0∞) : (∫⁻ _t, r ∂μ) = r := by simp [μ]
  refine (const _).symm.le.trans (lintegral_mono fun t => ?_)
  rw [jointBudget, ← tsum_add]
  refine tsum_le_tsum fun ck => ?_
  rw [← discarded_add_surviving a t seed pad ck hl, add_comm, mul_add]
  exact add_le_add le_rfl (mul_le_mul_right (le_max_right _ _) _)

/-- The total terminal mass of the stock run, including stopped outcomes. -/
@[expose] noncomputable def stockTotal (t : suffixes a → HashOutput) (seed : Digest) (pad : Padding)
    (ck : Cells × Digest) : ℝ≥0∞ :=
  ∑' b, ENNReal.ofReal ((runWithRuntimeHistory
    (spec := referenceSpec (QuantumGame.Address B))
    (D := QReg.of (Database (domain a) DigestBits)) LocalSig.Interp.instruments
    (fun _ _ h => h) (referenceLedger _) (SubState.basis Database.empty)
    (stockStepsAt a t seed pad ck) (cut a (memo a t) seed pad ck) []).branch b (start a)).trace.re

/-- The same terminal stock effect evaluated on the projected run. -/
@[expose]
noncomputable def projectedAccept (t : suffixes a → HashOutput) (seed : Digest) (pad : Padding)
    (ck : Cells × Digest) : ℝ≥0∞ :=
  effectMass a t seed pad ck
    (projectedSteps (domain a) (address a) (setup seed pad ck.1) (memo a t))

/-- Acceptance on the stopped stock experiment. -/
@[expose]
noncomputable def stockAcceptMass (t : suffixes a → HashOutput) (seed : Digest) (pad : Padding)
    (ck : Cells × Digest) : ℝ≥0∞ :=
  effectMass a t seed pad ck (stockStepsAt a t seed pad ck)

/-- Joint terminal comparison for one key and tape. A stop counts as acceptance
in the stock effect. No local losslessness assumption enters the comparison. -/
theorem stockEffectChord (t : suffixes a → HashOutput) (seed : Digest) (pad : Padding)
    {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s) (ck : Cells × Digest) :
    ∃ u v, u + projectedAccept a t seed pad ck = surviving a t seed pad ck ∧
      v + stockAcceptMass a t seed pad ck = stockTotal a t seed pad ck ∧
      rootGap u v ^ 2 +
        rootGap (projectedAccept a t seed pad ck) (stockAcceptMass a t seed pad ck) ^ 2 ≤
          (q : ℝ≥0∞) * stockRankCost a t seed pad ck := by
  exact historyEffectChord_le
    (spec := referenceSpec (QuantumGame.Address B)) (H := List HashOutput)
    (D := QReg.of (Database (domain a) DigestBits)) LocalSig.Interp.instruments
    (referenceDirect _) (fun _ _ h => h) (referenceLedger _) (SubState.basis Database.empty)
    (s₀ := projectedSteps (domain a) (address a) (setup seed pad ck.1) (memo a t))
    (s₁ := stockStepsAt a t seed pad ck)
    (U := projectedKraus (domain a) (address a) (setup seed pad ck.1) (memo a t))
    (W := fun h i r => stockKraus (domain a) (address a) (setup seed pad ck.1) (memo a t)
      (framedStockOverlay (domain a) (address a) (tape a t) ck.2 (setup seed pad ck.1) h) i r)
    (fun h i r => projectedSteps_kraus _ _ _ _ h i r)
    (fun h i r => stockSteps_branch _ _ _ _ _ i r)
    (fun h i r hi => by cases i with
      | inl u => simp at hi
      | inr request => rfl)
    (stockEffect (domain a) (tape a t) (setup seed pad ck.1) ck.2)
    (stockEffect_contract (domain a) (tape a t) (setup seed pad ck.1) ck.2)
    (cut a (memo a t) seed pad ck) [] (start_posSemidef a) (.inl ())
    (referenceDirect_eq_true_iff _) (q := q)
    ((wireProgram_queryBound _ [] (cap _)).stopBeforeQuery _ _ _ [])

/-- The stock and projected acceptances and their rejecting complements
satisfy a common chord bound under the same restricted key distribution. -/
theorem mean_stockEffectChord (t : suffixes a → HashOutput) (seed : Digest) (pad : Padding)
    {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s) :
    let mean := fun f : Cells × Digest → ℝ≥0∞ => ∑' ck, keyWeight seed pad ck * f ck
    ∃ u v, u + mean (projectedAccept a t seed pad) = mean (surviving a t seed pad) ∧
      v + mean (stockAcceptMass a t seed pad) = mean (stockTotal a t seed pad) ∧
      rootGap u v ^ 2 +
        rootGap (mean (projectedAccept a t seed pad)) (mean (stockAcceptMass a t seed pad)) ^ 2 ≤
          (q : ℝ≥0∞) * jointBudget a t seed pad := by
  intro mean
  choose u v hu hv hd using stockEffectChord a t seed pad cap
  refine ⟨mean u, mean v, ?_, ?_, ?_⟩
  · simp only [mean, ← tsum_add, ← mul_add, hu]
  · simp only [mean, ← tsum_add, ← mul_add, hv]
  · refine (add_le_add (rootGap_mean_sq_le (keyWeight seed pad) u v)
      (rootGap_mean_sq_le (keyWeight seed pad) (projectedAccept a t seed pad)
        (stockAcceptMass a t seed pad))).trans ?_
    rw [← tsum_add, jointBudget, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun ck => ?_
    rw [← mul_add, mul_left_comm (q : ℝ≥0∞)]
    exact mul_le_mul_right ((hd ck).trans (mul_le_mul_right (le_max_left _ _) _)) _

private theorem rootGap_integral {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Countable Ω] (μ : Measure Ω) (p r : Ω → ℝ≥0∞) :
    rootGap (∫⁻ t, p t ∂μ) (∫⁻ t, r t ∂μ) ^ 2 ≤ ∫⁻ t, rootGap (p t) (r t) ^ 2 ∂μ := by
  have eq (f : Ω → ℝ≥0∞) : (∫⁻ t, f t ∂μ) = ∑' t, μ {t} * f t := by
    rw [lintegral_countable']
    exact tsum_congr fun _ => mul_comm _ _
  rw [eq, eq, eq]
  exact rootGap_mean_sq_le _ _ _

/-- A common charge bounds the two terminal gaps after averaging both keys
and tapes. The surviving and stock masses are the actual premeasurement
traces. No normalization is assumed for the adversary or either run. -/
theorem tape_stockEffectChord (seed : Digest) (pad : Padding) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) :
    let : MeasurableSpace (suffixes a → HashOutput) := ⊤
    let avg := fun f : (suffixes a → HashOutput) → Cells × Digest → ℝ≥0∞ =>
      ∫⁻ t, ∑' ck, keyWeight seed pad ck * f t ck ∂𝒟[$ᵗ (suffixes a → HashOutput)]
    let p := avg (fun t => projectedAccept a t seed pad)
    let r := avg (fun t => stockAcceptMass a t seed pad)
    ∃ u v, u + p = avg (fun t => surviving a t seed pad) ∧
      v + r = avg (fun t => stockTotal a t seed pad) ∧
      rootGap u v ^ 2 + rootGap p r ^ 2 ≤
        (q : ℝ≥0∞) * (ENNReal.ofReal (averagedChargeCoefficient / 2 ^ 128) *
          otherRowMass a seed pad + ENNReal.ofReal (4 / 2 ^ 128) * q * (2 ^ 8)⁻¹) := by
  intro _ avg p r
  let μ := 𝒟[$ᵗ (suffixes a → HashOutput)]
  let mean := fun f : Cells × Digest → ℝ≥0∞ => ∑' ck, keyWeight seed pad ck * f ck
  choose u v hu hv hd using fun t => mean_stockEffectChord a t seed pad cap
  refine ⟨∫⁻ t, u t ∂μ, ∫⁻ t, v t ∂μ, ?_, ?_, ?_⟩
  · unfold p avg
    rw [← lintegral_add_left .of_discrete]
    exact lintegral_congr fun t => hu t
  · unfold r avg
    rw [← lintegral_add_left .of_discrete]
    exact lintegral_congr fun t => hv t
  · refine (add_le_add (rootGap_integral μ u v)
      (rootGap_integral μ (fun t => mean (projectedAccept a t seed pad))
        (fun t => mean (stockAcceptMass a t seed pad)))).trans ?_
    rw [← lintegral_add_left .of_discrete]
    refine (lintegral_mono hd).trans ?_
    rw [lintegral_const_mul _ .of_discrete]
    exact mul_le_mul_right (lintegral_jointBudget_le a seed pad cap) _

/-- Tape and eligible-key average for fixed public seed and padding. -/
@[expose] noncomputable def sampleMean (seed : Digest) (pad : Padding)
    (f : (suffixes a → HashOutput) → Cells × Digest → ℝ≥0∞) : ℝ≥0∞ :=
  let : MeasurableSpace (suffixes a → HashOutput) := ⊤
  ∫⁻ t, ∑' ck, keyWeight seed pad ck * f t ck ∂𝒟[$ᵗ (suffixes a → HashOutput)]

/-- Initial mass retained by the good-key restriction. -/
@[expose] noncomputable def eligibleMass (seed : Digest) (pad : Padding) : ℝ≥0∞ :=
  ∑' ck, keyWeight seed pad ck * ENNReal.ofReal (start a).trace.re

/-- Unscaled charge after averaging over the random tape. -/
@[expose] noncomputable def rowBudget (seed : Digest) (pad : Padding) (q : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (averagedChargeCoefficient / 2 ^ 128) * otherRowMass a seed pad +
    ENNReal.ofReal (4 / 2 ^ 128) * q * (2 ^ 8)⁻¹

private theorem sampleMean_le_one (seed : Digest) (pad : Padding)
    (f : (suffixes a → HashOutput) → Cells × Digest → ℝ≥0∞)
    (hf : ∀ t ck, f t ck ≤ 1) : sampleMean a seed pad f ≤ 1 := by
  classical
  let : MeasurableSpace (suffixes a → HashOutput) := ⊤
  let μ := 𝒟[$ᵗ (suffixes a → HashOutput)]
  have hc : (∫⁻ _t, (1 : ℝ≥0∞) ∂μ) = 1 := by simp [μ]
  refine le_trans (lintegral_mono ?_) hc.le
  intro t
  calc
    _ ≤ ∑' _ck : Cells × Digest, cellWeight * (Fintype.card Digest : ℝ≥0∞)⁻¹ := by
      refine tsum_le_tsum fun ck => (mul_le_of_le_one_right zero_le (hf t ck)).trans ?_
      unfold keyWeight
      split <;> simp
    _ = 1 := by
      rw [tsum_prod']
      have he : (∑' _k : Digest, cellWeight * (Fintype.card Digest : ℝ≥0∞)⁻¹) = cellWeight := by
        rw [ENNReal.tsum_mul_left, tsum_fintype, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
      simp only [he, tsum_cellWeight]

private theorem runMean_le_one (seed : Digest) (pad : Padding)
    (steps : (suffixes a → HashOutput) → Cells × Digest → Steps a) :
    sampleMean a seed pad (fun t ck => ∑' b, ENNReal.ofReal
      ((runWithRuntimeHistory (spec := referenceSpec (QuantumGame.Address B))
        (D := QReg.of (Database (domain a) DigestBits)) LocalSig.Interp.instruments
        (fun _ _ h => h) (referenceLedger _) (SubState.basis Database.empty)
        (steps t ck) (cut a (memo a t) seed pad ck) []).branch b (start a)).trace.re) ≤ 1 := by
  apply sampleMean_le_one
  intro t ck
  let run := runWithRuntimeHistory (spec := referenceSpec (QuantumGame.Address B))
    (D := QReg.of (Database (domain a) DigestBits)) LocalSig.Interp.instruments
    (fun _ _ h => h) (referenceLedger _) (SubState.basis Database.empty)
    (steps t ck) (cut a (memo a t) seed pad ck) []
  exact (run.isCPTNIFamily.tsum_ofReal_trace_re_le (start_posSemidef a)).trans
    (ENNReal.ofReal_le_one.2
      (SubState.trace_re_le_one (a.initial.prod
        (SubState.basis (Database.empty : Database (domain a) DigestBits)))))

/-- Both root differences and the one-sided mass deficit on the same tape average. -/
theorem stock_chord_data (seed : Digest) (pad : Padding) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s)
    (hl : ∀ pk, (program a pk).Lossless LocalSig.Interp.instruments) :
    let P := sampleMean a seed pad (fun t => projectedAccept a t seed pad)
    let R := sampleMean a seed pad (fun t => stockAcceptMass a t seed pad)
    let b := (rowBudget a seed pad q).toReal
    R ≠ ⊤ ∧ eligibleMass a seed pad ≠ ⊤ ∧ ∃ u v : ℝ,
      0 ≤ u ∧ 0 ≤ v ∧ u + P.toReal ≤ 1 ∧ v + R.toReal ≤ 1 ∧
      v + R.toReal = (sampleMean a seed pad (fun t => stockTotal a t seed pad)).toReal ∧
      (eligibleMass a seed pad).toReal ≤ u + P.toReal + b ∧
      (√u - √v) ^ 2 + (√P.toReal - √R.toReal) ^ 2 ≤ (q : ℝ) * b := by
  let P := sampleMean a seed pad (fun t => projectedAccept a t seed pad)
  let R := sampleMean a seed pad (fun t => stockAcceptMass a t seed pad)
  let S := sampleMean a seed pad (fun t => surviving a t seed pad)
  let T := sampleMean a seed pad (fun t => stockTotal a t seed pad)
  let b := rowBudget a seed pad q
  have hb : b ≠ ⊤ := by
    have hrow : otherRowMass a seed pad ≤ q :=
      le_add_self.trans (messageRowMass_add_otherRowMass_le a seed pad cap)
    have ho := ne_top_of_le_ne_top (ENNReal.natCast_ne_top q) hrow
    unfold b rowBudget
    finiteness
  have hs : S ≤ 1 := runMean_le_one a seed pad fun t ck =>
    projectedSteps (domain a) (address a) (setup seed pad ck.1) (memo a t)
  have ht : T ≤ 1 := runMean_le_one a seed pad fun t => stockStepsAt a t seed pad
  obtain ⟨u, v, hu, hv, hd⟩ := tape_stockEffectChord a seed pad cap
  change u + P = S at hu
  change v + R = T at hv
  change rootGap u v ^ 2 + rootGap P R ^ 2 ≤ (q : ℝ≥0∞) * b at hd
  have fs := ne_top_of_le_ne_top ENNReal.one_ne_top hs
  have ft := ne_top_of_le_ne_top ENNReal.one_ne_top ht
  have fu := ENNReal.add_ne_top.mp (show u + P ≠ ⊤ by rw [hu]; exact fs)
  have fv := ENNReal.add_ne_top.mp (show v + R ≠ ⊤ by rw [hv]; exact ft)
  have us := congrArg ENNReal.toReal hu
  have vt := congrArg ENNReal.toReal hv
  rw [ENNReal.toReal_add fu.1 fu.2] at us
  rw [ENNReal.toReal_add fv.1 fv.2] at vt
  refine ⟨fv.2, ?_, u.toReal, v.toReal, ENNReal.toReal_nonneg, ENNReal.toReal_nonneg,
    ?_, ?_, vt, ?_, ?_⟩
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨fs, hb⟩)
      (mean_start_le_survival_add_charge a seed pad cap hl)
  · exact us.le.trans (ENNReal.toReal_mono ENNReal.one_ne_top hs |>.trans_eq ENNReal.toReal_one)
  · exact vt.le.trans (ENNReal.toReal_mono ENNReal.one_ne_top ht |>.trans_eq ENNReal.toReal_one)
  · have surv : eligibleMass a seed pad ≤ S + b :=
      mean_start_le_survival_add_charge a seed pad cap hl
    have he := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fs, hb⟩) surv
    rw [ENNReal.toReal_add fs hb] at he
    exact he.trans_eq (congrArg (· + b.toReal) us.symm)
  · rw [← ofReal_rootGap_sq fu.1 fv.1, ← ofReal_rootGap_sq fu.2 fv.2,
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at hd
    have he := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) hb) hd
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_natCast] at he
    exact he

/-- Curved comparison at the actual averaged stock effect, for a lossless
wire program. The loss allowance includes the missing initial mass and the
unscaled projection charge. The reference acceptance is retained explicitly. -/
theorem curved_stockEffect_le (seed : Digest) (pad : Padding) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s)
    (hl : ∀ pk, (program a pk).Lossless LocalSig.Interp.instruments) :
    let p := (sampleMean a seed pad (fun t => projectedAccept a t seed pad)).toReal
    let r := (sampleMean a seed pad (fun t => stockAcceptMass a t seed pad)).toReal
    let loss := 1 - (eligibleMass a seed pad).toReal + (rowBudget a seed pad q).toReal
    let c := (q : ℝ) * (rowBudget a seed pad q).toReal
    √r ≤ √p + √(min c (loss + p +
      (1 - (1 - min 1 (max 0 (c - (loss + p)) / 2)) ^ 2))) := by
  obtain ⟨_, _, u, v, hu, hv, hs, ht, _, he, hd⟩ := stock_chord_data a seed pad cap hl
  apply le_of_chord_with_reference hu hv ENNReal.toReal_nonneg ENNReal.toReal_nonneg hs ht _ hd
  linarith only [he]

/-- Squared upper bound on the stock root probability at fixed seed and padding. -/
@[expose] noncomputable def curvedCost (seed : Digest) (pad : Padding) (q : ℕ) : ℝ :=
  let p := (sampleMean a seed pad (fun t => projectedAccept a t seed pad)).toReal
  let b := (rowBudget a seed pad q).toReal
  let l := 1 - (eligibleMass a seed pad).toReal + b + p
  let c := (q : ℝ) * b
  (√p + √(min c (l + (1 - (1 - min 1 (max 0 (c - l) / 2)) ^ 2)))) ^ 2

local notation "extendHashTable" => OracleComp.extendTable (R := fun _ : Bytes => HashOutput)

/-- Transfer the serial game to the stock average with the bad setup allowance. -/
theorem advantage_le_stock_average :
    let : MeasurableSpace Digest := ⊤
    let : MeasurableSpace Padding := ⊤
    advantage a ≤ (∫⁻ seed, ∫⁻ pad,
      sampleMean a seed pad (fun t => stockAcceptMass a t seed pad)
      ∂𝒟[$ᵗ Padding] ∂𝒟[$ᵗ Digest]) +
      (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞)) := by
  classical
  let good := meanCanonicalMass (domain a)
    (fun setup base => if setup.Good then fullWireWinMass a setup base else 0)
  have split : advantage a ≤ good +
      (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞)) := by
    rw [advantage_eq_mean_fullWireWinMass_of_subset a (domain a)
      ((canonicalDomain_subset_forgeryFrameDomain a).trans (subset_closeRandomizerDomain _))
      ((analysisDomain_subset_forgeryFrameDomain a).trans (subset_closeRandomizerDomain _))]
    rw [show good = _ from meanCanonicalMass_eq _ _]
    exact lintegral_le_good_add_charge (domain a)
      (fun setup t => fullWireWinMass a setup (extendHashTable (domain a) t))
      (fun setup t => fullWireWinMass_le_one a setup (extendHashTable (domain a) t))
  refine split.trans (add_le_add ?_ le_rfl)
  let : MeasurableSpace Digest := ⊤
  let : MeasurableSpace Padding := ⊤
  let : MeasurableSpace (suffixes a → HashOutput) := ⊤
  exact (meanCanonical_le_stockEffectMass a (forgeryFrameDomain a) (mem_domain a)).trans_eq rfl

/-- Serial forgery advantage with the actual projected acceptance and eligible mass
inside the seed and padding averages. The two outside terms cover bad setups. -/
theorem advantage_le_mean_curve {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s)
    (hl : ∀ pk, (program a pk).Lossless LocalSig.Interp.instruments) :
    let : MeasurableSpace Digest := ⊤
    let : MeasurableSpace Padding := ⊤
    advantage a ≤ (∫⁻ seed, ∫⁻ pad, ENNReal.ofReal (curvedCost a seed pad q)
      ∂𝒟[$ᵗ Padding] ∂𝒟[$ᵗ Digest]) +
      (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞)) := by
  let : MeasurableSpace Digest := ⊤
  let : MeasurableSpace Padding := ⊤
  refine (advantage_le_stock_average a).trans (add_le_add ?_ le_rfl)
  refine lintegral_mono fun seed => lintegral_mono fun pad => ?_
  let R := sampleMean a seed pad (fun t => stockAcceptMass a t seed pad)
  have hr : R ≤ 1 := by
    obtain ⟨_, v, _, hv, _⟩ := tape_stockEffectChord a seed pad cap
    change v + R = sampleMean a seed pad (fun t => stockTotal a t seed pad) at hv
    exact (le_add_self.trans hv.le).trans
      (runMean_le_one a seed pad fun t => stockStepsAt a t seed pad)
  have h : R.toReal ≤ curvedCost a seed pad q := by
    have he := pow_le_pow_left₀ (Real.sqrt_nonneg R.toReal)
      (curved_stockEffect_le a seed pad cap hl) 2
    rw [Real.sq_sqrt ENNReal.toReal_nonneg] at he
    exact he
  exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hr)).symm.le.trans
    (ENNReal.ofReal_le_ofReal h)

end SLHDSA.SHAKE128s.CanonicalOverlay.Serial
