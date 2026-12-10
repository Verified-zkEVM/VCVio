/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Serial.Reference
public import HashSig.SLHDSA.SHAKE128s.Quantum.Serial.Rows
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.ProjectedDeviation
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.ProjectedSecurity
public import VCVio.Quantum.Comp.HistoryEffectHybrid
import ToMathlib.NumberTheory.Harmonic.Defs

/-!
# The serial bound: the FORS side and the effect hybrid

* **The FORS side.** At a publicly separated cell assignment, the FreshCoveredDigest mass of the
  deferred projected run is at most `(q + 1) · 6 (1 + κ) γ` times the deferred mass of the message
  rows plus `forsTerm κ q s` (`freshCoveredDeferred_le`): the harmonic FORS bound
  `wireFreshCoveredFinish_le`, the ledger deviation `deferredProjectedRun_projectedLiveCharge_le`
  and the moment bound `liveMean_empty_le`. With lazy sampling, the tape average of the reference
  side is at most `(q + 1) · 6 (1 + κ) γ · messageRowMass + additiveTerm κ q s`
  (`lintegral_referenceSide_le`).
* **The effect hybrid.** At a fixed seed, padding and tape, the root of the averaged stock effect
  mass is at most the root of the averaged projected effect mass plus the root of `q` times the
  direct-call charge sum (`rpow_inv_two_meanHistoryEffectMass_le_of_sum_le` with
  `sum_projected_rankKrausWeight_average_le_messageCells`). Under `StockTerminalDomination` the
  projected side is the reference side (`rpow_stockEffectMass_le_of_domination`).
-/

public section

open Quantum Matrix MeasureTheory OracleComp
open scoped ENNReal ComplexOrder

namespace SLHDSA.SHAKE128s.CanonicalOverlay.Serial

open QuantumGame QuantumComp QuantumRuntime ForsCoverage RandomizerGate AdaptiveFors
open SLHDSA.SHAKE128s.CanonicalGraph (Cells Padding)

variable {B : ℕ} {E : QReg} (a : Adversary B E (PublicKeyCore FIPS205.core))

/-! ## The FORS side -/

/-- The initial live ledger mean is at most the FORS moment. -/
theorem liveMean_empty_le {s : ℕ} (hs : s ≤ 2 ^ 64) : liveMean s [] ≤ forsMoment := by
  rw [liveMean_eq, servedDisclosures_empty, liveParse_eq]
  exact meanCandidatePotential_empty_le_moment bitsEquiv.symm s hs

/-- Deferred row masses of pointwise equivalent rows agree. -/
theorem deferredRows_congr (seed : Digest) (pad : Padding) (c : Cells)
    {row row' : QuantumGame.Address B → Prop} [DecidablePred row] [DecidablePred row']
    (h : ∀ p, row p ↔ row' p) :
    deferredRows a seed pad c row = deferredRows a seed pad c row' := by
  obtain rfl : row = row' := funext fun p => propext (h p)
  congr

open Classical in
/-- **The FORS side at a separated cell assignment.** -/
theorem freshCoveredDeferred_le {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1) (seed : Digest) (pad : Padding)
    (c : Cells) (sep : Separated seed pad c) {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s)
    (hs : s ≤ 2 ^ 64) :
    deferred a seed pad c (fun _ => false) (fun _ _ _ _ => 0)
        (fun U y _ h ρ => freshCoveredFinish (domain a) (setup seed pad c) U y h ρ) ≤
      ENNReal.ofReal (((q : ℝ) + 1) * (6 * (1 + κ)) * forsMoment) *
          deferredRows a seed pad c (messageRow a seed pad c) +
        ENNReal.ofReal (forsTerm κ q s) := by
  have h₁ := wireFreshCoveredFinish_le a (address a) (setup seed pad c) sep hκ cap hs
  have h₂ := deferredProjectedRun_projectedLiveCharge_le (domain a) (address a) (mem_domain a)
    (setup seed pad c) sep (wireSigningScope a _) hs (wireSigningScope_cover a _)
    (wireProgram_queryBound _ [] (cap _)) (wireProgram_signingBound _ [] (cap _)) a.initial
  have rows : deferredRows a seed pad c (messageRow a seed pad c) =
      deferredRows a seed pad c
        (fun p => address a p ∈ messageCells (domain a) (setup seed pad c).pk) :=
    deferredRows_congr a seed pad c fun p => ⟨And.right, fun hp => ⟨sep, hp⟩⟩
  have hμ := liveMean_empty_le hs
  have hκ₀ : 0 ≤ 1 + κ := by linarith [hκ.1]
  have hdev := deviationRate_nonneg s q
  have hK : 0 ≤ kappaGuardRate κ * harmonic q + liveScale := by
    have := kappaGuardRate_nonneg hκ.1
    have : (0 : ℝ) ≤ harmonic q := Rat.cast_nonneg.mpr (harmonic_nonneg _)
    have : (0 : ℝ) ≤ liveScale := by rw [liveScale_eq]; positivity
    positivity
  have hguard : (2 : ℝ≥0∞) / 2 ^ 60 + 5 * q / 2 ^ 128 =
      ENNReal.ofReal (2 / 2 ^ 60 + 5 * (q : ℝ) / 2 ^ 128) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_pow (by norm_num)]
    norm_num
  have hfors : forsTerm κ q s = ((q : ℝ) + 1) * (6 * (1 + κ) * (q * deviationRate s q) +
      (kappaGuardRate κ * harmonic q + liveScale)) + (2 / 2 ^ 60 + 5 * q / 2 ^ 128) := by
    unfold forsTerm
    ring
  rw [hfors, ← affine_ofReal q (by positivity) (mul_nonneg (Nat.cast_nonneg _) hdev) hK
    (by positivity), ← hguard, rows]
  refine h₁.trans ?_
  gcongr
  refine h₂.trans ?_
  unfold deviationRate
  gcongr
  exact le_rfl

open Classical in
/-- **The tape average of the reference side.** -/
theorem lintegral_referenceSide_le {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1) (seed : Digest)
    (pad : Padding) {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s) (hs : s ≤ 2 ^ 64) :
    let : MeasurableSpace (suffixes a → HashOutput) := ⊤
    ∫⁻ t, (∑' c, (if Separated seed pad c then cellWeight else 0) *
        freshCoveredMass a seed pad (memo a t) c + ENNReal.ofReal (referenceTerm q s))
        ∂𝒟[$ᵗ (suffixes a → HashOutput)] ≤
      ENNReal.ofReal (((q : ℝ) + 1) * (6 * (1 + κ)) * forsMoment) * messageRowMass a seed pad +
        ENNReal.ofReal (additiveTerm κ q s) := by
  intro _
  rw [lintegral_add_right _ measurable_const, lintegral_const, evalDist_apply_univ_eq_one, mul_one,
    lintegral_tsum fun _ => Measurable.aemeasurable .of_discrete]
  have hlazy (c : Cells) : ∫⁻ t, (if Separated seed pad c then cellWeight else 0) *
      freshCoveredMass a seed pad (memo a t) c ∂𝒟[$ᵗ (suffixes a → HashOutput)] =
      (if Separated seed pad c then cellWeight else 0) *
        deferred a seed pad c (fun _ => false) (fun _ _ _ _ => 0)
          (fun U y _ h ρ => freshCoveredFinish (domain a) (setup seed pad c) U y h ρ) := by
    rw [lintegral_const_mul _ .of_discrete]
    exact congrArg _ (lintegral_fixedRun_eq a seed pad c _ _ _)
  simp only [hlazy]
  have key (c : Cells) : (if Separated seed pad c then cellWeight else 0) *
      deferred a seed pad c (fun _ => false) (fun _ _ _ _ => 0)
        (fun U y _ h ρ => freshCoveredFinish (domain a) (setup seed pad c) U y h ρ) ≤
      cellWeight * (ENNReal.ofReal (((q : ℝ) + 1) * (6 * (1 + κ)) * forsMoment) *
        deferredRows a seed pad c (messageRow a seed pad c) + ENNReal.ofReal (forsTerm κ q s)) := by
    split_ifs with hsep
    · exact mul_le_mul_right (freshCoveredDeferred_le a hκ seed pad c hsep cap hs) _
    · simp
  have hadd : ENNReal.ofReal (additiveTerm κ q s) =
      ENNReal.ofReal (forsTerm κ q s) + ENNReal.ofReal (referenceTerm q s) := by
    rw [additiveTerm, add_comm, ENNReal.ofReal_add (forsTerm_nonneg hκ q s)
      (referenceTerm_nonneg q s)]
  rw [hadd, ← add_assoc]
  refine add_le_add ((tsum_le_tsum key).trans (le_of_eq ?_)) le_rfl
  simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, tsum_cellWeight, one_mul]
  rw [messageRowMass, ← ENNReal.tsum_mul_left]
  exact congrArg (· + _) (tsum_congr fun c => by ring)

/-! ## The effect hybrid -/

/-- The stock runtime steps of the framed stock overlay of the tape at a key. -/
@[expose] noncomputable def stockStepsAt (t : suffixes a → HashOutput) (seed : Digest)
    (pad : Padding) (ck : Cells × Digest) : Steps a := fun h =>
  stockSteps (domain a) (address a) (setup seed pad ck.1) (memo a t)
    (framedStockOverlay (domain a) (address a) (tape a t) ck.2 (setup seed pad ck.1) h)

/-- The stock effect mass of the stock bridge is the effect mass at the stock steps. -/
theorem stockEffectMass_eq_effectMass (t : suffixes a → HashOutput) (seed : Digest)
    (pad : Padding) (ck : Cells × Digest) :
    stockEffectMass a (forgeryFrameDomain a) (mem_domain a) t seed pad ck =
      effectMass a t seed pad ck (stockStepsAt a t seed pad ck) := rfl

open Classical in
/-- **The effect hybrid at one sample.** The root of the stock effect mass averaged over the cells
and the good keys is at most the root of the projected effect mass plus the root of `q` times the
direct-call charge sum. -/
theorem rpow_stockEffectMass_le (t : suffixes a → HashOutput) (seed : Digest) (pad : Padding)
    {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s) :
    (∑' ck, keyWeight seed pad ck * effectMass a t seed pad ck (stockStepsAt a t seed pad ck)) ^
        (2⁻¹ : ℝ) ≤
      (∑' ck, keyWeight seed pad ck * effectMass a t seed pad ck
          (projectedSteps (domain a) (address a) (setup seed pad ck.1) (memo a t))) ^ (2⁻¹ : ℝ) +
        ((q : ℝ≥0∞) * directChargeSum a seed pad (memo a t)) ^ (2⁻¹ : ℝ) := by
  have charge := sum_projected_rankKrausWeight_average_le_messageCells (domain a) (address a)
    (memo a t) seed pad (framedStockOverlay (domain a) (address a) (tape a t))
    (framedStockOverlay_agree (domain a) (address a) (tape a t) seed pad)
    LocalSig.Interp.instruments (program a) (fun k i _ => signingAlias (memo a t) k i) [] a.initial
    q (fun pk => wireProgram_queryBound _ [] (cap _))
    (fun c k => (⟨k, seed, (c, pad)⟩ : Setup).Good) (fun _ _ h => h)
  exact rpow_inv_two_meanHistoryEffectMass_le_of_sum_le
    (spec := referenceSpec (QuantumGame.Address B)) (H := List HashOutput)
    (D := QReg.of (Database (domain a) DigestBits)) LocalSig.Interp.instruments
    (referenceDirect _) (fun _ _ h => h) (referenceLedger _) (SubState.basis Database.empty)
    (keyWeight seed pad)
    (s₀ := fun ck => projectedSteps (domain a) (address a) (setup seed pad ck.1) (memo a t))
    (s₁ := stockStepsAt a t seed pad)
    (U := fun ck h i r => projectedKraus (domain a) (address a) (setup seed pad ck.1) (memo a t)
      h i r)
    (W := fun ck h i r => stockKraus (domain a) (address a) (setup seed pad ck.1) (memo a t)
      (framedStockOverlay (domain a) (address a) (tape a t) ck.2 (setup seed pad ck.1) h) i r)
    (fun ck h i r => projectedSteps_kraus _ _ _ _ h i r)
    (fun ck h i r => stockSteps_branch _ _ _ _ _ i r)
    (fun ck h i r hi => by
      cases i with
      | inl u => simp at hi
      | inr request => rfl)
    (fun ck => stockEffect (domain a) (tape a t) (setup seed pad ck.1) ck.2)
    (fun ck => stockEffect_contract (domain a) (tape a t) (setup seed pad ck.1) ck.2)
    (cut a (memo a t) seed pad) [] (start_posSemidef a) (.inl ()) (referenceDirect_eq_true_iff _) q
    (fun ck => (wireProgram_queryBound _ [] (cap _)).stopBeforeQuery _ _ _ [])
    (directChargeSum a seed pad (memo a t)) charge

open Classical in
/-- **The per-sample root bound.** Under `StockTerminalDomination` at the seed, the padding and the
tape, the root of the averaged stock effect mass is at most the root of the reference side plus the
root of `q` times the direct-call charge sum. -/
theorem rpow_stockEffectMass_le_of_domination (t : suffixes a → HashOutput) (seed : Digest)
    (pad : Padding) {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s)
    (dom : StockTerminalDomination a t seed pad) :
    (∑' ck, keyWeight seed pad ck * stockEffectMass a (forgeryFrameDomain a) (mem_domain a) t
        seed pad ck) ^ (2⁻¹ : ℝ) ≤
      (∑' c, (if Separated seed pad c then cellWeight else 0) *
          freshCoveredMass a seed pad (memo a t) c + ENNReal.ofReal (referenceTerm q s)) ^
          (2⁻¹ : ℝ) +
        ((q : ℝ≥0∞) * directChargeSum a seed pad (memo a t)) ^ (2⁻¹ : ℝ) := by
  simp only [stockEffectMass_eq_effectMass]
  exact (rpow_stockEffectMass_le a t seed pad cap).trans (add_le_add (ENNReal.rpow_le_rpow
    (sum_projectedEffectMass_le_of_domination a t seed pad cap dom) (by norm_num)) le_rfl)

end SLHDSA.SHAKE128s.CanonicalOverlay.Serial
