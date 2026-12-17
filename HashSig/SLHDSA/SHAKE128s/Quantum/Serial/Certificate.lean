/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Serial.Completion
public import HashSig.SLHDSA.SHAKE128s.Quantum.Serial.Domination
public import HashSig.SLHDSA.SHAKE128s.Quantum.Serial.FiniteBudget
import VCVio.Quantum.Foundations.AffineChord

/-!
# A serial query certificate from both terminal outcomes

Supporting lines for the two squared root differences give an affine charge.
The stock and projected executions start with identical eligible mass, so only
projection losses enter the difference of their terminal totals.
-/

public section

open Quantum Matrix MeasureTheory OracleComp
open scoped ENNReal ComplexOrder

namespace SLHDSA.SHAKE128s.CanonicalOverlay.Serial

open QuantumGame QuantumComp QuantumRuntime ForsCoverage RandomizerGate
open SLHDSA.SHAKE128s.CanonicalGraph (Cells Padding)

variable {B : ℕ} {E : QReg} (a : Adversary B E (PublicKeyCore FIPS205.core))

open AdaptiveFors

private theorem stock_le_eligible (seed : Digest) (pad : Padding) :
    sampleMean a seed pad (fun t => stockTotal a t seed pad) ≤ eligibleMass a seed pad := by
  let : MeasurableSpace (suffixes a → HashOutput) := ⊤
  have he : (∫⁻ _t, eligibleMass a seed pad ∂𝒟[$ᵗ (suffixes a → HashOutput)]) =
      eligibleMass a seed pad := by simp
  refine le_trans (lintegral_mono ?_) he.le
  intro t
  refine tsum_le_tsum fun ck => mul_le_mul_right ?_ _
  let run := runWithRuntimeHistory (spec := referenceSpec (QuantumGame.Address B))
    (D := QReg.of (Database (domain a) DigestBits)) LocalSig.Interp.instruments
    (fun _ _ h => h) (referenceLedger _) (SubState.basis Database.empty)
    (stockStepsAt a t seed pad ck) (cut a (memo a t) seed pad ck) []
  exact run.isCPTNIFamily.tsum_ofReal_trace_re_le (start_posSemidef a)

private theorem projected_le (seed : Digest) (pad : Padding) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hs : s ≤ 2 ^ 64) :
    sampleMean a seed pad (fun t => projectedAccept a t seed pad) ≤
      ENNReal.ofReal (((q : ℝ) + 1) * (6 * (1 + (2 : ℝ)⁻¹ ^ 10)) * forsMoment) *
        messageRowMass a seed pad + ENNReal.ofReal (additiveTerm ((2 : ℝ)⁻¹ ^ 10) q s) := by
  refine le_trans (lintegral_mono ?_) (lintegral_referenceSide_le a
    (κ := (2 : ℝ)⁻¹ ^ 10) ⟨by norm_num, by norm_num⟩ seed pad cap hs)
  intro t
  exact sum_projectedEffectMass_le_of_domination a t seed pad cap
    (stockTerminalDomination a t seed pad)

/-- Direct classical or coherent calls covered by the two-outcome certificate. -/
@[expose] def affineQueryCap : ℕ := 5708000000000000000

/-- A two-outcome bound before adding the setup probabilities. The weights
are chosen so that the message row price fits under the other row price. -/
@[expose] noncomputable def affineRate (q s : ℕ) : ℝ :=
  (((q : ℝ) + 1) * (6 + 1 / 2 ^ 60 + 1 / 64) * q / 2 ^ 128 +
    (1342 / 25 - 70 / 99) * additiveTerm ((2 : ℝ)⁻¹ ^ 10) q s +
    (99 / 70 + 70 / 99 - 2)) / (99 / 70 - 25 / 1342)

private theorem numeric {q s : ℕ} {m o p b r : ℝ} (hm : 0 ≤ m) (ho : 0 ≤ o)
    (hmo : m + o ≤ q)
    (hp : p ≤ ((q : ℝ) + 1) * (6 * (1 + (2 : ℝ)⁻¹ ^ 10)) * forsMoment * m +
      additiveTerm ((2 : ℝ)⁻¹ ^ 10) q s)
    (hb : b = averagedChargeCoefficient / 2 ^ 128 * o + 4 / 2 ^ 128 * q * (2 ^ 8)⁻¹)
    (hr : (99 / 70 - (1342 / 25)⁻¹) * r ≤ (q : ℝ) * b +
      (1342 / 25 - (99 / 70)⁻¹) * p + (1 - (99 / 70)⁻¹) * b +
      (99 / 70 + (99 / 70)⁻¹ - 2)) :
    r ≤ affineRate q s := by
  have hc := mul_le_mul_of_nonneg_right averagedChargeCoefficient_le ho
  have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  have hb₀ : 0 ≤ b := by
    have : 0 ≤ averagedChargeCoefficient := le_trans (by norm_num) six_le_averagedChargeCoefficient
    rw [hb]
    positivity
  unfold affineRate
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 99 / 70 - 25 / 1342)).mpr
  unfold forsMoment at hp
  linarith only [hr, hp, hb₀, mul_le_mul_of_nonneg_left hmo (add_nonneg hq zero_le_one),
    mul_le_mul_of_nonneg_left hm (add_nonneg hq zero_le_one),
    mul_le_mul_of_nonneg_left hc (add_nonneg hq zero_le_one),
    congrArg (fun z => ((q : ℝ) + 1) * z) hb]

private theorem stock_le {q s : ℕ} (seed : Digest) (pad : Padding)
    (cap : ∀ pk, (a.main pk).Within q s) (hsig : s ≤ 2 ^ 64)
    (hl : ∀ pk, (program a pk).Lossless LocalSig.Interp.instruments) :
    sampleMean a seed pad (fun t => stockAcceptMass a t seed pad) ≤
      ENNReal.ofReal (affineRate q s) := by
  obtain ⟨fr, fe, u, v, hu, hv, _, ht, vt, he, hd⟩ := stock_chord_data a seed pad cap hl
  have hm := messageRowMass_add_otherRowMass_le a seed pad cap
  have fm := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) hm)
  have hm' := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hm
  rw [ENNReal.toReal_add fm.1 fm.2, ENNReal.toReal_natCast] at hm'
  have hs := vt.le.trans ((ENNReal.toReal_mono fe (stock_le_eligible a seed pad)).trans he)
  have hr := affine_chord_le (t := 99 / 70) (w := 1342 / 25) hu hv
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg ht hs hd (by norm_num) (by norm_num)
  have hp := projected_le a seed pad cap hsig
  have hp' := ENNReal.toReal_mono (by have := fm.1; finiteness) hp
  have ha := additiveTerm_nonneg (κ := (2 : ℝ)⁻¹ ^ 10) ⟨by norm_num, by norm_num⟩
    q s
  have hf := forsMoment_nonneg
  rw [ENNReal.toReal_add (by have := fm.1; finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal ha] at hp'
  refine (ENNReal.ofReal_toReal fr).symm.le.trans (ENNReal.ofReal_le_ofReal
    (numeric ENNReal.toReal_nonneg ENNReal.toReal_nonneg hm' hp' ?_ hr))
  have hc := six_le_averagedChargeCoefficient
  have hc' : 0 ≤ averagedChargeCoefficient := by linarith
  unfold rowBudget
  rw [ENNReal.toReal_add (by have := fm.2; finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity :
    0 ≤ averagedChargeCoefficient / 2 ^ 128), ENNReal.toReal_ofReal (by norm_num :
    (0 : ℝ) ≤ 4 / 2 ^ 128), ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat]

/-- For `q` direct calls and `s ≤ 2^64` signing attempts, advantage is at most `affineRate q s +
2⁻¹²⁸ + 2⁻¹⁶⁵`. -/
theorem advantage_le_affineRate {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s)
    (hs : s ≤ 2 ^ 64) :
    advantage a ≤ ENNReal.ofReal (affineRate q s) +
      (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞)) := by
  let : MeasurableSpace Digest := ⊤
  let : MeasurableSpace Padding := ⊤
  refine ((advantage_le_complete a).trans (advantage_le_stock_average a.complete)).trans ?_
  have bound := fun seed pad => stock_le a.complete seed pad
    (fun pk => (cap pk).complete) hs
    (fun pk => wireProgram_complete_lossless (a.main (Bridge.pkMap pk)) [])
  refine (add_le_add (lintegral_mono fun seed => lintegral_mono fun pad => bound seed pad)
    le_rfl).trans ?_
  simp only [lintegral_const, evalDist_apply_univ_eq_one, mul_one, le_refl]

/-- Rational affine estimate before the two setup charges. -/
@[expose] noncomputable def affineBudget (n : ℕ) : ℝ :=
  (((n : ℝ) + 1) * (6 + 1 / 2 ^ 60 + 1 / 64) * n / 2 ^ 128 +
    (1342 / 25 - 70 / 99) * additiveBudget n +
    (99 / 70 + 70 / 99 - 2)) / (99 / 70 - 25 / 1342)

/-- For `q ≤ n ≤ 2^64` direct calls and `s ≤ 2^64` signing attempts, advantage is at most
`affineBudget n + 2⁻¹²⁸ + 2⁻¹⁶⁵`. -/
theorem advantage_le_affineBudget {q s n : ℕ} (cap : ∀ pk, (a.main pk).Within q s)
    (hq : q ≤ n) (hs : s ≤ 2 ^ 64) (hn : n ≤ 2 ^ 64) :
    advantage a ≤ ENNReal.ofReal (affineBudget n) +
      (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞)) := by
  refine (advantage_le_affineRate a (fun pk => (cap pk).mono hq hs) le_rfl).trans
    (add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  unfold affineRate affineBudget
  gcongr
  exact additiveTerm_le_budget hn le_rfl

/-- At most `affineQueryCap` direct calls and `2^64` signing attempts give advantage below
`0.499735`, including for trace-decreasing local operations. -/
theorem advantage_lt_affine_at_cap {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s)
    (hq : q ≤ affineQueryCap) (hs : s ≤ 2 ^ 64) : advantage a < 499735 / 1000000 := by
  refine (advantage_le_affineBudget a cap hq hs (by norm_num [affineQueryCap])).trans_lt ?_
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [affineBudget, additiveBudget, affineQueryCap]

/-- At most `5709800000000000000` direct calls and `2^64` signing attempts give advantage below
`0.499995`. -/
theorem advantage_lt_affine_bound {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s)
    (hq : q ≤ 5709800000000000000) (hs : s ≤ 2 ^ 64) : advantage a < 499995 / 1000000 := by
  refine (advantage_le_affineBudget a cap hq hs (by norm_num)).trans_lt ?_
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [affineBudget, additiveBudget]

/-- Largest direct budget below half success for the rational affine estimate. -/
@[expose] def touchardQueryCap : ℕ := 5710422276499121504

/-- For at most `touchardQueryCap` direct calls and `2^64` signing attempts, the Touchard estimate
gives advantage below one half. -/
theorem advantage_lt_touchard_half {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s)
    (hq : q ≤ touchardQueryCap) (hs : s ≤ 2 ^ 64) : advantage a < 1 / 2 := by
  refine (advantage_le_affineBudget a cap hq hs (by norm_num [touchardQueryCap])).trans_lt ?_
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [affineBudget, additiveBudget, touchardQueryCap]

/-- One more call crosses one half in the estimate alone. -/
theorem half_lt_affineBudget_succ :
    1 / 2 < affineBudget (touchardQueryCap + 1) + (1 / 2 ^ 128 + 1 / 2 ^ 165) := by
  norm_num [affineBudget, additiveBudget, touchardQueryCap]

end SLHDSA.SHAKE128s.CanonicalOverlay.Serial
