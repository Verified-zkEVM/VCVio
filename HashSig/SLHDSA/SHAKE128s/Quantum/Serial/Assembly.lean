/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Serial.Sides
import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.SetupCharge
import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.OpenExperiment

/-!
# The serial bound: assembly

The strong-forgery advantage of an adversary with at most `q` direct hash calls and `s ≤ 2⁶⁴`
signing requests is at most `(√(additiveTerm κ q s) + √(chargeTerm κ q))² + 2⁻¹²⁸ + 2⁻¹⁶⁵`
for every `κ ∈ (0, 1]`, provided the stock terminal effect is dominated on the projected leaf
states at every seed, padding and suffix tape (`advantage_le_of_domination`).

The proof has four steps.

* The advantage is the good canonical mass plus the bad-setup charge `2⁻¹²⁸ + 2⁻¹⁶⁵`, and the good
  canonical mass is at most the averaged stock effect mass (`meanCanonical_le_stockEffectMass`).
* At every sample, the root of the stock effect mass is at most the root of the reference side
  plus the root of `q` times the direct-call charge sum (`rpow_stockEffectMass_le_of_domination`);
  Minkowski's inequality carries this through the averages over the tape, the padding and the seed.
* The averaged reference side is at most `(q + 1) 6 (1 + κ) γ` times the averaged message-row mass
  plus `additiveTerm κ q s` (`lintegral_referenceSide_le`), and the averaged direct-call charge
  side is at most `q ε averagedChargeCoefficient` times the averaged other-row mass plus
  `4 q² ε 2⁻⁸` (`lintegral_directChargeSum_le`).
* The two row masses carry at most `q` together (`messageRowMass_add_otherRowMass_le`), so
  Cauchy–Schwarz over them gives the closed form (`le_ofReal_sq_of_root`).

At the query cap `q ≤ 5183219916972321704`, `s ≤ 2⁶⁴` and `κ = 2⁻¹⁰` the closed form is
below `1/2` (`advantage_lt_half_of_domination`).
-/

public section

open Quantum MeasureTheory OracleComp
open scoped ENNReal

namespace SLHDSA.SHAKE128s.CanonicalOverlay.Serial

open QuantumGame RandomizerGate
open SLHDSA.SHAKE128s.CanonicalGraph (Cells Padding)

local notation "extendHashTable" => OracleComp.extendTable (R := fun _ : Bytes => HashOutput)

/-! ## Averages -/

/-- Minkowski's inequality under a sampling distribution: a pointwise root comparison passes to
the averages. -/
theorem rpow_lintegral_le_add {Ω : Type} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (draw : ProbComp Ω) (p r c : Ω → ℝ≥0∞)
    (h : ∀ ω, p ω ^ (2⁻¹ : ℝ) ≤ r ω ^ (2⁻¹ : ℝ) + c ω ^ (2⁻¹ : ℝ)) :
    (∫⁻ ω, p ω ∂𝒟[draw]) ^ (2⁻¹ : ℝ) ≤
      (∫⁻ ω, r ω ∂𝒟[draw]) ^ (2⁻¹ : ℝ) + (∫⁻ ω, c ω ∂𝒟[draw]) ^ (2⁻¹ : ℝ) := by
  simpa only [add_zero] using
    rpow_inv_two_lintegral_evalDist_le_add_rpow draw p r c 0 (by simpa only [add_zero] using h)

/-- An affine bound passes to the averages under a sampling distribution. -/
theorem lintegral_le_mul_add {Ω : Type} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (draw : ProbComp Ω) (f g : Ω → ℝ≥0∞) (k b : ℝ≥0∞) (h : ∀ ω, f ω ≤ k * g ω + b) :
    ∫⁻ ω, f ω ∂𝒟[draw] ≤ k * ∫⁻ ω, g ω ∂𝒟[draw] + b := by
  calc
    _ ≤ ∫⁻ ω, (k * g ω + b) ∂𝒟[draw] := lintegral_mono h
    _ = _ := by
      rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ .of_discrete,
        lintegral_const, evalDist_apply_univ_eq_one, mul_one]

/-! ## The serial bound -/

variable {B : ℕ} {E : QReg} (a : Adversary B E (PublicKeyCore FIPS205.core))

/-- **The serial strong-forgery bound, under the stock terminal domination.** For an adversary
with at most `q` direct hash calls and `s ≤ 2⁶⁴` signing requests, and any `κ ∈ (0, 1]`, if the
stock terminal effect is dominated on the projected leaf states at every seed, padding and suffix
tape, then the advantage is at most `(√(additiveTerm κ q s) + √(chargeTerm κ q))²` plus the
bad-setup charge `2⁻¹²⁸ + 2⁻¹⁶⁵`. -/
theorem advantage_le_of_domination {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (hs : s ≤ 2 ^ 64)
    (dom : ∀ seed pad t, StockTerminalDomination a t seed pad) :
    advantage a ≤
      ENNReal.ofReal ((√(additiveTerm κ q s) + √(chargeTerm κ q)) ^ 2) +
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
  have hκ₀ : 0 ≤ 1 + κ := by linarith [hκ.1]
  set k₁ : ℝ := ((q : ℝ) + 1) * (6 * (1 + κ)) * forsMoment
  set k₂ : ℝ := (q : ℝ) * density * averagedChargeCoefficient
  set r : ℝ := 4 / (2 ^ 8 * averagedChargeCoefficient)
  let P := fun seed pad (t : suffixes a → HashOutput) => ∑' ck, keyWeight seed pad ck *
    stockEffectMass a (forgeryFrameDomain a) (mem_domain a) t seed pad ck
  let R := fun seed pad (t : suffixes a → HashOutput) =>
    ∑' c, (if Separated seed pad c then cellWeight else 0) *
      freshCoveredMass a seed pad (memo a t) c + ENNReal.ofReal (referenceTerm q s)
  let C := fun seed pad (t : suffixes a → HashOutput) =>
    (q : ℝ≥0∞) * directChargeSum a seed pad (memo a t)
  let avg := fun (f : Digest → Padding → (suffixes a → HashOutput) → ℝ≥0∞) seed pad =>
    ∫⁻ t, f seed pad t ∂𝒟[$ᵗ (suffixes a → HashOutput)]
  have root := rpow_lintegral_le_add ($ᵗ Digest)
    (fun seed => ∫⁻ pad, avg P seed pad ∂𝒟[$ᵗ Padding])
    (fun seed => ∫⁻ pad, avg R seed pad ∂𝒟[$ᵗ Padding])
    (fun seed => ∫⁻ pad, avg C seed pad ∂𝒟[$ᵗ Padding]) fun seed =>
    rpow_lintegral_le_add ($ᵗ Padding) (avg P seed) (avg R seed) (avg C seed) fun pad =>
      rpow_lintegral_le_add ($ᵗ (suffixes a → HashOutput)) (P seed pad) (R seed pad) (C seed pad)
        fun t => rpow_stockEffectMass_le_of_domination a t seed pad cap (dom seed pad t)
  have bridge : good ≤ ∫⁻ seed, ∫⁻ pad, avg P seed pad ∂𝒟[$ᵗ Padding] ∂𝒟[$ᵗ Digest] := by
    exact (meanCanonical_le_stockEffectMass a (forgeryFrameDomain a) (mem_domain a)).trans_eq rfl
  have hgood := (ENNReal.rpow_le_rpow bridge (by norm_num : (0 : ℝ) ≤ 2⁻¹)).trans root
  have hR := lintegral_le_mul_add ($ᵗ Digest)
    (fun seed => ∫⁻ pad, avg R seed pad ∂𝒟[$ᵗ Padding])
    (fun seed => ∫⁻ pad, messageRowMass a seed pad ∂𝒟[$ᵗ Padding]) (ENNReal.ofReal k₁)
    (ENNReal.ofReal (additiveTerm κ q s)) fun seed =>
    lintegral_le_mul_add ($ᵗ Padding) (avg R seed) (messageRowMass a seed) (ENNReal.ofReal k₁)
      (ENNReal.ofReal (additiveTerm κ q s)) fun pad =>
        lintegral_referenceSide_le a hκ seed pad cap hs
  have hC := lintegral_le_mul_add ($ᵗ Digest)
    (fun seed => ∫⁻ pad, avg C seed pad ∂𝒟[$ᵗ Padding])
    (fun seed => ∫⁻ pad, otherRowMass a seed pad ∂𝒟[$ᵗ Padding]) (ENNReal.ofReal k₂)
    (ENNReal.ofReal (k₂ * q * r)) fun seed =>
    lintegral_le_mul_add ($ᵗ Padding) (avg C seed) (otherRowMass a seed) (ENNReal.ofReal k₂)
      (ENNReal.ofReal (k₂ * q * r)) fun pad => lintegral_directChargeSum_le a seed pad cap
  have hTN : (∫⁻ seed, ∫⁻ pad, messageRowMass a seed pad ∂𝒟[$ᵗ Padding] ∂𝒟[$ᵗ Digest]) +
      (∫⁻ seed, ∫⁻ pad, otherRowMass a seed pad ∂𝒟[$ᵗ Padding] ∂𝒟[$ᵗ Digest]) ≤
        ENNReal.ofReal q := by
    rw [ENNReal.ofReal_natCast, ← lintegral_add_left .of_discrete]
    refine (lintegral_mono fun seed => ?_).trans
      (by rw [lintegral_const, evalDist_apply_univ_eq_one, mul_one])
    rw [← lintegral_add_left .of_discrete]
    exact (lintegral_mono fun pad => messageRowMass_add_otherRowMass_le a seed pad cap).trans
      (by rw [lintegral_const, evalDist_apply_univ_eq_one, mul_one])
  have hJ := averagedChargeCoefficient_pos
  have hfin := le_ofReal_sq_of_root (G := good) (k₀ := additiveTerm κ q s) (k₁ := k₁) (k₂ := k₂)
    (Q := q) (r := r) (additiveTerm_nonneg hκ q s)
    (by have := forsMoment_nonneg; positivity)
    (by have := density_nonneg; positivity) (Nat.cast_nonneg _) (by positivity) hTN
    (hgood.trans (add_le_add (ENNReal.rpow_le_rpow hR (by norm_num))
      (ENNReal.rpow_le_rpow hC (by norm_num))))
  refine hfin.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  congr 3
  unfold chargeTerm k₁ k₂ r density forsMoment
  field_simp
  ring

/-- **The serial bound at the query cap, under the stock terminal domination.** For an
adversary with at most `5183219916972321704` direct hash calls and `2⁶⁴` signing requests, if the
stock terminal effect is dominated on the projected leaf states at every seed, padding and suffix
tape, then the advantage is below `1/2`. -/
theorem advantage_lt_half_of_domination {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s)
    (hq : q ≤ 5183219916972321704) (hs : s ≤ 2 ^ 64)
    (dom : ∀ seed pad t, StockTerminalDomination a t seed pad) :
    advantage a < 1 / 2 :=
  (advantage_le_of_domination a (κ := (2 : ℝ)⁻¹ ^ 10) ⟨by norm_num, by norm_num⟩
    (fun pk => (cap pk).mono hq hs) le_rfl dom).trans_lt closedForm_queryCap_lt_half

end SLHDSA.SHAKE128s.CanonicalOverlay.Serial
