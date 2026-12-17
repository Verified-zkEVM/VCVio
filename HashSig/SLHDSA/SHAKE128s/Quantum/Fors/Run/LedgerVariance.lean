/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.LiveBudget
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Variance

/-!
# Variance of the live FORS ledger mean

`ledgerVariance s` is the second moment of the zero-horizon mean candidate potential after `s`
independent raw digest reads from the empty served ledger, centred at its exact mean
`μ₀ = liveMean s []`. For `s ≤ 2⁶⁴` it is at most `2⁻²⁹⁴` (`ledgerVariance_le`); the bound
behind it is `T₂₈(2) / 2³⁹⁹ ≈ 2⁻³¹⁵·²`. The expected positive excess of the ledger mean over
`μ₀` is at most `√(ledgerVariance s)` (`disclosureAverage_ledgerExcess_le_sqrt`), which is at
most `2⁻¹⁵⁷` by the Touchard estimate (`sqrt_ledgerVariance_le_touchard`).
-/

public section

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open ForsCoverage AdaptiveFors

/-- The ideal independent-ledger variance `Var(μ_final)` around the exact mean
`μ₀ = liveMean s []`. -/
@[expose] noncomputable def ledgerVariance (s : ℕ) : ℝ :=
  disclosureAverage liveParse
    (fun d => (meanCandidatePotential liveParse 0 d - liveMean s []) ^ 2) s (servedDisclosures [])

/-- **Ideal ledger variance.** After at most `2⁶⁴` independent reads the ledger mean has
variance at most `2⁻²⁹⁴`. -/
theorem ledgerVariance_le {s : ℕ} (hs : s ≤ 2 ^ 64) : ledgerVariance s ≤ 1 / 2 ^ 294 := by
  rw [ledgerVariance, liveMean_eq, servedDisclosures_empty, liveParse_eq]
  exact ledgerMeanVariance_le bitsEquiv.symm s hs

/-- Rounding the twenty-eighth Touchard moment directly at the scale
used by the serial certificate gives a tighter standard deviation. -/
theorem sqrt_ledgerVariance_le_touchard {s : ℕ} (hs : s ≤ 2 ^ 64) :
    √(ledgerVariance s) ≤ 1 / 2 ^ 157 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [ledgerVariance, liveMean_eq, servedDisclosures_empty, liveParse_eq]
  refine (ledgerMeanVariance_le_touchard bitsEquiv.symm s hs).trans ?_
  rw [touchard28_eq, show (2 : ℝ) ^ 399 = 2 ^ 85 * (2 ^ 157) ^ 2 by rw [← pow_mul, ← pow_add]]
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [one_mul, mul_le_mul_iff_left₀ (by positivity)]
  norm_num

/-- The ledger standard deviation is at most `2⁻¹⁴⁷`. -/
theorem sqrt_ledgerVariance_le {s : ℕ} (hs : s ≤ 2 ^ 64) :
    √(ledgerVariance s) ≤ 1 / 2 ^ 147 := by
  have h : √(1 / 2 ^ 294 : ℝ) = 1 / 2 ^ 147 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity), div_mul_div_comm, ← pow_add]
    norm_num
  exact h ▸ Real.sqrt_le_sqrt (ledgerVariance_le hs)

/-- The expected positive excess of the ledger mean over `μ₀` is at most the ledger standard
deviation. -/
theorem disclosureAverage_ledgerExcess_le_sqrt (s : ℕ) :
    disclosureAverage liveParse
        (fun d => max (meanCandidatePotential liveParse 0 d - liveMean s []) 0) s
        (servedDisclosures []) ≤ √(ledgerVariance s) := by
  have : Nonempty DigestBits := ⟨bitsEquiv (Classical.arbitrary _)⟩
  refine Real.le_sqrt_of_sq_le ((disclosureAverage_sq_le liveParse _ s _).trans ?_)
  refine disclosureAverage_mono liveParse (fun d => ?_) s _
  rcases le_total (meanCandidatePotential liveParse 0 d - liveMean s []) 0 with h | h
  · rw [max_eq_right h, zero_pow two_ne_zero]; positivity
  · rw [max_eq_left h]

end SLHDSA.SHAKE128s.CanonicalOverlay
