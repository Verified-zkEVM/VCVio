/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsProjected
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.HarmonicBudget
import ToMathlib.Data.ENNReal.HarmonicStep
import ToMathlib.NumberTheory.Harmonic.Defs

/-!
# Harmonic accounting at parallel FORS rounds

The clock counts direct rounds. The first lane is covered by the existing
harmonic reserve and additional lanes pay their discounted occupancy cost.
-/

public section
open Quantum Matrix QuantumRuntime
open scoped ENNReal ComplexOrder Kronecker
namespace SLHDSA.SHAKE128s.CanonicalOverlay
open AdaptiveFors ForsCoverage

private theorem harmonic_step (q t k : ℕ) (ht : t + 1 ≤ q) (r L : ℝ)
    (hr : 0 ≤ r) (hL : 0 ≤ L) {S S' O O' T T' x : ℝ≥0∞}
    (score : S' ^ (2⁻¹ : ℝ) ≤ S ^ (2⁻¹ : ℝ) + x ^ (2⁻¹ : ℝ))
    (occ : O' ≤ O + k * T) (tr : T' ≤ T) :
    (S' + ENNReal.ofReal r * O') / ((t : ℝ≥0∞) + 1) +
        ENNReal.ofReal (r * ((harmonic q : ℝ) - harmonic (t + 1)) + L) * T' ≤
      (S + ENNReal.ofReal r * O) / t +
        ENNReal.ofReal (r * ((harmonic q : ℝ) - harmonic t) + L) * T +
        (x + ENNReal.ofReal r * ((k - 1 : ℕ) * T) / ((t : ℝ≥0∞) + 1)) := by
  have hHt : (harmonic (t + 1) : ℝ) = harmonic t + 1 / ((t : ℝ) + 1) := by
    rw [harmonic_succ]; push_cast; ring
  have hq1 : (harmonic (t + 1) : ℝ) ≤ harmonic q := Rat.cast_le.mpr (harmonic_mono ht)
  have hres : 0 ≤ r * ((harmonic q : ℝ) - harmonic (t + 1)) + L := by
    have := sub_nonneg.mpr hq1
    positivity
  have hsplit : ENNReal.ofReal r * T / ((t : ℝ≥0∞) + 1) +
      ENNReal.ofReal (r * ((harmonic q : ℝ) - harmonic (t + 1)) + L) * T =
      ENNReal.ofReal (r * ((harmonic q : ℝ) - harmonic t) + L) * T := by
    rw [ENNReal.mul_div_right_comm, show ((t : ℝ≥0∞) + 1) = ENNReal.ofReal ((t : ℝ) + 1) by
        rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one],
      ← ENNReal.ofReal_div_of_pos (by positivity), ← add_mul,
      ← ENNReal.ofReal_add (by positivity) hres]
    congr 2
    rw [hHt]; ring
  have hdiv : ENNReal.ofReal r * O / ((t : ℝ≥0∞) + 1) ≤ ENNReal.ofReal r * O / t :=
    ENNReal.div_le_div_left (by simp) _
  have ho : O' ≤ O + (T + (k - 1 : ℕ) * T) := by
    have hk : (k : ℝ≥0∞) ≤ 1 + (k - 1 : ℕ) := by exact_mod_cast (show k ≤ 1 + (k - 1) by omega)
    refine occ.trans (add_le_add le_rfl ?_)
    simpa only [add_mul, one_mul] using mul_le_mul_left hk T
  rw [ENNReal.add_div]
  refine (add_le_add (add_le_add (ENNReal.div_add_one_le_div_add_of_rpow_le t score)
    (ENNReal.div_le_div_right (mul_le_mul_right ho _) _)) (mul_le_mul_right tr _)).trans ?_
  rw [mul_add, mul_add, ENNReal.add_div, ENNReal.add_div]
  refine (add_le_add (add_le_add le_rfl (add_le_add hdiv le_rfl)) le_rfl).trans ?_
  rw [← hsplit, ENNReal.add_div]
  exact le_of_eq (by ac_rfl)

variable {D S : Finset Bytes} (setup : Setup) (scope : SigningScope D setup.pk S)
  (κ : ℝ) (q s : ℕ)

/-- Increment for a batch at rank t. The reserve pays for one lane even at width zero. -/
@[expose] noncomputable def forsRoundCharge (t k : ℕ) (h : List HashOutput) (T : ℝ) : ℝ≥0∞ :=
  ((q : ℝ≥0∞) + 1) *
    (ENNReal.ofReal (6 * (1 + κ) * liveMean (s - h.length) h * k * T) +
      ENNReal.ofReal (kappaGuardRate κ) * ((k - 1 : ℕ) * ENNReal.ofReal T) / ((t : ℝ≥0∞) + 1))

/-- A projected batch advances the harmonic clock once regardless of its width. -/
theorem forsHarmonicBound_batch_le (hκ : κ ∈ Set.Ioc 0 1)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (t k : ℕ) (ht : t + 1 ≤ q) (c : NonceCache) (h : List HashOutput)
    {A : QReg} (E : QReg) (ports : A ≃ (Fin k → D × DigestBits) × E)
    (ρ : SubState (A × Database D DigestBits)) :
    forsHarmonicBound D setup scope κ q s
        (QReg.of ((Fin k → D × DigestBits) × E)) (t + 1) c h
        (projectedBatchPost setup h k E ports ρ) ≤
      forsHarmonicBound D setup scope κ q s A t c h ρ +
        forsRoundCharge κ q s t k h ρ.matrix.trace.re := by
  have b := projected_fors_batch_le (κ := κ) ⟨hκ.1.le, hκ.2⟩ setup separated scope c h
    (s - h.length) k E ports ρ.posSemidef
  rw [forsHarmonicBound_eq, forsHarmonicBound_eq, forsRoundCharge, ← mul_add,
    Nat.cast_add, Nat.cast_one]
  refine mul_le_mul_right (harmonic_step q t k ht _ _ (kappaGuardRate_nonneg hκ.1)
    (by rw [liveScale_eq]; positivity) b.1 b.2 ?_) _
  apply ENNReal.ofReal_le_ofReal
  let G := (1 : Matrix A A ℂ) ⊗ₖ goodProjector (projectedTargets D setup h)
  have hp : (MatrixMap.conj G ρ.matrix).PosSemidef := by
    rw [MatrixMap.conj_apply]
    exact ρ.posSemidef.mul_mul_conjTranspose_same _
  exact (DSubInstrument.trace_re_branch_apply_le
    ((compressedRuntime D DigestBits).batch.queryStep ((), k) E ports) () hp).trans
      (projection_trace_le G (isStarProjection_one_kronecker_goodProjector _) ρ.posSemidef)

end SLHDSA.SHAKE128s.CanonicalOverlay
