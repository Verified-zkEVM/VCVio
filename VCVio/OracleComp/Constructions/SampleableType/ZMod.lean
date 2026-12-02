/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import VCVio.EvalDist.MeasureTVDist.Basic
public import VCVio.OracleComp.Constructions.SampleableType.Measure
import ToMathlib.MeasureTheory.Measure.TotalVariation.ZMod

/-!
# Modular-reduction bias of a uniform sample

Sampling `x` uniformly from `Fin N` and returning `x` as an element of `ZMod n` is at statistical
distance exactly `(N % n) * (n - N % n) / (n * N)` from sampling `ZMod n` uniformly. The distance
is below `n / N`, so below `n / 2 ^ k` for `N = 2 ^ k`. The samplers of `Fin N` and `ZMod n` are
arbitrary `SampleableType` instances.

The exact value adapts `measureETVDist_sampleRandom64_liftChalTo64` in Google DeepMind's
code-verification repository (commit `808b4b7`,
`Computational/Proofs/SignalPqxdh/XeddsaRom/ForkingReduction.lean`). That lemma compares the dual
lift form, a uniform residue lifted to a uniform preimage, with uniform `Fin (2 ^ 512)`. There
`n = l25519`, and its bound `deltaWide` is the same value. The measure form is
`MeasureTheory.Measure.statEDist_map_natCast_uniformOn_zmod`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SampleableType

/-- A uniform sample of `Fin N` cast to `ZMod n` is at statistical distance exactly
`(N % n) * (n - N % n) / (n * N)` from a uniform sample of `ZMod n`, for all positive `N` and
`n`. -/
theorem measureETVDist_natCast_uniformSample_zmod (N n : ℕ) [NeZero N] [NeZero n]
    [SampleableType (_root_.Fin N)] [SampleableType (ZMod n)]
    [MeasurableSpace (ZMod n)] [MeasurableSingletonClass (ZMod n)] :
    measureETVDist ((fun x : _root_.Fin N => (x.val : ZMod n)) <$> ($ᵗ _root_.Fin N))
      ($ᵗ ZMod n) = ((N % n * (n - N % n) : ℕ) : ℝ≥0∞) / (n * N) := by
  rw [measureETVDist, evalDist_map_of_discrete, SampleableType.evalDist_uniformSample,
    SampleableType.evalDist_uniformSample]
  exact Measure.statEDist_map_natCast_uniformOn_zmod N n

/-- A uniform sample of `Fin N` cast to `ZMod n` is at statistical distance less than `n / N`
from a uniform sample of `ZMod n`. -/
theorem measureETVDist_natCast_uniformSample_zmod_lt (N n : ℕ) [NeZero N] [NeZero n]
    [SampleableType (_root_.Fin N)] [SampleableType (ZMod n)]
    [MeasurableSpace (ZMod n)] [MeasurableSingletonClass (ZMod n)] :
    measureETVDist ((fun x : _root_.Fin N => (x.val : ZMod n)) <$> ($ᵗ _root_.Fin N))
      ($ᵗ ZMod n) < (n : ℝ≥0∞) / N := by
  have hN : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hn : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hlt : N % n * (n - N % n) < n * n :=
    (Nat.mul_le_mul_left _ (Nat.sub_le n _)).trans_lt
      (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.pos_of_neZero n)) (Nat.pos_of_neZero n))
  rw [measureETVDist_natCast_uniformSample_zmod,
    ← ENNReal.mul_div_mul_left (n : ℝ≥0∞) N hn (ENNReal.natCast_ne_top n)]
  exact ENNReal.div_lt_div_right (mul_ne_zero hn hN)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (ENNReal.natCast_ne_top N))
    (by exact_mod_cast hlt)

/-- A uniform sample of `Fin (2 ^ k)` cast to `ZMod n` is at statistical distance less than
`n / 2 ^ k` from a uniform sample of `ZMod n`. -/
theorem measureETVDist_natCast_uniformSample_zmod_two_pow_lt (k n : ℕ) [NeZero n]
    [SampleableType (_root_.Fin (2 ^ k))] [SampleableType (ZMod n)]
    [MeasurableSpace (ZMod n)] [MeasurableSingletonClass (ZMod n)] :
    measureETVDist
      ((fun x : _root_.Fin (2 ^ k) => (x.val : ZMod n)) <$> ($ᵗ _root_.Fin (2 ^ k)))
      ($ᵗ ZMod n) < (n : ℝ≥0∞) / 2 ^ k := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    measureETVDist_natCast_uniformSample_zmod_lt (2 ^ k) n

end SampleableType
