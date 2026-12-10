/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointRelease
public import VCVio.Quantum.Comp.HistoryEventHybrid
public import VCVio.Quantum.Comp.StopBeforeQuery
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.ArrivalBudget
import all HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointPoint

/-!
# Traces, charge coefficient and stock runtime of the projected reference

These are the ingredients of the averaged Kraus charge of the projected reference against a stock
reference (`sum_projected_rankKrausWeight_average_le_rows`).

* **Traces at direct ranks.** A program making at most `q` direct calls has no arrival at a
  direct rank `n ≥ q` (`tsum_ofReal_trace_projectedPrefix_post_eq_zero`), so its arrivals, summed
  over all direct ranks, carry at most `q` in trace
  (`tsum_tsum_ofReal_trace_projectedPrefix_post_le`).
* **The charge coefficient.** Structural rows pay `averagedChargeCoefficient` `ε` per unit of row
  mass, where `averagedChargeCoefficient = 4 + (√2 + 2 √ε)² / (1 - ε)` and `ε = 2⁻¹ ^ 128`. It lies
  between `6` and `6 + 2⁻¹ ^ 60` (`six_le_averagedChargeCoefficient`,
  `averagedChargeCoefficient_le`).
* **The stock runtime.** Its steps `stockSteps` make the overlaid call with a stock table at a
  direct call and the signing read at a signing call; its Kraus operators are `stockKraus`
  (`stockSteps_branch`).
-/

public section

open Quantum Matrix SLHDSA.SHAKE128s.CanonicalGraph SLHDSA.SHAKE128s.ForsCoverage
open scoped ENNReal Kronecker ComplexOrder BigOperators

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumRuntime RandomizerGate

variable (D : Finset Bytes) {X : Type} [Fintype X] [DecidableEq X] (address : X → D)

/-! ## Traces at direct ranks -/

/-- A program making at most `q` direct calls has no arrival at a direct rank `n ≥ q`. -/
theorem tsum_ofReal_trace_projectedPrefix_post_eq_zero (setup : Setup) (memo : Bytes → Digest)
    {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (x : QuantumComp L (referenceSpec X) Z A) (served : List HashOutput)
    (start : SubState (A × Database D DigestBits)) {q n : ℕ}
    (bound : x.IsQueryBoundAt (.inl ()) q) (past : q ≤ n) :
    ∑' a, ENNReal.ofReal
      ((projectedPrefix D address I (referenceDirect X) setup memo x served n).post start
        a).matrix.trace.re = 0 := by
  have hfail : projectedPrefix D address I (referenceDirect X) setup memo x served n =
      DSubInstrument.fail := by
    unfold projectedPrefix
    exact QuantumComp.rankPrefix_eq_fail_of_queryBoundAt _ _ _ _ _ _ (Sum.inl ())
      (referenceDirect_eq_true_iff X) x served bound past
  simp [hfail, DSubInstrument.matrix_post, DSubInstrument.branch_fail]

/-- The arrivals of a program making at most `q` direct calls, summed over all direct ranks, carry
at most `q` in trace. -/
theorem tsum_tsum_ofReal_trace_projectedPrefix_post_le (setup : Setup) (memo : Bytes → Digest)
    {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (x : QuantumComp L (referenceSpec X) Z A) (served : List HashOutput)
    (start : SubState (A × Database D DigestBits)) {q : ℕ}
    (bound : x.IsQueryBoundAt (.inl ()) q) :
    ∑' n, ∑' a, ENNReal.ofReal
      ((projectedPrefix D address I (referenceDirect X) setup memo x served n).post start
        a).matrix.trace.re ≤ q := by
  rw [tsum_eq_sum (s := Finset.range q) fun n hn => tsum_ofReal_trace_projectedPrefix_post_eq_zero
    D address setup memo I x served start bound (by simpa using hn)]
  refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ≥0∞)) fun n _ => ?_).trans (by simp)
  simp only [DSubInstrument.matrix_post]
  exact ((projectedPrefix D address I (referenceDirect X) setup memo x served
    n).isCPTNIFamily.tsum_ofReal_trace_re_le start.posSemidef).trans
    (ENNReal.ofReal_le_one.2 start.trace_re_le_one)

/-! ## The charge coefficient -/

/-- The coefficient `4 + (√2 + 2 √ε)² / (1 - ε)` of the averaged Kraus charge on structural
rows, at the target density `ε = 2⁻¹ ^ 128`. -/
@[expose] noncomputable def averagedChargeCoefficient : ℝ :=
  4 + (√2 + 2 * √((2 : ℝ)⁻¹ ^ 128)) ^ 2 / (1 - (2 : ℝ)⁻¹ ^ 128)

/-- The averaged charge coefficient is at most `6 + 2⁻¹ ^ 60`. -/
theorem averagedChargeCoefficient_le : averagedChargeCoefficient ≤ 6 + (2 : ℝ)⁻¹ ^ 60 := by
  unfold averagedChargeCoefficient
  have key (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
      4 + (√2 + 2 * t) ^ 2 / (1 - t ^ 2) ≤ 6 + 16 * t := by
    have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs1 : √2 ≤ 3 / 2 := by nlinarith [Real.sqrt_nonneg 2]
    have hpos : 0 < 1 - t ^ 2 := by nlinarith
    have : (√2 + 2 * t) ^ 2 / (1 - t ^ 2) ≤ 2 + 16 * t := by
      rw [div_le_iff₀ hpos]
      nlinarith [mul_le_mul_of_nonneg_right hs1 ht0, mul_nonneg ht0 ht0,
        mul_nonneg (mul_nonneg ht0 ht0) ht0]
    linarith
  have hsq : (2 : ℝ)⁻¹ ^ 128 = ((2 : ℝ)⁻¹ ^ 64) ^ 2 := by rw [← pow_mul]
  have h60 : (2 : ℝ)⁻¹ ^ 60 = 16 * (2 : ℝ)⁻¹ ^ 64 := by norm_num
  rw [hsq, h60, Real.sqrt_sq (by positivity)]
  exact key _ (by positivity)
    ((pow_le_of_le_one (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num))

/-- The averaged charge coefficient is at least `6`. -/
theorem six_le_averagedChargeCoefficient : 6 ≤ averagedChargeCoefficient := by
  unfold averagedChargeCoefficient
  have h2 : 2 ≤ (√2 + 2 * √((2 : ℝ)⁻¹ ^ 128)) ^ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2,
      Real.sqrt_nonneg ((2 : ℝ)⁻¹ ^ 128)]
  have : (√2 + 2 * √((2 : ℝ)⁻¹ ^ 128)) ^ 2 ≤
      (√2 + 2 * √((2 : ℝ)⁻¹ ^ 128)) ^ 2 / (1 - (2 : ℝ)⁻¹ ^ 128) :=
    le_div_self (by positivity) (by norm_num) (by norm_num)
  linarith

/-- The averaged charge coefficient is positive. -/
theorem averagedChargeCoefficient_pos : 0 < averagedChargeCoefficient :=
  lt_of_lt_of_le (by norm_num) six_le_averagedChargeCoefficient

/-! ## The stock runtime -/

private theorem posSemidef_one_sub_overlay (stock : X → Option DigestBits) :
    (1 - (AdditiveOracle.overlayCompressedKraus address stock)ᴴ *
      AdditiveOracle.overlayCompressedKraus address stock :
        Matrix ((X × DigestBits) × Database D DigestBits)
          ((X × DigestBits) × Database D DigestBits) ℂ).PosSemidef := by
  rw [AdditiveOracle.conjTranspose_overlayCompressedKraus_mul_self, sub_self]
  exact PosSemidef.zero

/-- The steps of a stock runtime over the compressed oracle: the overlaid call with the table
`stock` at a direct call, and the signing read at a signing call. Its Kraus operators are
`stockKraus` (`stockSteps_branch`). -/
noncomputable def stockSteps (setup : Setup) (memo : Bytes → Digest)
    (stock : X → Option DigestBits) : (i : (referenceSpec X).Port) →
      SubInstrument ((referenceSpec X).In i × Database D DigestBits)
        ((referenceSpec X).Out i × Database D DigestBits) ((referenceSpec X).Result i)
  | .inl _ => SubInstrument.ofMap
      (MatrixMap.conj (AdditiveOracle.overlayCompressedKraus address stock))
      (MatrixMap.isCP_conj _) (MatrixMap.isTNI_conj (posSemidef_one_sub_overlay D address stock))
  | .inr request => signStep D setup memo request

/-- Each branch of the stock steps conjugates by the stock Kraus operator. -/
theorem stockSteps_branch (setup : Setup) (memo : Bytes → Digest)
    (stock : X → Option DigestBits) (i : (referenceSpec X).Port) (r : (referenceSpec X).Result i) :
    (stockSteps D address setup memo stock i).branch r =
      MatrixMap.conj (stockKraus D address setup memo stock i r) := by
  cases i with
  | inl u => rfl
  | inr request => exact branch_signStep D setup memo request r

/-- The signing step of a stock runtime is the signing read of the projected reference. -/
theorem stockSteps_inr (setup : Setup) (memo : Bytes → Digest) (stock : X → Option DigestBits)
    (request : Message) :
    stockSteps D address setup memo stock (.inr request) = signStep D setup memo request := by
  rw [stockSteps]

end SLHDSA.SHAKE128s.CanonicalOverlay
