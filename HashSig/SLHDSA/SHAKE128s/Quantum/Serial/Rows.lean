/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Serial.Constants
public import HashSig.SLHDSA.SHAKE128s.Quantum.Serial.Basic
public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointProjectedCells
import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.FirstFrameSigning

/-!
# The serial bound: tape averages and row masses

The direct-call charge side of the serial bound charges the direct calls of the projected
reference with the memo of a suffix tape, and the FORS side charges the deferred projected run,
which draws the signing nonces at their first request. Averaging the first over the uniform suffix
tape gives the second (`lintegral_fixedRun_eq`, from `deferredProjectedRun_eq_completed`). In
particular the tape average of a row mass of the projected reference is the deferred row mass
`deferredRows` (`lintegral_rowMass_eq`), and a row class and its complement carry at most the
direct-call cap `q` (`deferredRows_add_not_le`).

The direct-call charge sum `directChargeSum` is the cell average of the row-weighted Kraus charge
of `sum_projected_rankKrausWeight_average_le_messageCells`: `averagedChargeCoefficient · ε` on the
rows outside the separated message cells and `4 ε` on the separated message cells when the public
root has a zero leading byte. The tape average of `q` times it is at most
`q ε averagedChargeCoefficient` times the average deferred mass of the rows outside the message
cells (`otherRowMass`) plus `4 q² ε · 2⁻⁸` (`lintegral_directChargeSum_le`).
-/

public section

open Quantum Matrix MeasureTheory OracleComp
open scoped ENNReal ComplexOrder

namespace SLHDSA.SHAKE128s.CanonicalOverlay.Serial

open QuantumGame QuantumComp QuantumRuntime ForsCoverage RandomizerGate
open SLHDSA.SHAKE128s.CanonicalGraph (Cells Padding)

variable {B : ℕ} {E : QReg} (a : Adversary B E (PublicKeyCore FIPS205.core))

/-! ## Lazy sampling of the signing nonces -/

/-- The memo of a suffix tape is the signing-tape memo. -/
theorem memo_eq_signingTapeMemo (t : suffixes a → HashOutput) :
    memo a t = signingTapeMemo (suffixes a) t := by
  rw [memo, tape, signingTapeMemo_eq]

/-- **Lazy sampling.** For a charge and a payoff that ignore the nonce cache, the average over the
uniform suffix tape of the projected run with the memo of the tape is the deferred projected run
from the empty cache. -/
theorem lintegral_fixedRun_eq (seed : Digest) (pad : Padding) (c : Cells)
    (stop : List HashOutput → Bool) (charge : ProjectedWeight B (domain a))
    (finish : ∀ U, StockLeaf B E U → List HashOutput →
      Matrix (U × QReg.of (Database (domain a) DigestBits))
        (U × QReg.of (Database (domain a) DigestBits)) ℂ → ℝ≥0∞) :
    let : MeasurableSpace (suffixes a → HashOutput) := ⊤
    ∫⁻ t, fixedRun a seed pad (memo a t) c stop (fun _ => charge) (fun U y _ => finish U y)
        ∂𝒟[$ᵗ (suffixes a → HashOutput)] =
      deferred a seed pad c stop (fun _ => charge) (fun U y _ => finish U y) := by
  intro _
  rw [lintegral_evalDist_eq_tsum, deferred, deferredProjectedRun_eq_completed]
  simp only [NonceCache.complete_empty, fixedRun, memo_eq_signingTapeMemo]

/-! ## Row masses -/

/-- The row mass of the projected reference at cells `c` with the memo `memo`. -/
@[expose] noncomputable def rowMass (seed : Digest) (pad : Padding) (memo : Bytes → Digest)
    (c : Cells) (row : QuantumGame.Address B → Prop) : ℝ≥0∞ :=
  projectedRowMass (domain a) (address a) (setup seed pad c) memo LocalSig.Interp.instruments
    (program a (setup seed pad c).pk) [] a.initial row

/-- The deferred row mass at cells `c`: the weight on `row` of the direct calls of the deferred
projected run. -/
@[expose] noncomputable def deferredRows (seed : Digest) (pad : Padding) (c : Cells)
    (row : QuantumGame.Address B → Prop) [DecidablePred row] : ℝ≥0∞ :=
  deferred a seed pad c (fun _ => false) (fun _ => directRowWeight (domain a) row)
    (fun _ _ _ _ _ => 0)

/-- A row mass is the projected run with a complete memo charging the row weight. -/
theorem rowMass_eq_fixedRun (seed : Digest) (pad : Padding) (memo : Bytes → Digest) (c : Cells)
    (row : QuantumGame.Address B → Prop) [DecidablePred row] :
    rowMass a seed pad memo c row =
      fixedRun a seed pad memo c (fun _ => false) (fun _ => directRowWeight (domain a) row)
        (fun _ _ _ _ _ => 0) := by
  rw [rowMass, ← historyArrivalWeight_directRowWeight_eq, fixedRun,
    ← historyArrivalWeight_eq_deferredProjectedRun]
  rfl

/-- The tape average of a row mass is the deferred row mass. -/
theorem lintegral_rowMass_eq (seed : Digest) (pad : Padding) (c : Cells)
    (row : QuantumGame.Address B → Prop) [DecidablePred row] :
    let : MeasurableSpace (suffixes a → HashOutput) := ⊤
    ∫⁻ t, rowMass a seed pad (memo a t) c row ∂𝒟[$ᵗ (suffixes a → HashOutput)] =
      deferredRows a seed pad c row := by
  intro _
  simp only [rowMass_eq_fixedRun]
  exact lintegral_fixedRun_eq a seed pad c _ _ _

/-- A row class and its complement carry at most the direct-call cap. -/
theorem rowMass_add_not_le (seed : Digest) (pad : Padding) (memo : Bytes → Digest) (c : Cells)
    {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s) (row : QuantumGame.Address B → Prop) :
    rowMass a seed pad memo c row + rowMass a seed pad memo c (fun p => ¬ row p) ≤ q :=
  projectedRowMass_add_not_le (domain a) (address a) LocalSig.Interp.instruments
    (setup seed pad c) memo (program a (setup seed pad c).pk) [] a.initial
    (wireProgram_queryBound _ [] (cap _)) row

/-- A deferred row class and its complement carry at most the direct-call cap. -/
theorem deferredRows_add_not_le (seed : Digest) (pad : Padding) (c : Cells) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) (row : QuantumGame.Address B → Prop)
    [DecidablePred row] :
    deferredRows a seed pad c row + deferredRows a seed pad c (fun p => ¬ row p) ≤ q := by
  let : MeasurableSpace (suffixes a → HashOutput) := ⊤
  rw [← lintegral_rowMass_eq, ← lintegral_rowMass_eq, ← lintegral_add_left .of_discrete]
  calc
    _ ≤ ∫⁻ _, (q : ℝ≥0∞) ∂𝒟[$ᵗ (suffixes a → HashOutput)] :=
      lintegral_mono fun t => rowMass_add_not_le a seed pad (memo a t) c cap row
    _ = q := by rw [lintegral_const, evalDist_apply_univ_eq_one, mul_one]

/-! ## The direct-call charge sum -/

/-- The separated message rows at cells `c`. -/
@[expose] def messageRow (seed : Digest) (pad : Padding) (c : Cells)
    (p : QuantumGame.Address B) : Prop :=
  separatedMessageRow (domain a) (address a) (setup seed pad c).pk p

/-- The total uniform cell weight is one. -/
theorem tsum_cellWeight : ∑' _ : Cells, cellWeight = 1 := by
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cellWeight,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]

open Classical in
/-- **The direct-call charge sum.** The cell average of the row masses of the projected reference
with the memo `memo`, charged `averagedChargeCoefficient · ε` outside the separated message rows
and `4 ε` on them when the public root has a zero leading byte. -/
@[expose] noncomputable def directChargeSum (seed : Digest) (pad : Padding)
    (memo : Bytes → Digest) : ℝ≥0∞ :=
  ∑ c, cellWeight *
    (ENNReal.ofReal (averagedChargeCoefficient / 2 ^ 128) *
        rowMass a seed pad memo c (fun p => ¬ messageRow a seed pad c p) +
      (if rootFrame (setup seed pad c).pk then ENNReal.ofReal (4 / 2 ^ 128) else 0) *
        rowMass a seed pad memo c (messageRow a seed pad c))

open Classical in
/-- The deferred mass of the rows outside the separated message rows, averaged over the cells. -/
@[expose] noncomputable def otherRowMass (seed : Digest) (pad : Padding) : ℝ≥0∞ :=
  ∑' c, cellWeight * deferredRows a seed pad c (fun p => ¬ messageRow a seed pad c p)

open Classical in
/-- The deferred mass of the separated message rows, averaged over the cells. -/
@[expose] noncomputable def messageRowMass (seed : Digest) (pad : Padding) : ℝ≥0∞ :=
  ∑' c, cellWeight * deferredRows a seed pad c (messageRow a seed pad c)

/-- The averaged message-row and other-row masses carry at most the direct-call cap. -/
theorem messageRowMass_add_otherRowMass_le (seed : Digest) (pad : Padding) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) :
    messageRowMass a seed pad + otherRowMass a seed pad ≤ q := by
  classical
  unfold messageRowMass otherRowMass
  rw [← tsum_add]
  calc
    _ ≤ ∑' _ : Cells, cellWeight * (q : ℝ≥0∞) := tsum_le_tsum fun c => by
      rw [← mul_add]
      exact mul_le_mul_right (deferredRows_add_not_le a seed pad c cap _) _
    _ = q := by rw [ENNReal.tsum_mul_right, tsum_cellWeight, one_mul]

open Classical in
/-- Average the direct charge before multiplying by the hybrid length. This is
the scale of the actual projection loss, including at zero direct calls. -/
theorem lintegral_directChargeSum_unscaled_le (seed : Digest) (pad : Padding) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) :
    let : MeasurableSpace (suffixes a → HashOutput) := ⊤
    ∫⁻ t, directChargeSum a seed pad (memo a t) ∂𝒟[$ᵗ (suffixes a → HashOutput)] ≤
      ENNReal.ofReal (averagedChargeCoefficient / 2 ^ 128) * otherRowMass a seed pad +
        ENNReal.ofReal (4 / 2 ^ 128) * q * (2 ^ 8)⁻¹ := by
  intro _
  have hsum : ∫⁻ t, directChargeSum a seed pad (memo a t) ∂𝒟[$ᵗ (suffixes a → HashOutput)] =
      ∑ c, cellWeight *
        (ENNReal.ofReal (averagedChargeCoefficient / 2 ^ 128) *
            deferredRows a seed pad c (fun p => ¬ messageRow a seed pad c p) +
          (if rootFrame (setup seed pad c).pk then ENNReal.ofReal (4 / 2 ^ 128) else 0) *
            deferredRows a seed pad c (messageRow a seed pad c)) := by
    unfold directChargeSum
    rw [lintegral_finsetSum _ fun _ _ => .of_discrete]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [lintegral_const_mul _ .of_discrete, lintegral_add_left .of_discrete,
      lintegral_const_mul _ .of_discrete, lintegral_const_mul _ .of_discrete,
      lintegral_rowMass_eq, lintegral_rowMass_eq]
  have hroot : ∑ c, cellWeight *
      ((if rootFrame (setup seed pad c).pk then ENNReal.ofReal (4 / 2 ^ 128) else 0) *
        deferredRows a seed pad c (messageRow a seed pad c)) ≤
      ENNReal.ofReal (4 / 2 ^ 128) * q * (2 ^ 8)⁻¹ := by
    calc
      _ ≤ ∑ c, cellWeight * ((if rootFrame (setup seed pad c).pk then 1 else 0) *
          (ENNReal.ofReal (4 / 2 ^ 128) * q)) := Finset.sum_le_sum fun c _ => by
        refine mul_le_mul_right ?_ _
        split_ifs
        · rw [one_mul]
          exact mul_le_mul_right (le_self_add.trans (deferredRows_add_not_le a seed pad c cap _))
            _
        · simp
      _ = (∑ c, (Fintype.card Cells : ℝ≥0∞)⁻¹ *
          (if rootFrame (⟨seed, seed, (c, pad)⟩ : Setup).pk then 1 else 0)) *
            (ENNReal.ofReal (4 / 2 ^ 128) * q) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by rw [cellWeight, setup, mul_assoc]
      _ ≤ (2 ^ 8)⁻¹ * (ENNReal.ofReal (4 / 2 ^ 128) * q) := by
        gcongr
        exact sum_inv_card_mul_ite_rootFrame_le seed pad
      _ = _ := by ring
  have hother : ∑ c, cellWeight * (ENNReal.ofReal (averagedChargeCoefficient / 2 ^ 128) *
      deferredRows a seed pad c (fun p => ¬ messageRow a seed pad c p)) =
      ENNReal.ofReal (averagedChargeCoefficient / 2 ^ 128) * otherRowMass a seed pad := by
    rw [otherRowMass, tsum_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [hsum]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [hother]
  exact add_le_add le_rfl hroot

/-- **The tape average of `q` times the direct-call charge sum.** It is at most
`q ε averagedChargeCoefficient` times the averaged other-row mass plus `4 q² ε · 2⁻⁸`, written
`q ε a · q · 4 / (2⁸ a)`. -/
theorem lintegral_directChargeSum_le (seed : Digest) (pad : Padding) {q s : ℕ}
    (cap : ∀ pk, (a.main pk).Within q s) :
    let : MeasurableSpace (suffixes a → HashOutput) := ⊤
    ∫⁻ t, (q : ℝ≥0∞) * directChargeSum a seed pad (memo a t) ∂𝒟[$ᵗ (suffixes a → HashOutput)] ≤
      ENNReal.ofReal ((q : ℝ) * density * averagedChargeCoefficient) * otherRowMass a seed pad +
        ENNReal.ofReal ((q : ℝ) * density * averagedChargeCoefficient * q *
          (4 / (2 ^ 8 * averagedChargeCoefficient))) := by
  intro _
  have hJ := averagedChargeCoefficient_pos
  have he := density_nonneg
  rw [lintegral_const_mul _ .of_discrete]
  refine (mul_le_mul_right (lintegral_directChargeSum_unscaled_le a seed pad cap)
    (q : ℝ≥0∞)).trans_eq ?_
  have hk : ENNReal.ofReal ((q : ℝ) * density * averagedChargeCoefficient) =
      (q : ℝ≥0∞) * ENNReal.ofReal (averagedChargeCoefficient / 2 ^ 128) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    unfold density
    ring
  have hk₂ : ENNReal.ofReal ((q : ℝ) * density * averagedChargeCoefficient * q *
      (4 / (2 ^ 8 * averagedChargeCoefficient))) =
      (q : ℝ≥0∞) * (ENNReal.ofReal (4 / 2 ^ 128) * q * (2 ^ 8)⁻¹) := by
    rw [show (q : ℝ) * density * averagedChargeCoefficient * q *
        (4 / (2 ^ 8 * averagedChargeCoefficient)) =
        q * (4 / 2 ^ 128 * q * ((2 : ℝ) ^ 8)⁻¹) by unfold density; field_simp,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [hk, hk₂]
  simp only [mul_add, mul_assoc]

end SLHDSA.SHAKE128s.CanonicalOverlay.Serial
