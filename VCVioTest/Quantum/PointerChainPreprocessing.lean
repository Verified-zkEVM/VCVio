/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.Schemes.PointerChainPuzzle.QuantumCoupling.Preprocessing
import VCVio.Schemes.PointerChainPuzzle.QuantumDeadline
import VCVio.Schemes.PointerChainPuzzle.LeanSealDelay
public import VCVioTest.Quantum.PointerChainCoupling

/-!
# Exact pointer-chain security with live preprocessing

The retained-answer adversary queries one fixed raw address before publication and returns its
actual answer without online calls. Its phase budget instantiates the exact scheme's security
result. A malformed empty input never lies on an honestly programmed path, so its raw response
is preserved without charging a collision or incidence error.
-/

public section

open Quantum Quantum.TimeLockPuzzle PointerChainPuzzle PointerChainPuzzle.LeanSeal OracleComp
open scoped ENNReal

namespace VCVioTest.PointerChainPreprocessing

/-- One preprocessing point in one round, followed by no online oracle calls. -/
@[expose]
def retainedBudget : DelayBudget := ⟨1, 1, 0, 0, 0⟩

/-- The budget counts the actual preprocessing query while the online phase uses retained data. -/
theorem retained_budget (ρ : SubState Unit) :
    (PointerChainCoupling.adversary ρ).IsQueryBound retainedBudget := by
  have hc : IsOnlineQueryBound PointerChainCoupling.readStart (1, 1) :=
    isOnlineQueryBound_queryPoint PointerChainCoupling.address
  refine ⟨hc.isTotalQueryBound_toQuantumBatch, hc.isPointBound_toQuantumBatch, ?_⟩
  intro M state puzzle
  rcases state with ⟨h, word⟩
  subst M
  simp [retainedBudget]

/-- The full three-phase security theorem applies to oracle-dependent retained advice. The
fresh challenge is averaged after preprocessing; no claim of pointwise failure is needed. -/
example (ρ : SubState Unit) :
    qromDelayAdvantage
      (quantumWindowScheme (n := 1) (B := 83) (by decide : hashInputBound 1 ≤ 83) 0)
      (PointerChainCoupling.adversary ρ) ≤ min 1 (rankDelayBound 1 1 0 0 0 1 1) := by
  exact qromDelaySecure_quantumWindowScheme (b := 1) (n := 1) (m := 0) (B := 83)
    (by decide : 1 ≤ 32)
    (by decide : 1 < 2 ^ 32) (by decide : hashInputBound 1 ≤ 83)
    retainedBudget (by decide) (PointerChainCoupling.adversary ρ) (retained_budget ρ)

/-- The concrete 24-byte-link, sixteen-chain encoding fits an 86-byte raw window for every
step count. Both online budget constraints contribute to the public security certificate. -/
example (m : ℕ) (budget : DelayBudget) (hkey : budget.onlineRounds < keyRound 16 m) :
    QROMDelaySecure
      (quantumWindowScheme (b := 24) (n := 16) (B := 86) (by decide) m) budget
      (min 1 (rankDelayBound 24 16 m budget.onlineRounds
        (min budget.onlineWidth budget.onlinePoints)
        budget.preprocessingRounds budget.preprocessingPoints)) := by
  exact qromDelaySecure_quantumWindowScheme_min_width_points (by decide) (by norm_num)
    (by decide) budget hkey

/-- Zero online points force effective width zero even when both the round and hardware-width
ceilings are positive. The certificate keeps the same syntactic adversary budget. -/
example (m r k : ℕ) (hkey : r < keyRound 16 m) :
    QROMDelaySecure
      (quantumWindowScheme (b := 24) (n := 16) (B := 86) (by decide) m)
      ⟨0, 0, r, 0, k⟩ (min 1 (rankDelayBound 24 16 m r 0 0 0)) := by
  simpa using qromDelaySecure_quantumWindowScheme_min_width_points (b := 24) (n := 16)
    (m := m) (B := 86) (by decide) (by norm_num) (by decide) ⟨0, 0, r, 0, k⟩ hkey

private theorem sixRoundBound_lt : rankDelayBound 24 2 1 6 2 0 0 < (2 : ℝ≥0∞)⁻¹ ^ 180 := by
  have root_le (x y : ℝ≥0∞) (h : x ≤ y ^ 2) : x ^ (2⁻¹ : ℝ) ≤ y :=
    (ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2)).2
      (by simpa only [ENNReal.rpow_two] using h)
  rw [rankDelayBound, rankRecoveryBound]
  simp only [Nat.cast_zero, zero_mul, ENNReal.zero_rpow_of_pos (by norm_num : 0 < (2⁻¹ : ℝ)),
    mul_zero, add_zero]
  rw [← ENNReal.rpow_two (_ ^ (2⁻¹ : ℝ)), ← ENNReal.rpow_mul]
  norm_num only [inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  have hguess : (Fintype.card (Bytes 32) : ℝ≥0∞)⁻¹ ^ (2⁻¹ : ℝ) ≤ (2 : ℝ≥0∞)⁻¹ ^ 96 := by
    apply root_le
    rw [card_bytes]
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_pow, ENNReal.toReal_inv]
  have hhit : (4 * (2 : ℝ≥0∞) * hitBound 2 1 (Bytes 32) (Bytes 24)) ^ (2⁻¹ : ℝ) ≤
      3 * (2 : ℝ≥0∞)⁻¹ ^ 96 := by
    apply root_le
    simp only [hitBound, solvePoints, card_bytes, ite_eq_left (le_refl 2)]
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    simp (disch := finiteness) only [ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.toReal_div,
      ENNReal.toReal_pow, ENNReal.toReal_inv]
    norm_num
  calc
    _ ≤ (solvePoints 2 1 : ℝ≥0∞) ^ 2 / Fintype.card (Bytes 32) +
        ((2 : ℝ≥0∞)⁻¹ ^ 96 + 6 * (3 * 2⁻¹ ^ 96)) ^ 2 := by
      gcongr
      · simpa using hguess
      · convert hhit using 1
        norm_num
    _ < _ := by
      rw [card_bytes]
      apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
      simp (disch := finiteness) only [ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.toReal_div,
        ENNReal.toReal_pow, ENNReal.toReal_inv]
      norm_num [solvePoints]

/-- With the same two chains, step count, width and point budget as at the key round,
every adversary that stops one round earlier has success below two to the negative 180. -/
example (adv : WindowAdversary 24 2 86) (cap : adv.IsQueryBound ⟨0, 0, 6, 8, 2⟩) :
    qromDelayAdvantage (quantumWindowScheme (b := 24) (n := 2) (B := 86) (by decide) 1) adv <
      (2 : ℝ≥0∞)⁻¹ ^ 180 := by
  have h := qromDelaySecure_quantumWindowScheme (b := 24) (n := 2) (m := 1) (B := 86)
    (by decide) (by decide) (by decide) ⟨0, 0, 6, 8, 2⟩ (by decide) adv cap
  exact (h.trans (min_le_right _ _)).trans_lt sixRoundBound_lt

/-- With two chains and one step, seven rounds and eight points suffice for certain recovery.
This budget allows the paired accumulator/mask read and omits the commitment check. -/
example {ε : ℝ≥0∞} (hε : ε < 1) :
    ¬ QROMDelaySecure (quantumWindowScheme (b := 24) (n := 2) (B := 86) (by decide) 1)
      ⟨0, 0, 7, 8, 2⟩ ε := by
  intro secure
  have h := secure _ (isQueryBound_keyRoundAdversary (b := 24) (n := 2) (B := 86) (by decide) 1)
  rw [qromDelayAdvantage_keyRoundAdversary] at h
  exact hε.not_ge h

/-- A raw input in the byte window that has no honest typed interpretation. -/
@[expose]
def emptyInput : ByteArray.Bounded 83 := ⟨ByteArray.empty, by decide⟩

private theorem emptyInput_ne_hashInputWindow (t : TypedPoint 1 1) :
    emptyInput ≠ hashInputWindow (by decide : hashInputBound 1 ≤ 83) t := by
  intro h
  have hs := congrArg (fun d : ByteArray.Bounded 83 ↦ d.toByteArray.size) h
  have hmin : 52 ≤ (hashInput t).size := by
    rw [size_hashInput]
    cases t <;> norm_num
  change 0 = (hashInput t).size at hs
  omega

/-- Even with arbitrary programmed words, a malformed raw cell retains its base response. -/
example (salt : Bytes 16) (x : Bytes 1)
    (H : ByteArray.Bounded 83 → Bytes 32) (W : PathValue 1 0 → Bytes 32) :
    programPath (by decide : 1 ≤ 32) (by decide : hashInputBound 1 ≤ 83)
      salt x Fin.elim0 H W emptyInput = H emptyInput := by
  apply programPath_apply_of_avoids
  intro v hv
  exact emptyInput_ne_hashInputWindow _ hv.symm

/-- Off-image preprocessing queries have zero path incidence, before or after conditioning
on any fixed salt and public link. -/
example (salt : Bytes 16) (x : Bytes 1) :
    Pr{let W ← $ᵗ (PathValue 1 0 → Bytes 32)}[
      ∃ v, emptyInput = rawPathInput (by decide : 1 ≤ 32)
        (by decide : hashInputBound 1 ≤ 83) salt x Fin.elim0 v W] = 0 := by
  exact prEvent_eq_zero_of_forall_not _ _ fun W ⟨v, hv⟩ ↦
    emptyInput_ne_hashInputWindow _ hv

end VCVioTest.PointerChainPreprocessing
