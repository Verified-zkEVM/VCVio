/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.HiddenError

/-!
# Hidden-row and squared batch discrepancy regressions

The tests bound the incoming weight and the accumulated Kraus error
separately, without imposing a signing budget.

The tests fail if either bound requires a signing cap or charges the same batch twice.
-/

public section
open Quantum SLHDSA.SHAKE128s
open CanonicalOverlay CanonicalOverlay.Wire
open scoped ENNReal

variable {B : ℕ} {A : QReg} (a : PublicKey → Program B A) (initial : SubState A)

example (Q : ℕ) (work : ∀ pk, (a pk).IsQueryChargeBound points Q) :
    meanHidden a initial ≤ 1 / 2 ^ 128 * Q :=
  meanHidden_le a initial work

example (work : ∀ pk, (a pk).IsQueryChargeBound points 0) :
    meanHidden a initial = 0 := by
  simpa using meanHidden_le a initial work

example (work : ∀ pk, (a pk).IsQueryChargeBound points (2 ^ 64)) :
    meanBatchError a initial < 3253 / 10 ^ 22 := by
  refine (meanBatchError_le a initial work).trans_lt ?_
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

example (work : ∀ pk, (a pk).IsQueryChargeBound points (2 ^ 80)) :
    meanBatchError a initial < 2132 / 10 ^ 17 := by
  refine (meanBatchError_le a initial work).trans_lt ?_
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

example (work : ∀ pk, (a pk).IsQueryChargeBound points (2 ^ 64)) :
    meanProjection a initial < 10843 / 10 ^ 23 := by
  refine (meanProjection_le a initial work).trans_lt ?_
  refine (add_le_add (mul_le_mul_left projectionRate_le_sharp _) le_rfl).trans_lt ?_
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

example (work : ∀ pk, (a pk).IsQueryChargeBound points (2 ^ 80)) :
    meanProjection a initial < 71055 / 10 ^ 19 := by
  refine (meanProjection_le a initial work).trans_lt ?_
  refine (add_le_add (mul_le_mul_left projectionRate_le_sharp _) le_rfl).trans_lt ?_
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

example (work : ∀ pk, (a pk).IsQueryChargeBound points (2 ^ 64)) :
    2 ^ 40 * meanBatchError a initial < 357628 / 10 ^ 12 := by
  refine (mul_le_mul_right (meanBatchError_le a initial work) (2 ^ 40)).trans_lt ?_
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num
