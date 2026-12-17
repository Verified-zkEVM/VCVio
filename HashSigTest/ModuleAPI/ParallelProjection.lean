/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ProjectionMean

/-!
# Parallel projection cost regressions

At a fixed setup the signing experiment retains both release statistics. With zero signing
requests the numerical certificate bounds projection loss directly. The mean
certificates allow arbitrary adaptive signing at both work budgets.

Adding the two projection rates instead of taking their maximum exceeds both numerical limits.
-/

public section
open Quantum SLHDSA.SHAKE128s
open CanonicalOverlay CanonicalOverlay.Wire
open scoped ENNReal

variable {B : ℕ} {A : QReg} (setup : Setup)
    (sep : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (p : Program B A) (initial : SubState A)

include sep in
example (work : p.IsQueryChargeBound points (2 ^ 64)) :
    exits setup p initial .projection + releases setup p initial .weight ≤
      10843 / 10 ^ 23 + releases setup p initial .charge := by
  refine (exits_projection_le setup sep p initial work).trans (add_le_add ?_ le_rfl)
  refine (mul_le_mul_left projectionRate_le_sharp _).trans ?_
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  norm_num

include sep in
example (work : p.IsQueryChargeBound points (2 ^ 80))
    (sign : p.IsQueryChargeBound requests 0) :
    exits setup p initial .projection < 71055 / 10 ^ 19 := by
  refine (exits_projection_le_of_no_requests setup sep p initial work sign).trans_lt ?_
  refine (mul_le_mul_left projectionRate_le_sharp _).trans_lt ?_
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  norm_num

example (a : PublicKey → Program B A) (Q : ℕ)
    (work : ∀ pk, (a pk).IsQueryChargeBound points Q) :
    meanProjection a initial ≤ (2000000000000000001 : ℝ≥0∞) / 10^18 / 2^128 * Q + 1 / 2^165 :=
  (meanProjection_le a initial work).trans
    (add_le_add (mul_le_mul_left projectionRate_le_sharp _) le_rfl)

example (a : PublicKey → Program B A) (work : ∀ pk, (a pk).IsQueryChargeBound points (2 ^ 64)) :
    meanProjection a initial < 10843 / 10 ^ 23 :=
  meanProjection_work64 a initial work

example (a : PublicKey → Program B A) (work : ∀ pk, (a pk).IsQueryChargeBound points (2 ^ 80)) :
    meanProjection a initial < 71055 / 10 ^ 19 :=
  meanProjection_work80 a initial work
