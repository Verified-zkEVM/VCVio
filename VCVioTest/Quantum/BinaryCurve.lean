/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Foundations.BinaryCurve

/-!
# Exact curvature examples at a fixed total chord length

These values detect a missing angle doubling or a clamp applied at the wrong step.
-/

public section
open Quantum.BinaryCurve

example : curved 0 1 = 3 / 4 := by
  norm_num [curved, blockVersine, Function.iterate_succ_apply, clampedSinSq, clampedAngleStep,
    angleStep, min_def]
example : curved 1 (1 / 4) = 735 / 1024 := by
  norm_num [curved, blockVersine, Function.iterate_succ_apply, clampedSinSq, clampedAngleStep,
    angleStep, min_def]
example : curved 2 3 = 1 := by
  norm_num [curved, blockVersine, Function.iterate_succ_apply, clampedSinSq, clampedAngleStep,
    angleStep, min_def]
example : curved 12 0 = 0 := by
  have h : clampedAngleStep 0 = 0 := by norm_num [clampedAngleStep, angleStep, min_def]
  unfold curved
  rw [show blockVersine 0 = 0 by norm_num [blockVersine], Function.iterate_fixed h]
  norm_num [clampedSinSq, min_def]
