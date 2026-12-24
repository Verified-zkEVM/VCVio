/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import VCVio.OracleComp.Constructions.SampleableType.ZMod

/-!
# Modular-reduction bias tests

The exact statistical distance of a uniform `Fin N` cast to `ZMod n`, at two small values: zero
when `n` divides `N`, and `1 / 2` for `N = 1` and `n = 2`.
-/

public section

namespace ModReductionTest

local instance : MeasurableSpace (ZMod 3) := ⊤
local instance : MeasurableSingletonClass (ZMod 3) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
local instance : MeasurableSpace (ZMod 2) := ⊤
local instance : MeasurableSingletonClass (ZMod 2) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- Reducing a uniform `Fin 6` modulo `3` gives the uniform distribution on `ZMod 3`. -/
example : measureETVDist ((fun x : Fin 6 => (x.val : ZMod 3)) <$> ($ᵗ Fin 6)) ($ᵗ ZMod 3) = 0 := by
  rw [SampleableType.measureETVDist_natCast_uniformSample_zmod]
  norm_num

/-- Casting the single element of `Fin 1` to `ZMod 2` is at statistical distance `1 / 2` from
uniform. -/
example : measureETVDist ((fun x : Fin 1 => (x.val : ZMod 2)) <$> ($ᵗ Fin 1)) ($ᵗ ZMod 2) =
    1 / 2 := by
  rw [SampleableType.measureETVDist_natCast_uniformSample_zmod]
  norm_num

end ModReductionTest
