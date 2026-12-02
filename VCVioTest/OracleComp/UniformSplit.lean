/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Uniform split tests

These examples split a uniform vector at `2 + 1` and a uniform bit vector at `5 + 3`. They also
check that a fair coin between `pure true` and `pure false` gives `true` mass `1 / 2`.
-/

public section

namespace UniformSplitTest

/-- A uniform `Bool` vector of length `3` is a uniform prefix of length `2` and a uniform last
entry. -/
example : ($ᵗ (List.Vector Bool 3) : ProbComp _) =ᵈ
    (do let v ← $ᵗ (List.Vector Bool 2); let w ← $ᵗ (List.Vector Bool 1); pure (v ++ w)) :=
  SampleableType.evalDistEq_uniformSample_vector_append 2 1

/-- A uniform byte is a uniform high part of width `5` and a uniform low part of width `3`. -/
example : ($ᵗ BitVec 8 : ProbComp _) =ᵈ
    (do let x ← $ᵗ BitVec 5; let y ← $ᵗ BitVec 3; pure (x ++ y)) :=
  SampleableType.evalDistEq_uniformSample_bitVec_append 5 3

/-- A fair coin choosing between `pure true` and `pure false` gives `true` with probability
`1 / 2`. -/
example : 𝒟[do let b ← ($ᵗ Bool); if b then (pure true : ProbComp Bool) else pure false] {true} =
    1 / 2 := by
  rw [ProbComp.evalDist_uniformBool_ite_apply _ _ (measurableSet_singleton true)]
  simp

end UniformSplitTest
