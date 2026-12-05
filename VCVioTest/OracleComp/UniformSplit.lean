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

/-- Decoding the prefix and suffix of a sampled vector recovers both independent draws. -/
example :
    (fun u : List.Vector Bool 3 => (u.toList, u.toList.take 2, u.toList.drop 2)) <$>
        ($ᵗ List.Vector Bool 3 : ProbComp _) =ᵈ
      (do let p ← $ᵗ List.Vector Bool 2; let s ← $ᵗ List.Vector Bool 1
          pure (p.toList ++ s.toList, p.toList, s.toList)) := by
  have h := EvalDistEq.map (SampleableType.evalDistEq_uniformSample_vector_append (α := Bool) 2 1)
    (fun u : List.Vector Bool 3 => (u.toList, u.toList.take 2, u.toList.drop 2))
  have decode (p : List.Vector Bool 2) (s : List.Vector Bool 1) :
      ((p ++ s).toList, (p ++ s).toList.take 2, (p ++ s).toList.drop 2) =
        (p.toList ++ s.toList, p.toList, s.toList) := by
    rw [show (p ++ s).toList = p.toList ++ s.toList from List.Vector.toList_append _ _]
    have hp : p.toList.length = 2 := by simp
    rw [List.take_left' hp, List.drop_left' hp]
  simpa only [map_bind, map_pure, decode] using h

/-- A decoder that keeps the byte recovers the high and low fields in order. -/
example :
    (fun u : BitVec 8 => (u, u.extractLsb' 3 5, u.extractLsb' 0 3)) <$>
        ($ᵗ BitVec 8 : ProbComp _) =ᵈ
      (do let hi ← $ᵗ BitVec 5; let lo ← $ᵗ BitVec 3; pure (hi ++ lo, hi, lo)) := by
  have h := EvalDistEq.map (SampleableType.evalDistEq_uniformSample_bitVec_append 5 3)
    (fun u : BitVec 8 => (u, u.extractLsb' 3 5, u.extractLsb' 0 3))
  simpa only [map_bind, map_pure, BitVec.extractLsb'_append_eq_left,
    BitVec.extractLsb'_append_eq_right] using h

/-- A fair coin choosing between `pure true` and `pure false` gives `true` with probability
`1 / 2`. -/
example : 𝒟[do let b ← ($ᵗ Bool); if b then (pure true : ProbComp Bool) else pure false] {true} =
    1 / 2 := by
  rw [ProbComp.evalDist_uniformBool_ite_apply _ _ (measurableSet_singleton true)]
  simp

end UniformSplitTest
