/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers, Devon Tuma
-/

module
public import HashSig.GXMSS.Interval.Filler.Sampling

/-!
# Filler families on small intervals

Counts of the two frontier families at height three, the cases where their total meets and misses
the inactive-epoch bound, and which table the assembled fillers read at each node.
-/

public section

namespace HashSigTest.GXMSS.IntervalFillerTables

open _root_.GXMSS _root_.GXMSS.Interval.Filler _root_.GXMSS.IntervalMerkle

/-- Epochs 3 and 4 of 8: the frontier is the leaves 2 and 5 and the pairs over 0–1 and 6–7. -/
def interior34 : Interval 3 := ⟨3, 4, by decide⟩

/-- Epoch 3 of 8: the frontier is the leaf 2, the pair over 0–1 and the node over 4–7. -/
def singleton3 : Interval 3 := ⟨3, 3, by decide⟩

/-- Epochs 1 to 6 of 8: the frontier is the two leaves 0 and 7. -/
def interior16 : Interval 3 := ⟨1, 6, by decide⟩

/-- Epochs 0 to 3 of 8: the frontier is the single node over 4–7. -/
def leftHalf : Interval 3 := ⟨0, 3, by decide⟩

example : targetCapacity .endpointVector interior34 = 2 := by decide
example : targetCapacity .childPair interior34 = 2 := by decide
example : targetCapacity .endpointVector singleton3 = 1 := by decide
example : targetCapacity .childPair singleton3 = 2 := by decide

/-- With only leaves on the frontier, the two families meet the inactive-epoch bound. -/
example :
    targetCapacity .endpointVector interior16 + targetCapacity .childPair interior16 =
      2 ^ 3 - interior16.length := by decide

/-- One node covering four inactive epochs: the total is strictly below the bound. -/
example :
    targetCapacity .endpointVector leftHalf + targetCapacity .childPair leftHalf <
      2 ^ 3 - leftHalf.length := by decide

/-- The left half has no leaf on its frontier. -/
example : targetCapacity .endpointVector leftHalf = 0 := by decide

/-- Assembled from a leaf table and a pair table, the fillers read the leaf table exactly at
height zero. -/
example : ∀ node : Subtree.FrontierNode interior34,
    assemble .endpointVector interior34 (fun _ => true) (fun _ => false) node =
      decide (node.val.1.val = 0) := by decide

/-- With the child-pair family selected, the roles of the two tables swap. -/
example : ∀ node : Subtree.FrontierNode interior34,
    assemble .childPair interior34 (fun _ => true) (fun _ => false) node =
      decide (0 < node.val.1.val) := by decide

/-- A program run on the fillers has the same distribution when they are assembled from two
independent family tables as when they come from `sampleFillers`. -/
example (f : Family) (next : Fillers interior34 Bool → ProbComp Bool) :
    𝒟[(do
      let selected ← (sampleTable f interior34 : ProbComp (Target f interior34 → Bool))
      let other ← sampleTable f.other interior34
      pure (assemble f interior34 selected other)) >>= next] =
      𝒟[sampleFillers interior34 Bool >>= next] := by
  rw [evalDist_bind_of_discrete, evalDist_assemble_sampleTable, ← evalDist_bind_of_discrete]

end HashSigTest.GXMSS.IntervalFillerTables
