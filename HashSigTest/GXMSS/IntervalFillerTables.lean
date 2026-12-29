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

namespace GXMSS.IntervalFillerTablesTest

open GXMSS.Interval.Filler GXMSS.IntervalMerkle

/-- Epochs 3 and 4 of 8: the frontier is the leaves 2 and 5 and the pairs over 0–1 and 6–7. -/
def interior34 : NonemptyInterval (Fin (2 ^ 3)) := ⟨(3, 4), by decide⟩

/-- Epoch 3 of 8: the frontier is the leaf 2, the pair over 0–1 and the node over 4–7. -/
def singleton3 : NonemptyInterval (Fin (2 ^ 3)) := ⟨(3, 3), by decide⟩

/-- Epochs 1 to 6 of 8: the frontier is the two leaves 0 and 7. -/
def interior16 : NonemptyInterval (Fin (2 ^ 3)) := ⟨(1, 6), by decide⟩

/-- Epochs 0 to 3 of 8: the frontier is the single node over 4–7. -/
def leftHalf : NonemptyInterval (Fin (2 ^ 3)) := ⟨(0, 3), by decide⟩

/-- Epoch 7 of 8, at the right edge: the frontier is the leaf 6, the pair over 4–5 and the node
over 0–3. -/
def lastEpoch : NonemptyInterval (Fin (2 ^ 3)) := ⟨(7, 7), by decide⟩

example : targetCapacity .endpointVector interior34 = 2 := by decide
example : targetCapacity .childPair interior34 = 2 := by decide
example : targetCapacity .endpointVector singleton3 = 1 := by decide
example : targetCapacity .childPair singleton3 = 2 := by decide
example : targetCapacity .endpointVector lastEpoch = 1 := by decide
example : targetCapacity .childPair lastEpoch = 2 := by decide

/-- With only leaves on the frontier, the two families meet the inactive-epoch bound. -/
example : targetCapacity .endpointVector interior16 = 2 := by decide
example : targetCapacity .childPair interior16 = 0 := by decide
example : 2 ^ 3 - activeEpochCount interior16 = 2 := by decide

/-- One node covering four inactive epochs: the total is strictly below the bound of four. -/
example : targetCapacity .endpointVector leftHalf = 0 := by decide
example : targetCapacity .childPair leftHalf = 1 := by decide
example : 2 ^ 3 - activeEpochCount leftHalf = 4 := by decide

/-- The tree of height zero has one epoch and no target. -/
example : targetCapacity .endpointVector (⊤ : NonemptyInterval (Fin (2 ^ 0))) = 0 := by decide
example : targetCapacity .childPair (⊤ : NonemptyInterval (Fin (2 ^ 0))) = 0 := by decide

/-- `simp` finds no target on the full interval of height three; this fails if
`targetCapacity_full` stops matching after `simp` normalises the `2 ^ 3` in the type of `⊤`. -/
example (f : Family) : targetCapacity f (⊤ : NonemptyInterval (Fin (2 ^ 3))) = 0 := by simp

/-- Assembled from tables that record the address they are read at, the fillers hold each node's
own address, tagged by the table it came from: the leaf table exactly at height zero. -/
example : ∀ node : Subtree.FrontierNode interior34,
    assemble .endpointVector interior34 (fun n => (true, address n)) (fun n => (false, address n))
      node = (decide (node.val.1.val = 0), node.val) := by decide

/-- With the child-pair family selected, the roles of the two tables swap. -/
example : ∀ node : Subtree.FrontierNode interior34,
    assemble .childPair interior34 (fun n => (true, address n)) (fun n => (false, address n))
      node = (decide (0 < node.val.1.val), node.val) := by decide

/-- The sampling law in the form the filler reductions use it: under a continuation. -/
example (f : Family) (next : Fillers interior34 Bool → ProbComp Bool) :
    𝒟[(do
      let selected ← (sampleTable f interior34 : ProbComp (Target f interior34 → Bool))
      let other ← sampleTable f.other interior34
      pure (assemble f interior34 selected other)) >>= next] =
      𝒟[sampleFillers interior34 Bool >>= next] := by
  rw [evalDist_bind_of_discrete, evalDist_assemble_sampleTable, ← evalDist_bind_of_discrete]

end GXMSS.IntervalFillerTablesTest
