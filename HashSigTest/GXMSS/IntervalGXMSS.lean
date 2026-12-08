/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Interval.Merkle.Basic

/-!
# Frontier nodes of small intervals

For the height-three intervals `[2, 5]`, `[1, 6]`, `[3, 3]` and `[2, 4]` the examples decide which
epochs are active, which addresses are frontier nodes, and the height `frontierLevel` of the
frontier node above an epoch. An address past the last leaf is disjoint from the interval but is
not a frontier node, and neither is the root.
-/

public section

namespace GXMSS.IntervalGXMSSProbe

open GXMSS.IntervalMerkle

/-- A height-three interval used by the examples below. -/
def interval25 : Interval 3 := ⟨2, 5, by decide⟩

/-- A height-three interval used by the examples below. -/
def interval16 : Interval 3 := ⟨1, 6, by decide⟩

/-- A height-three interval used by the examples below. -/
def singleton3 : Interval 3 := ⟨3, 3, by decide⟩

example :
    Epoch.IsActive interval25 2 := by decide
example :
    Epoch.IsActive interval25 5 := by decide
example :
    ¬ Epoch.IsActive interval25 1 := by decide
example :
    Subtree.DisjointFromInterval interval25 0 8 := by decide
example :
    ¬ Subtree.IsInactiveFrontier interval25 0 8 := by decide
example :
    ¬ Subtree.IsInactiveFrontier interval25 3 0 := by decide
example :
    Subtree.IsInactiveFrontier interval25 1 0 := by decide
example :
    Subtree.IsInactiveFrontier interval25 1 3 := by decide
example :
    frontierLevel interval25 (0 : Fin 8) = 1 := by decide
example :
    frontierLevel interval25 (7 : Fin 8) = 1 := by decide
example :
    Subtree.IsInactiveFrontier interval16 0 0 := by decide
example :
    Subtree.IsInactiveFrontier interval16 0 7 := by decide
example :
    Subtree.IsInactiveFrontier singleton3 1 0 := by decide
example :
    Subtree.IsInactiveFrontier singleton3 0 2 := by decide
example :
    Subtree.IsInactiveFrontier singleton3 2 1 := by decide
example :
    frontierLevel singleton3 (2 : Fin 8) = 0 := by decide
example :
    frontierLevel singleton3 (0 : Fin 8) = 1 := by decide

/-- A height-three interval used by the examples below. -/
def interval24 : Interval 3 := ⟨2, 4, by decide⟩

example :
    Epoch.IsActive interval24 2 ∧ Epoch.IsActive interval24 4 := by decide
example :
    ¬ Epoch.IsActive interval24 1 ∧ ¬ Epoch.IsActive interval24 5 := by decide
example :
    Subtree.IsInactiveFrontier interval24 1 0 := by decide
example :
    Subtree.IsInactiveFrontier interval24 0 5 := by decide
example :
    Subtree.IsInactiveFrontier interval24 1 3 := by decide
example :
    ¬ Subtree.IsInactiveFrontier interval24 0 0 := by decide
example :
    ¬ Subtree.IsInactiveFrontier interval24 2 0 := by decide
example :
    frontierLevel interval24 (0 : Fin 8) = 1 := by decide
example :
    frontierLevel interval24 (5 : Fin 8) = 0 := by decide
example :
    frontierLevel interval24 (6 : Fin 8) = 1 := by decide

/-- At an active epoch no ancestor is disjoint from the interval and `frontierLevel` is `0`. -/
example :
    frontierLevel interval24 (3 : Fin 8) = 0 := by decide

/-! ## Subtrees inside a disjoint subtree -/

/-- The pair over leaves zero and one is disjoint from `[3, 3]`, so leaf one inside it is too. -/
example : Subtree.DisjointFromInterval singleton3 0 1 :=
  (show Subtree.DisjointFromInterval singleton3 1 0 by decide).of_contained
    (level := 0) (index := 1) (by decide) (by decide)

/-- Leaf three lies past the pair over leaves zero and one, which is disjoint from `[3, 3]`, and it
is not disjoint: the upper containment bound fails. -/
example : Subtree.DisjointFromInterval singleton3 1 0 ∧
    ¬ Subtree.DisjointFromInterval singleton3 0 3 ∧ ¬ (3 + 1) * 2 ^ 0 ≤ (0 + 1) * 2 ^ 1 := by
  decide

end GXMSS.IntervalGXMSSProbe
