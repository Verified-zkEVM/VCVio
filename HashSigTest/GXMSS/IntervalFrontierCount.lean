/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Interval.FrontierCount

/-!
# Frontier node counts

Counts of frontier nodes for small intervals, including intervals that touch either end of the
tree, and one where `frontier_card_le_inactive` holds with equality.
-/

public section

namespace GXMSS.IntervalFrontierCountProbe

open GXMSS.IntervalMerkle

/-- The height-zero full interval contains its single epoch. -/
theorem full_zero_length : (Interval.full 0).length = 1 := by decide

/-- The height-zero full interval needs no inactive filler. -/
theorem full_zero_frontier_card :
    Fintype.card (Subtree.FrontierNode (Interval.full 0)) = 0 := by decide

/-- The height-three interior interval [3,4] has four maximal inactive roots. -/
theorem interior34_frontier_card : Fintype.card (Subtree.FrontierNode
    (⟨3, 4, of_decide_eq_true rfl⟩ : Interval 3)) = 4 := by decide

/-- The height-three singleton interval [3,3] has three maximal inactive roots. -/
theorem singleton3_frontier_card : Fintype.card (Subtree.FrontierNode
    (⟨3, 3, of_decide_eq_true rfl⟩ : Interval 3)) = 3 := by decide

/-- The inclusive height-three range [2,4] has maximal inactive roots (1,0), (0,5), (1,3). -/
theorem interior24_frontier_card : Fintype.card (Subtree.FrontierNode
    (⟨2, 4, by decide⟩ : Interval 3)) = 3 := by decide

/-- The left half `[0, 3]` has the single frontier node `(2, 1)`. -/
theorem left_half_frontier_card : Fintype.card (Subtree.FrontierNode
    (⟨0, 3, by decide⟩ : Interval 3)) = 1 := by decide

/-- The last epoch alone, `[7, 7]`, has one frontier node at each height. -/
theorem last_epoch_frontier_card : Fintype.card (Subtree.FrontierNode
    (⟨7, 7, by decide⟩ : Interval 3)) = 3 := by decide

/-- For `[1, 6]` the two inactive epochs are the two frontier nodes, so
`frontier_card_le_inactive` holds with equality. -/
theorem interior16_frontier_card_eq :
    Fintype.card (Subtree.FrontierNode (⟨1, 6, by decide⟩ : Interval 3)) =
      2 ^ 3 - (⟨1, 6, by decide⟩ : Interval 3).length := by decide

end GXMSS.IntervalFrontierCountProbe
