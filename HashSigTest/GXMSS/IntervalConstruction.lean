/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Interval.Scheme
public import HashSig.GXMSS.Interval.Merkle.Pruned
public import HashSigTest.GXMSS.Chain

/-!
# Interval Merkle tree examples

The height-three interval `[2, 4]` has frontier nodes `(1, 0)`, `(0, 5)` and `(1, 3)`. On the trace
instance, which records every hash call, the tests evaluate the root, the pruned root and two
authentication paths, and check that recovery succeeds at an active epoch and fails at an inactive
one. They also evaluate the public root of `GXMSS.Interval.keys` on this interval.
-/

public section

namespace GXMSS.IntervalConstructionProbe

open GXMSS.IntervalMerkle

/-- The two active boundary epochs are two and four. -/
@[expose] def active : Interval 3 := ⟨2, 4, by decide⟩

/-- Distinct endpoint tags keep active leaves observable. -/
@[expose] def endpoints : Fin 8 → Fin 1 → List ℕ := fun ep _ => [90 + ep.val]

/-- Each stored frontier digest records its own level and index. -/
@[expose] def fillers : Fillers active (List ℕ) :=
  fun node => [9000 + 100 * node.val.1.val + node.val.2.val]

/-- The expected root retains the left/right order and the three maximal inactive roots. -/
@[expose] def expectedRoot : List ℕ :=
  [9100, 92, 2000, 0, 2, 93, 2000, 0, 3, 3000, 1, 1, 3000, 2, 0,
    94, 2000, 0, 4, 9005, 3000, 1, 2, 9103, 3000, 2, 1, 3000, 3, 0]

/-- The mixed engine root has the independently enumerated retained subtree values. -/
theorem mixed_root :
    root (ChainProbe.traceInstance 3 3) active () endpoints fillers = expectedRoot := by decide

/-- Direct pruning gives exactly the same concrete root. -/
theorem pruned_root :
    prunedRoot (ChainProbe.traceInstance 3 3) active () endpoints fillers 3 0 = expectedRoot := by
  decide

/-- At active epoch two, the lower sibling is active and the next sibling is a filler. -/
theorem path_two :
    authPath (ChainProbe.traceInstance 3 3) active () endpoints fillers 2 =
      ![[93, 2000, 0, 3], [9100],
        [94, 2000, 0, 4, 9005, 3000, 1, 2, 9103, 3000, 2, 1]] := by decide

/-- At active epoch four, both lower sibling subtrees terminate at stored fillers. -/
theorem path_four :
    authPath (ChainProbe.traceInstance 3 3) active () endpoints fillers 4 =
      ![[9005], [9103],
        [9100, 92, 2000, 0, 2, 93, 2000, 0, 3, 3000, 1, 1, 3000, 2, 0]] := by decide

/-- The active path reconstructs the concrete mixed root under ordinary verification hashing. -/
theorem active_recovery :
    (ChainProbe.traceInstance 3 3).recoverRoot () 2 (endpoints 2)
      (authPath (ChainProbe.traceInstance 3 3) active () endpoints fillers 2) = expectedRoot := by
  rw [recoverRoot_authPath_isActive _ active _ endpoints fillers 2 (by decide)]
  exact mixed_root

/-- At the inactive epoch five the leaf sits under a filler, so the path through the tree with
fillers does not lead `recoverRoot` back to the root. -/
theorem inactive_no_recovery :
    (ChainProbe.traceInstance 3 3).recoverRoot () 5 (endpoints 5)
      (authPath (ChainProbe.traceInstance 3 3) active () endpoints fillers 5) ≠ expectedRoot := by
  decide

/-! ## The public root of `GXMSS.Interval.keys`

`GXMSS.Interval.keys` computes its public root with `prunedRoot`. These tests evaluate that root
with `decide`. They fail if `keys` stops reducing in the kernel, or if its value changes together
with `keys_eq`. With `w = 0` every chain has no step, so the starts are the endpoints. -/

/-- The public root of `keys` on the interval `[2, 4]` is the mixed root `expectedRoot`. -/
theorem keys_root :
    (GXMSS.Interval.keys (ChainProbe.traceInstance 3 0) active () endpoints fillers).1.root =
      expectedRoot := by
  decide

end GXMSS.IntervalConstructionProbe
