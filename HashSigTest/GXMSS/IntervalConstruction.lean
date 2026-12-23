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

The height-three interval `[2, 4]` has frontier nodes `(1, 0)`, `(0, 5)` and `(1, 3)`. The trace
instance records the hashes that contribute to each result. The tests evaluate the root, the
pruned root, the public root of `GXMSS.Interval.intervalKeys` and two authentication paths. They
check that recovery succeeds at an active epoch and fails at an inactive one. They also check that
`GXMSS.Interval.intervalKeygen` and `GXMSS.Interval.intervalScheme` compile.
-/

public section

namespace GXMSS.IntervalConstructionProbe

open GXMSS.IntervalMerkle

/-- The two active boundary epochs are two and four. -/
@[expose] def active : NonemptyInterval (Fin (2 ^ 3)) := ⟨(2, 4), by decide⟩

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

/-! ## The public root of `GXMSS.Interval.intervalKeys`

`GXMSS.Interval.intervalKeys` computes its public root with `prunedRoot`. These tests evaluate
that root with `decide`. They fail if `intervalKeys` stops reducing in the kernel, or if its value
changes together with `intervalKeys_eq`. With `w = 0` every chain has no step, so the starts are the
endpoints. -/

/-- The public root of `intervalKeys` on the interval `[2, 4]` is the mixed root `expectedRoot`. -/
theorem intervalKeys_root :
    (GXMSS.Interval.intervalKeys (ChainProbe.traceInstance 3 0) active () endpoints
      fillers).1.root = expectedRoot := by
  decide

/-! ## Compiled key generation

`GXMSS.Interval.intervalKeygen` and `GXMSS.Interval.intervalScheme` are computable. The two
examples below are compiled, so this file fails to build if either becomes `noncomputable`. The
five reductions of the complete-tree bound, which run `GXMSS.Interval.intervalScheme`, are
compiled in `HashSigTest.GXMSS.ExecutableReductions`. -/

example {PP T X H : Type} {h w v : ℕ} [SampleableType H]
    (hash : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h))) :
    ProbComp (GXMSS.PublicKey PP H × GXMSS.Interval.IntervalSecretKey PP H h v I) :=
  GXMSS.Interval.intervalKeygen hash I

example {PP T X H M R : Type} {h w v : ℕ} [SampleableType H] [SampleableType R]
    [DecidableEq H] (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)) (K : ℕ)
    (I : NonemptyInterval (Fin (2 ^ h))) :
    SyncSignatureAlg ProbComp M (GXMSS.PublicKey PP H) (GXMSS.Interval.IntervalSecretKey PP H h v I)
      (GXMSS.Signature R H h v) (Fin (2 ^ h)) :=
  GXMSS.Interval.intervalScheme hash enc K I

end GXMSS.IntervalConstructionProbe
