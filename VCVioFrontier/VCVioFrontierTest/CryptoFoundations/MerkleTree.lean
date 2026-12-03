/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVioFrontier.CryptoFoundations.MerkleTree.Extractor

/-!
# The scan behind the transcript extractor

Queries are a key and two child labels, with the key as address and the labels as children. The
scan of a leaf skeleton emits its root, the scan with an empty log leaves every child unknown, and a
logged query fills in the children of its vertex in order. A scan that swaps the children of a
vertex disagrees with `treeAt` on that log. The last example supplies the hypotheses of
`MerkleTreeExtractor.treeAt_isPPTOn` for this view.
-/

public section

namespace VCVioFrontierTest.MerkleScan

open BinaryTree Cslib.Probability MerkleTreeExtractor Turing.MultiTapeTM

/-- A query carries a key and the two child labels it hashes. -/
abbrev keyedView : QueryView (Bool × Bool × Bool) Bool Bool := ⟨Prod.fst, Prod.snd⟩

/-- The skeleton with one internal vertex, keyed by `true`. -/
abbrev oneVertex : Σ s, SkeletonInternalIndex s → Bool :=
  ⟨.internal .leaf .leaf, fun _ => true⟩

/-- One logged query at key `true` with children `false` and `true`, answered by `true`. -/
abbrev oneQuery : QueryLog (Bool × Bool × Bool) Bool := [⟨(true, false, true), true⟩]

-- A leaf skeleton emits the claimed root and empties the stack.
example (log : QueryLog (Bool × Bool × Bool) Bool) (root : Bool) :
    (SkeletonInternalIndex.sigmaFunEquivBinTree Bool ⟨.leaf, fun i => nomatch i⟩).preorder.foldl
      (treeAtStep keyedView log) ([some root], []) = ([], [.inl (some root)]) := rfl

example (log : QueryLog (Bool × Bool × Bool) Bool) (root : Bool) :
    (treeAt keyedView .leaf (fun i => nomatch i) log root).toBinTree = .leaf (some root) := rfl

-- With an empty log, both children of the root are unknown.
example : (SkeletonInternalIndex.sigmaFunEquivBinTree Bool oneVertex).preorder.foldl
    (treeAtStep keyedView []) ([some true], []) =
      ([], [.inl none, .inl none, .inr (some true)]) := by decide

example : (treeAt keyedView oneVertex.1 oneVertex.2 [] true).toBinTree =
    .node (some true) (.leaf none) (.leaf none) := rfl

-- A logged query fills in the children in order; the scan emits them in preorder.
example : (SkeletonInternalIndex.sigmaFunEquivBinTree Bool oneVertex).preorder.foldl
    (treeAtStep keyedView oneQuery) ([some true], []) =
      ([], [.inl (some true), .inl (some false), .inr (some true)]) := by decide

example : (treeAt keyedView oneVertex.1 oneVertex.2 oneQuery true).toBinTree =
    .node (some true) (.leaf (some false)) (.leaf (some true)) := rfl

/-- The scan step with the children of an internal vertex pushed in the wrong order. -/
@[expose] def swappedStep (view : QueryView (Bool × Bool × Bool) Bool Bool)
    (log : QueryLog (Bool × Bool × Bool) Bool) (state : ScanState Bool) :
    Unit ⊕ Bool → ScanState Bool
  | .inl () => treeAtStep view log state (.inl ())
  | .inr address =>
    let next := childLabels view log address (state.1.headD none)
    (next.2 :: next.1 :: state.1.tail, .inr (state.1.headD none) :: state.2)

-- The swapped scan does not satisfy the scan equation `treeAtScan_eq`.
example : ¬ ∀ (s : Skeleton) (addressKey : SkeletonInternalIndex s → Bool)
    (log : QueryLog (Bool × Bool × Bool) Bool) (root : Bool),
    (SkeletonInternalIndex.sigmaFunEquivBinTree Bool ⟨s, addressKey⟩).preorder.foldl
        (swappedStep keyedView log) ([some root], []) =
      ([], (treeAt keyedView s addressKey log root).toBinTree.preorder.reverse) := fun h => by
  have := h oneVertex.1 oneVertex.2 oneQuery true
  revert this
  decide

-- The hypotheses of the headline hold together: key and children are read off the query.
example : IsPPTOn (encExtractorInput (encPair encBool (encPair encBool encBool)) encBool encBool)
    (encLabelledSkeleton (encOption encBool))
    fun x => pure ⟨x.1.1, treeAt keyedView x.1.1 x.1.2 x.2.1 x.2.2⟩ :=
  treeAt_isPPTOn keyedView (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)

end VCVioFrontierTest.MerkleScan
