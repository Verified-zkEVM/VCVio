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
scan runs with inspections answered by the actual comparisons (`treeAtImpl`). The scan of a leaf
skeleton emits its root, the scan with an empty log leaves every child unknown, and a logged query
fills in the children of its vertex in order.

The encoded input of the extractor is linear in the vertices of the skeleton and in the bits of its
keys, of the log and of the root. The polynomial of `MerkleTreeExtractor.treeAt_isPPTOn` is
therefore a polynomial in the size of the tree and the log. The bound fails if the skeleton's
encoding is padded by its shape, for example by `2 ^ leafCount` unary bits. The last example
supplies the hypotheses of `MerkleTreeExtractor.treeAt_isPPTOn` for this view.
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
    evalWithAnswerFn treeAtImpl
      (List.foldlM (treeAtStepProg keyedView log) ([some root], [])
        (SkeletonInternalIndex.sigmaFunEquivBinTree Bool
          ⟨.leaf, fun i => nomatch i⟩).preorder) =
      ([], [.inl (some root)]) := rfl

example (log : QueryLog (Bool × Bool × Bool) Bool) (root : Bool) :
    (treeAt keyedView .leaf (fun i => nomatch i) log root).toBinTree = .leaf (some root) := rfl

-- With an empty log, both children of the root are unknown.
example : evalWithAnswerFn treeAtImpl
    ((SkeletonInternalIndex.sigmaFunEquivBinTree Bool oneVertex).preorder.foldlM
      (treeAtStepProg keyedView []) ([some true], [])) =
      ([], [.inl none, .inl none, .inr (some true)]) := by decide

example : (treeAt keyedView oneVertex.1 oneVertex.2 [] true).toBinTree =
    .node (some true) (.leaf none) (.leaf none) := rfl

-- A logged query fills in the children in order; the scan emits them in preorder.
example : evalWithAnswerFn treeAtImpl
    ((SkeletonInternalIndex.sigmaFunEquivBinTree Bool oneVertex).preorder.foldlM
      (treeAtStepProg keyedView oneQuery) ([some true], [])) =
      ([], [.inl (some true), .inl (some false), .inr (some true)]) := by decide

example : (treeAt keyedView oneVertex.1 oneVertex.2 oneQuery true).toBinTree =
    .node (some true) (.leaf (some false)) (.leaf (some true)) := rfl

-- The encoded input costs at most a constant per vertex, per logged entry and overall, and a
-- constant multiple of the bits of each key, query, answer and the root.
example {Query Address Y : Type} (eQ : Query ↪ List Bool) (eA : Address ↪ List Bool)
    (eY : Y ↪ List Bool) (x : ExtractorInput Query Address Y) :
    (encExtractorInput eQ eA eY x).length ≤
      8 * (((SkeletonInternalIndex.sigmaFunEquivBinTree Address x.1).preorder.map
          fun v => 1 + v.elim (fun _ => 0) fun a => (eA a).length).sum +
        (x.2.1.map fun e => 1 + (eQ e.1).length + (eY e.2).length).sum + (eY x.2.2).length +
          1) := by
  obtain ⟨keyed, log, root⟩ := x
  have hkeyed : (encKeyedSkeleton eA keyed).length ≤
      3 * ((SkeletonInternalIndex.sigmaFunEquivBinTree Address keyed).preorder.map
        fun v => 1 + v.elim (fun _ => 0) fun a => (eA a).length).sum := by
    rw [encKeyedSkeleton, encOfEquiv_apply, encBinTree_length, encBinTree_tokens_eq_preorder,
      ← List.sum_map_mul_left]
    refine List.sum_le_sum fun v _ => ?_
    rcases v with _ | a <;>
      simp only [length_encSum, Sum.elim_inl, Sum.elim_inr, encUnit_apply, List.length_nil] <;>
      omega
  have hlog : (encQueryLog eQ eY log).length ≤
      4 * (log.map fun e => 1 + (eQ e.1).length + (eY e.2).length).sum := by
    rw [encQueryLog, length_encList, ← List.sum_map_mul_left]
    refine List.sum_le_sum fun e _ => ?_
    rw [length_encSigma]
    omega
  simp only [encExtractorInput, length_encPair]
  omega

-- The hypotheses of the headline hold together: key and children are read off the query.
example : IsPPTOn (encExtractorInput (encPair encBool (encPair encBool encBool)) encBool encBool)
    (encLabelledSkeleton (encOption encBool))
    fun x => pure ⟨x.1.1, treeAt keyedView x.1.1 x.1.2 x.2.1 x.2.2⟩ :=
  treeAt_isPPTOn keyedView (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)

end VCVioFrontierTest.MerkleScan
