/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVioFrontier.CryptoFoundations.MerkleTree.Extractor

/-!
# Inputs and instances of the transcript extractor's machine

Queries are a key and two child labels, with the key as address and the labels as children.

The encoded input of the extractor is linear in the vertices of the skeleton and in the bits of its
keys, of the log and of the root. The polynomial of `MerkleTreeExtractor.treeAtProg_isPPTOn` is
therefore a polynomial in the size of the tree and the log. The bound fails if the skeleton's
encoding is padded by its shape, for example by `2 ^ leafCount` unary bits.

The last two examples supply every hypothesis of `MerkleTreeExtractor.treeAt_isPPTOn` and of
`MerkleTreeExtractor.treeAtProg_isPPTOn` for this view. In the second, every vertex build draws a
fair bit, so it fails if the machine comes to need deterministic answers.
-/

public section

namespace VCVioFrontierTest.MerkleScan

open BinaryTree Cslib.Probability MerkleTreeExtractor Turing.MultiTapeTM

/-- A query carries a key and the two child labels it hashes. -/
abbrev keyedView : QueryView (Bool × Bool × Bool) Bool Bool := ⟨Prod.fst, Prod.snd⟩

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

-- The hypotheses of `treeAt_isPPTOn` hold together: key and children are read off the query.
example : IsPPTOn (encExtractorInput (encPair encBool (encPair encBool encBool)) encBool encBool)
    (encLabelledSkeleton (encOption encBool))
    fun x => pure ⟨x.1.1, treeAt keyedView x.1.1 x.1.2 x.2.1 x.2.2⟩ :=
  treeAt_isPPTOn keyedView (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)

/-- Inspections answered by the actual comparisons, and vertex builds that first draw a fair bit. -/
noncomputable abbrev coinBuildImpl : QueryImpl (treeAtSpec Bool Bool) ProbComp :=
  ⟨fun
    | .inspect address address' label label' => pure (address == address' && label == label')
    | .node => (fun _ => ()) <$> Cslib.BitString.sampleList 1⟩

-- The hypotheses of `treeAtProg_isPPTOn` hold together at an implementation with random answers.
example : IsPPTOn (encExtractorInput (encPair encBool (encPair encBool encBool)) encBool encBool)
    (encLabelledSkeleton (encOption encBool)) fun x =>
      (fun tree => ⟨x.1.1, tree⟩) <$>
        simulateQ coinBuildImpl (treeAtProg keyedView x.1.1 x.1.2 x.2.1 x.2.2) :=
  treeAtProg_isPPTOn keyedView (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
    coinBuildImpl
    (ComputableInPolyTime.bool_and' (.beq (by fun_prop) (by fun_prop))
      (.beq (by fun_prop) (by fun_prop))).isPPTOn
    ((ComputableInPolyTime.const 1).sampleList.map (.const ()))

end VCVioFrontierTest.MerkleScan
