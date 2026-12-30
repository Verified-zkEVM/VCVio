/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Interval.FrontierCount
public import VCVio.EvalDist.IndepProductMeasure

/-!
# The Merkle tree of an epoch interval

`Fillers I H` assigns a digest to each frontier node of `I`. The tree `subtreeRoot` is the
hashed-leaf tree of `HashSig/GXMSS/Merkle.lean` in which the subtree at each frontier node is
replaced by that node's filler; `root` and `authPath` are its root and leaf-first authentication
paths. At the full interval they are `HashInstance.merkleRoot` and `HashInstance.authPath`
(`root_full`, `authPath_full`).
-/

public section

namespace GXMSS.IntervalMerkle

variable {h : ℕ}

/-- One digest for each maximal inactive subtree. -/
abbrev Fillers (I : NonemptyInterval (Fin (2 ^ h))) (H : Type) := Subtree.FrontierNode I → H

instance Subtree.FrontierNode.isEmpty_full (h : ℕ) :
    IsEmpty (Subtree.FrontierNode (⊤ : NonemptyInterval (Fin (2 ^ h)))) where
  false node := by
    obtain ⟨⟨subtreeHeight, subtreeIndex⟩, hfrontier⟩ := node
    exact Subtree.full_not_isInactiveFrontier h subtreeHeight.val subtreeIndex.val hfrontier

/-- Draw one uniform digest for each frontier node, in the order of `Subtree.frontierNodes`. -/
@[expose] def sampleFillers (I : NonemptyInterval (Fin (2 ^ h))) (H : Type) [SampleableType H] :
    ProbComp (Fillers I H) :=
  @FinEnum.mPi _ _ _ _ (Subtree.FrontierNode.finEnum I) fun _ => $ᵗ H

/-- The digests of `sampleFillers` are independent and uniform: their distribution is the
product over the frontier nodes of the distribution of `$ᵗ H`. -/
theorem evalDist_sampleFillers_eq_pi (I : NonemptyInterval (Fin (2 ^ h))) (H : Type)
    [SampleableType H]
    [MeasurableSpace H] :
    𝒟[sampleFillers I H] = MeasureTheory.Measure.pi fun _ : Subtree.FrontierNode I => 𝒟[$ᵗ H] :=
  letI := Subtree.FrontierNode.finEnum I
  FinEnum.evalDist_mPi _

/-- The sampled fillers are uniform over all assignments of digests to frontier nodes. -/
theorem evalDist_sampleFillers (I : NonemptyInterval (Fin (2 ^ h))) (H : Type) [SampleableType H]
    [MeasurableSpace H] [MeasurableSingletonClass H] :
    𝒟[sampleFillers I H] = ProbabilityTheory.uniformOn Set.univ :=
  letI := Subtree.FrontierNode.finEnum I
  FinEnum.evalDist_mPi_const_uniform ($ᵗ H) SampleableType.evalDist_uniformSample

/-- The full interval has no frontier node, so `sampleFillers` draws nothing. -/
theorem sampleFillers_full (h : ℕ) (H : Type) [SampleableType H] :
    sampleFillers (⊤ : NonemptyInterval (Fin (2 ^ h))) H = pure isEmptyElim :=
  letI := Subtree.FrontierNode.finEnum (⊤ : NonemptyInterval (Fin (2 ^ h)))
  FinEnum.mPi_of_isEmpty _

/-- The mixed tree's natural-index leaf adapter. A leaf covered by a larger inactive subtree
may retain its ordinary endpoint hash; the ancestor filler replaces that subtree's result. -/
@[expose] def leaf {PP T X H : Type} {w v : ℕ}
    (P : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h))) (pp : PP)
    (xs : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H) (subtreeIndex : ℕ) : H :=
  if hi : subtreeIndex < 2 ^ h then
    if hf : Subtree.IsInactiveFrontier I 0 subtreeIndex then
      fillers ⟨(⟨0, by omega⟩, ⟨subtreeIndex, hi⟩), hf⟩
    else P.leafHash pp ⟨subtreeIndex, hi⟩ (xs ⟨subtreeIndex, hi⟩)
  else P.leafHash pp 0 (xs 0)

/-- The mixed tree's natural-index pair adapter. A frontier node terminates recursion at
its stored uniform digest; all other reachable internal nodes use the ordinary ordered pair hash. -/
@[expose] def node {PP T X H : Type} {w v : ℕ}
    (P : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h))) (pp : PP)
    (fillers : Fillers I H) (subtreeHeight subtreeIndex : ℕ) (left right : H) : H :=
  if hl : subtreeHeight < h + 1 then
    if hi : subtreeIndex < 2 ^ h then
      if hf : Subtree.IsInactiveFrontier I subtreeHeight subtreeIndex then
        fillers ⟨(⟨subtreeHeight, hl⟩, ⟨subtreeIndex, hi⟩), hf⟩
      else P.nodeHash pp ⟨subtreeHeight, hl⟩ ⟨subtreeIndex, hi⟩ left right
    else left
  else left

/-- Mixed-tree digest of the subtree at a natural height and index. -/
@[expose] def subtreeRoot {PP T X H : Type} {w v : ℕ}
    (P : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h))) (pp : PP)
    (xs : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H)
    (subtreeHeight subtreeIndex : ℕ) : H :=
  PerfectMerkleTree.merkleRoot (leaf P I pp xs fillers) (node P I pp fillers)
    subtreeHeight subtreeIndex

/-- Public root of the mixed tree. -/
@[expose] def root {PP T X H : Type} {w v : ℕ}
    (P : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h))) (pp : PP)
    (xs : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H) : H :=
  subtreeRoot P I pp xs fillers h 0

/-- Leaf-first authentication path in the mixed tree. -/
@[expose] def authPath {PP T X H : Type} {w v : ℕ}
    (P : HashInstance PP T X H h w v) (I : NonemptyInterval (Fin (2 ^ h))) (pp : PP)
    (xs : Fin (2 ^ h) → Fin v → H) (fillers : Fillers I H)
    (e : Fin (2 ^ h)) : Fin h → H :=
  fun z => (PerfectMerkleTree.authPath (leaf P I pp xs fillers)
    (node P I pp fillers) e h)[z.val]'(by simp)

/-- In a full interval, each legal leaf is the ordinary hashed endpoint vector. -/
theorem leaf_full {PP T X H : Type} {w v : ℕ}
    (P : HashInstance PP T X H h w v) (pp : PP)
    (xs : Fin (2 ^ h) → Fin v → H) (fillers : Fillers ⊤ H)
    (e : Fin (2 ^ h)) :
    leaf P ⊤ pp xs fillers e.val = P.leafHash pp e (xs e) := by
  simp [leaf, e.isLt, Subtree.full_not_isInactiveFrontier]

/-- In a full interval, each reachable internal address uses the ordinary pair hash. -/
theorem node_full {PP T X H : Type} {w v : ℕ}
    (P : HashInstance PP T X H h w v) (pp : PP)
    (fillers : Fillers ⊤ H) (subtreeHeight subtreeIndex : ℕ)
    (hl : subtreeHeight ≤ h) (hi : (subtreeIndex + 1) * 2 ^ subtreeHeight ≤ 2 ^ h)
    (left right : H) :
    node P ⊤ pp fillers subtreeHeight subtreeIndex left right =
      P.nodeHash pp ⟨subtreeHeight, by omega⟩
        ⟨subtreeIndex, (PerfectMerkleTree.subtree_legal hl hi).2⟩ left right := by
  have hl' : subtreeHeight < h + 1 := by omega
  have hi' := (PerfectMerkleTree.subtree_legal hl hi).2
  simp [node, hl', hi', Subtree.full_not_isInactiveFrontier]

/-- At the full interval, `root` equals `HashInstance.merkleRoot` on the same endpoint array. -/
theorem root_full {PP T X H : Type} {w v : ℕ}
    (P : HashInstance PP T X H h w v) (pp : PP)
    (xs : Fin (2 ^ h) → Fin v → H) (fillers : Fillers ⊤ H) :
    root P ⊤ pp xs fillers = P.merkleRoot pp xs := by
  unfold root subtreeRoot HashInstance.merkleRoot
  apply PerfectMerkleTree.root_extension_independent _ _ _ _ h h 0 le_rfl (by simp)
  · intro i hi
    simpa [HashInstance.leafExtension, hi] using leaf_full P pp xs fillers ⟨i, hi⟩
  · intro j hj hle i hi l r
    have hj' : j < h + 1 := by omega
    have hi' := (PerfectMerkleTree.subtree_legal hle hi).2
    simpa [HashInstance.nodeExtension, hj', hi'] using
      node_full P pp fillers j i hle hi l r

/-- At the full interval, `authPath` equals `HashInstance.authPath` for every epoch. -/
theorem authPath_full {PP T X H : Type} {w v : ℕ}
    (P : HashInstance PP T X H h w v) (pp : PP)
    (xs : Fin (2 ^ h) → Fin v → H) (fillers : Fillers ⊤ H)
    (e : Fin (2 ^ h)) :
    authPath P ⊤ pp xs fillers e = P.authPath pp xs e := by
  have heq := PerfectMerkleTree.authPath_extension_independent
    (leaf P ⊤ pp xs fillers) (P.leafExtension pp xs)
    (node P ⊤ pp fillers) (P.nodeExtension pp) h e
    (by intro i hi
        simpa [HashInstance.leafExtension, hi] using leaf_full P pp xs fillers ⟨i, hi⟩)
    (by intro j hj hle i hi l r
        have hj' : j < h + 1 := by omega
        have hi' := (PerfectMerkleTree.subtree_legal hle hi).2
        simpa [HashInstance.nodeExtension, hj', hi'] using
          node_full P pp fillers j i hle hi l r)
  funext z
  unfold authPath HashInstance.authPath
  simp only [heq]

end GXMSS.IntervalMerkle
