/-
Copyright (c) 2026 Tom Wambsgans. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Classification.Paths.CollisionToDeviating
public import HashSig.SLHDSA.SHAKE128s.Proof.CacheReplay
public import HashSig.SLHDSA.SHAKE128s.Quantum.Classification.Paths.Cells

/-!
# Merkle authentication-path collisions

A path collision identifies a cached query at the parent whose input encodes
the two supplied children. The parity lemmas match the children as named by
path indexing to their canonical-graph coordinates.
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.SHAKE128s.MerkleCharge

open CanonicalGraph Extraction

/-! ## The canonical pair is the pair of graph children

The one place the Merkle case needs arithmetic rather than unfolding. `BinaryPath` names a
path position by an index and a height and reaches the sibling by `xor … 1`, ordering the two
so the one on the path keeps its side; the canonical graph names the two children of a node
directly as `2 * i` and `2 * i + 1`. The two descriptions agree, and the proof is the parity
split: at an even position the node is the left child and its sibling the right, at an odd
position the other way round, and in both cases `2 * (index / 2 ^ (height + 1))` is the left
child's index.
-/

/-- The left entry of the canonical pair at a path position is the left graph child. -/
theorem canonicalPair_fst (nodes : Nat → Nat → Digest) (index height : Nat) :
    (BinaryPath.canonicalPair nodes index height).1 =
      nodes height (2 * (index / 2 ^ (height + 1))) := by
  have hhalf : index / 2 ^ (height + 1) = (index / 2 ^ height) / 2 :=
    Correctness.div_pow_succ index height
  by_cases heven : index / 2 ^ height % 2 = 0
  · simp only [BinaryPath.canonicalPair, BinaryPath.ordered, ite_eq_left heven]
    congr 1
    omega
  · have hxor : Nat.xor (index / 2 ^ height) 1 = index / 2 ^ height - 1 :=
      Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega))
    simp only [BinaryPath.canonicalPair, BinaryPath.ordered, ite_eq_right heven, hxor]
    congr 1
    omega

/-- The right entry of the canonical pair at a path position is the right graph child. -/
theorem canonicalPair_snd (nodes : Nat → Nat → Digest) (index height : Nat) :
    (BinaryPath.canonicalPair nodes index height).2 =
      nodes height (2 * (index / 2 ^ (height + 1)) + 1) := by
  have hhalf : index / 2 ^ (height + 1) = (index / 2 ^ height) / 2 :=
    Correctness.div_pow_succ index height
  by_cases heven : index / 2 ^ height % 2 = 0
  · have hxor : Nat.xor (index / 2 ^ height) 1 = index / 2 ^ height + 1 :=
      Nat.xor_one_of_even (Nat.even_iff.mpr heven)
    simp only [BinaryPath.canonicalPair, BinaryPath.ordered, ite_eq_left heven, hxor]
    congr 1
    omega
  · simp only [BinaryPath.canonicalPair, BinaryPath.ordered, ite_eq_right heven]
    congr 1
    omega

/-- **A Merkle path collision is charged, with the graph-side bookkeeping discharged.** -/
theorem availableDeviatingCollision_of_pathCollision_canonical {α : Type}
    (secretSeed publicSeed : Digest) (cache : QueryCache HashSpec) (location : Tree)
    (index : Nat) (parentHeight : Fin subtreeHeight)
    (parentIndex : Fin (2 ^ (subtreeHeight - (parentHeight.val + 1))))
    (leaf : Digest) (siblings : Nat → Digest)
    (combine : Nat → Nat → Digest → Digest → Digest)
    (hcombine : ∀ h i l r, combine h i l r =
      @Hashing.tweakable Id _ (CacheReplay.replayQuery cache) publicSeed
        (SLHDSA.SHAKE128s.Merkle.nodeAddress location.address h i)
        (BinaryPath.pairBytes (l, r)))
    (hnodes : ∀ h i,
      @SLHDSA.SHAKE128s.Merkle.node Id _ (CacheReplay.replayQuery cache) secretSeed publicSeed
          location.address (h + 1) i =
        combine (h + 1) i
          (@SLHDSA.SHAKE128s.Merkle.node Id _ (CacheReplay.replayQuery cache) secretSeed
            publicSeed location.address h (2 * i))
          (@SLHDSA.SHAKE128s.Merkle.node Id _ (CacheReplay.replayQuery cache) secretSeed
            publicSeed location.address h (2 * i + 1)))
    (hindex : parentIndex.val = index / 2 ^ (parentHeight.val + 1))
    (hcollision : BinaryPath.Collision
      (@SLHDSA.SHAKE128s.Merkle.node Id _ (CacheReplay.replayQuery cache) secretSeed publicSeed
        location.address)
      combine index leaf siblings parentHeight.val)
    (result : α × QueryCache HashSpec) (output : HashOutput)
    (hcache : result.2 = cache)
    (hentry : cache (Hashing.tweakableInput publicSeed
        (StructuralNode.tree location parentHeight parentIndex).address
        (BinaryPath.pairBytes
          (BinaryPath.ordered index parentHeight.val
            (BinaryPath.value combine index leaf siblings parentHeight.val)
            (siblings parentHeight.val)))) = some output) :
    CollisionToDeviating.AvailableDeviatingCollision publicSeed
      (value (CacheReplay.replayQuery cache) secretSeed publicSeed) result := by
  refine CollisionToDeviating.availableDeviatingCollision_of_pathCollision publicSeed
    (value (CacheReplay.replayQuery cache) secretSeed publicSeed) cache
    (SLHDSA.SHAKE128s.Merkle.nodeAddress location.address)
    (@SLHDSA.SHAKE128s.Merkle.node Id _ (CacheReplay.replayQuery cache) secretSeed publicSeed
      location.address)
    index parentHeight.val leaf siblings (.tree location parentHeight parentIndex)
    (.structural (merkleChild location parentHeight parentIndex 0))
    (.structural (merkleChild location parentHeight parentIndex 1)) combine hcombine
    hnodes ?_ rfl ?_ ?_ ?_ ?_ hcollision result output hcache hentry
    (CollisionToDeviating.available_nil_of_alwaysAvailable _ True.intro)
  · rw [StructuralNode.address, hindex]
  · -- The two children are distinct nodes.
    intro hsame
    have hval := congrArg (fun node : Node => match node with
      | .structural (.tree _ _ idx) => idx.val
      | .structural (.wotsPk key) => key.leaf.val
      | _ => 0) hsame
    by_cases hzero : parentHeight.val = 0 <;>
      simp [merkleChild, merkleNode, hzero] at hval
  · simp only [value, structuralValue]
    rw [hindex]
  · rw [@value_merkleChild (CacheReplay.replayQuery cache), canonicalPair_fst, hindex]
    simp
  · rw [@value_merkleChild (CacheReplay.replayQuery cache), canonicalPair_snd, hindex]
    simp

/-! ## The path branch of a layer collision

`LayerCollision`'s first disjunct, as the extraction produces it: a height below `subtreeHeight`
and a `BinaryPath.Collision` on the authentication path, with the nodes being the honest Merkle
nodes of this layer's tree and the leaf the WOTS public key recovered from the signature.

Everything the canonical lemma needs is definitional here. The nodes satisfy the Merkle
recursion because that is how `Merkle.node` is defined; the combination is the tweakable hash
at this tree's address; and the node the collision sits at is the one whose index is the path
index divided by the height's power of two, which is how `Fin` is built below. -/

/-- **The path branch of a layer collision is charged.** -/
theorem availableDeviatingCollision_of_pathBranch {α : Type} (secretSeed publicSeed : Digest)
    (cache : QueryCache HashSpec) (location : Tree) (leafIndex : Nat)
    (_hleafIndex : leafIndex < 2 ^ subtreeHeight) (leaf : Digest) (siblings : Nat → Digest)
    (pathHeight : Fin subtreeHeight)
    (hcollision : BinaryPath.Collision
      (@SLHDSA.SHAKE128s.Merkle.node Id _ (CacheReplay.replayQuery cache) secretSeed publicSeed
        location.address)
      (fun height nodeIndex left right =>
        @Hashing.tweakable Id _ (CacheReplay.replayQuery cache) publicSeed
          (SLHDSA.SHAKE128s.Merkle.nodeAddress location.address height nodeIndex)
          (BinaryPath.pairBytes (left, right)))
      leafIndex leaf siblings pathHeight.val)
    (result : α × QueryCache HashSpec) (output : HashOutput)
    (hcache : result.2 = cache)
    (hbound : leafIndex / 2 ^ (pathHeight.val + 1) < 2 ^ (subtreeHeight - (pathHeight.val + 1)))
    (hentry : cache (Hashing.tweakableInput publicSeed
        (StructuralNode.tree location pathHeight
          ⟨leafIndex / 2 ^ (pathHeight.val + 1), hbound⟩).address
        (BinaryPath.pairBytes
          (BinaryPath.ordered leafIndex pathHeight.val
            (BinaryPath.value
              (fun height nodeIndex left right =>
                @Hashing.tweakable Id _ (CacheReplay.replayQuery cache) publicSeed
                  (SLHDSA.SHAKE128s.Merkle.nodeAddress location.address height nodeIndex)
                  (BinaryPath.pairBytes (left, right)))
              leafIndex leaf siblings pathHeight.val)
            (siblings pathHeight.val)))) = some output) :
    CollisionToDeviating.AvailableDeviatingCollision publicSeed
      (value (CacheReplay.replayQuery cache) secretSeed publicSeed) result := by
  refine availableDeviatingCollision_of_pathCollision_canonical secretSeed publicSeed cache location
    leafIndex pathHeight ⟨leafIndex / 2 ^ (pathHeight.val + 1), hbound⟩ leaf siblings _
    (fun _ _ _ _ => rfl) (fun _ _ => rfl) rfl ?_ result output hcache ?_
  · exact hcollision
  · exact hentry

end SLHDSA.SHAKE128s.MerkleCharge
