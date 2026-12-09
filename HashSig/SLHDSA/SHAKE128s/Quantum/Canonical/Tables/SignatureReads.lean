/-
Copyright (c) 2026 Tom Wambsgans, Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Availability
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.SigningCore
import HashSig.SLHDSA.SHAKE128s.Proof.HonestProbes

/-!
# Canonical signature dependence

Every entry of a signature after the digest read comes from an available graph cell.
The FORS part selects the cells disclosed by that digest. The hypertree part
follows the messages determined by the canonical roots.
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open CanonicalGraph CanonicalAvailability CacheReplay

private noncomputable abbrev warmFor (publicSeed : Digest) (table : Cells × Padding) :
    QueryCache HashSpec :=
  (⟨0, publicSeed, table⟩ : Setup).warm

private theorem replayCells_warmFor (publicSeed : Digest) (table : Cells × Padding) :
    HonestProbes.replayCells (warmFor publicSeed table) (table.1 .secretSeed) publicSeed =
      table.1 :=
  (⟨0, publicSeed, table⟩ : Setup).value_replay_warm

private theorem xmssSignature_eq {left right : XmssSignature}
    (hwots : left.wots = right.wots) (hauth : left.authentication = right.authentication) :
    left = right := by
  cases left
  cases right
  simp_all

/-- The digit a key one layer up reveals is the one the root of the subtree below encodes. -/
private theorem revealedOf_succ (cells : Cells) (layer : Nat) (hl : layer < layers)
    (hnext : layer + 1 < layers) (tree : Nat)
    (htree : tree < 2 ^ (totalHeight - subtreeHeight))
    (hdiv : tree / 2 ^ subtreeHeight < 2 ^ (totalHeight - subtreeHeight)) (chain : Fin chains) :
    revealedOf cells
        ⟨⟨⟨layer + 1, hnext⟩, ⟨tree / 2 ^ subtreeHeight, hdiv⟩⟩, Hypertree.nextLeaf tree⟩ chain =
      (Checksum.encode
        (cells (.structural (HonestProbes.subtreeRootNode ⟨⟨layer, hl⟩, ⟨tree, htree⟩⟩)))
        chain).val := by
  have hsum : (tree / 2 ^ subtreeHeight) * 2 ^ subtreeHeight + tree % 2 ^ subtreeHeight = tree := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod tree (2 ^ subtreeHeight)
  have hrange : (tree / 2 ^ subtreeHeight) * 2 ^ subtreeHeight +
      (Hypertree.nextLeaf tree).val < 2 ^ (totalHeight - subtreeHeight) := by
    change (tree / 2 ^ subtreeHeight) * 2 ^ subtreeHeight + tree % 2 ^ subtreeHeight < _
    rw [hsum]
    exact htree
  have hfin : (⟨(tree / 2 ^ subtreeHeight) * 2 ^ subtreeHeight + (Hypertree.nextLeaf tree).val,
      hrange⟩ : Fin (2 ^ (totalHeight - subtreeHeight))) = ⟨tree, htree⟩ :=
    Fin.ext (by simpa [Hypertree.nextLeaf] using hsum)
  unfold revealedOf messageNode
  simp only [dite_eq_left hl, dite_eq_left hrange, hfin]

/-- The digit a bottom-layer key reveals is the one its FORS public key encodes. -/
private theorem revealedOf_zero (cells : Cells) (hl : 0 < layers) (tree : Nat)
    (htree : tree < 2 ^ (totalHeight - subtreeHeight)) (leaf : Hypertree.LeafIndex)
    (chain : Fin chains) :
    revealedOf cells ⟨⟨⟨0, hl⟩, ⟨tree, htree⟩⟩, leaf⟩ chain =
      (Checksum.encode (cells (.structural (.forsRoots ⟨⟨tree, htree⟩, leaf⟩))) chain).val := rfl


private theorem signLayers_congr_cells (publicSeed : Digest)
    (left right : Cells × Padding)
    (signed : ForsKey → Finset (Fin (forsTrees * 2 ^ forsHeight)))
    (hagree : ∀ node, Available (revealedOf left.1) signed node →
        left.1 node = right.1 node) :
    ∀ (remaining layer tree : Nat) (leaf : Hypertree.LeafIndex)
      (htree : tree < 2 ^ (totalHeight - subtreeHeight)) (message : Digest),
      layer + remaining ≤ layers →
      (∀ (hl : layer < layers) (chain : Fin chains),
        revealedOf left.1 ⟨⟨⟨layer, hl⟩, ⟨tree, htree⟩⟩, leaf⟩ chain =
          (Checksum.encode message chain).val) →
      @Hypertree.signLayers Id _ (CacheReplay.replayQuery (warmFor publicSeed left))
          (left.1 Node.secretSeed) publicSeed remaining layer tree leaf message =
        @Hypertree.signLayers Id _ (CacheReplay.replayQuery (warmFor publicSeed right))
          (right.1 Node.secretSeed) publicSeed remaining layer tree leaf message := by
  have hrevealed := revealedOf_le left.1
  intro remaining
  induction remaining with
  | zero =>
    intro layer tree leaf htree message _ _
    simp only [Hypertree.signLayers_zero]
  | succ remaining ih =>
    intro layer tree leaf htree message hbound hmessage
    have hl : layer < layers := by omega
    have hdiv : tree / 2 ^ subtreeHeight < 2 ^ (totalHeight - subtreeHeight) :=
      lt_of_le_of_lt (Nat.div_le_self _ _) htree
    have hhead : @Merkle.sign Id _ (CacheReplay.replayQuery (warmFor publicSeed left))
          message (left.1 Node.secretSeed) publicSeed (Hypertree.address layer tree) leaf =
        @Merkle.sign Id _ (CacheReplay.replayQuery (warmFor publicSeed right))
          message (right.1 Node.secretSeed) publicSeed (Hypertree.address layer tree) leaf := by
      change @Merkle.sign Id _ (CacheReplay.replayQuery (warmFor publicSeed left))
          message (left.1 Node.secretSeed) publicSeed
          (⟨⟨layer, hl⟩, ⟨tree, htree⟩⟩ : Tree).address leaf =
        @Merkle.sign Id _ (CacheReplay.replayQuery (warmFor publicSeed right))
          message (right.1 Node.secretSeed) publicSeed
          (⟨⟨layer, hl⟩, ⟨tree, htree⟩⟩ : Tree).address leaf
      apply xmssSignature_eq
      · funext chain
        rw [HonestProbes.merkle_sign_wots_cell (tree := ⟨⟨layer, hl⟩, ⟨tree, htree⟩⟩),
          HonestProbes.merkle_sign_wots_cell (tree := ⟨⟨layer, hl⟩, ⟨tree, htree⟩⟩),
          replayCells_warmFor, replayCells_warmFor]
        exact hagree _ (available_wotsPosition _ signed _ chain _
          (hmessage hl chain).symm)
      · funext level
        rw [HonestProbes.merkle_sign_authentication_cell (tree := ⟨⟨layer, hl⟩, ⟨tree, htree⟩⟩),
          HonestProbes.merkle_sign_authentication_cell (tree := ⟨⟨layer, hl⟩, ⟨tree, htree⟩⟩),
          replayCells_warmFor, replayCells_warmFor]
        exact hagree _ (available_of_alwaysAvailable _ signed hrevealed
          (alwaysAvailable_merkleNode _ _ _ _))
    have hrootLeft : @Merkle.node Id _ (CacheReplay.replayQuery (warmFor publicSeed left))
          (left.1 Node.secretSeed) publicSeed (Hypertree.address layer tree) subtreeHeight 0 =
        left.1 (.structural (HonestProbes.subtreeRootNode ⟨⟨layer, hl⟩, ⟨tree, htree⟩⟩)) := by
      change @Merkle.node Id _ (CacheReplay.replayQuery (warmFor publicSeed left))
          (left.1 Node.secretSeed) publicSeed
          (⟨⟨layer, hl⟩, ⟨tree, htree⟩⟩ : Tree).address subtreeHeight 0 = _
      rw [HonestProbes.subtree_root_cell _ _ _ ⟨⟨layer, hl⟩, ⟨tree, htree⟩⟩,
        replayCells_warmFor]
    have hroot : @Merkle.node Id _ (CacheReplay.replayQuery (warmFor publicSeed left))
          (left.1 Node.secretSeed) publicSeed (Hypertree.address layer tree) subtreeHeight 0 =
        @Merkle.node Id _ (CacheReplay.replayQuery (warmFor publicSeed right))
          (right.1 Node.secretSeed) publicSeed (Hypertree.address layer tree) subtreeHeight 0 := by
      rw [hrootLeft]
      change _ = @Merkle.node Id _ (CacheReplay.replayQuery (warmFor publicSeed right))
          (right.1 Node.secretSeed) publicSeed
          (⟨⟨layer, hl⟩, ⟨tree, htree⟩⟩ : Tree).address subtreeHeight 0
      rw [HonestProbes.subtree_root_cell _ _ _ ⟨⟨layer, hl⟩, ⟨tree, htree⟩⟩,
        replayCells_warmFor]
      exact hagree _ (available_of_alwaysAvailable _ signed hrevealed
        (alwaysAvailable_merkleNode _ _ _ _))
    funext index
    refine Fin.cases ?_ (fun below => ?_) index
    · rw [HonestProbes.signLayers_head, HonestProbes.signLayers_head]
      exact hhead
    · rw [HonestProbes.signLayers_tail, HonestProbes.signLayers_tail, ← hroot]
      refine congrFun (ih (layer + 1) (tree / 2 ^ subtreeHeight) (Hypertree.nextLeaf tree) hdiv _
        (by omega) fun hnext chain => ?_) below
      rw [revealedOf_succ left.1 layer hl hnext tree htree hdiv chain, hrootLeft]

private theorem fors_sign_congr (publicSeed : Digest) (left right : Cells × Padding)
    (signed : ForsKey → Finset (Fin (forsTrees * 2 ^ forsHeight)))
    (hagree : ∀ node, Available (revealedOf left.1) signed node →
      left.1 node = right.1 node)
    (key : ForsKey) (indices : Fors.Indices)
    (hsigned : ∀ tree : Fin forsTrees, forsIndex indices tree ∈ signed key) :
    @Fors.sign Id _ (replayQuery (warmFor publicSeed left)) indices
      (left.1 .secretSeed) publicSeed key.address =
    @Fors.sign Id _ (replayQuery (warmFor publicSeed right)) indices
      (right.1 .secretSeed) publicSeed key.address := by
  funext tree
  have hsecret :
      (@Fors.sign Id _ (replayQuery (warmFor publicSeed left)) indices
        (left.1 .secretSeed) publicSeed key.address tree).secret =
      (@Fors.sign Id _ (replayQuery (warmFor publicSeed right)) indices
        (right.1 .secretSeed) publicSeed key.address tree).secret := by
    rw [HonestProbes.fors_sign_secret_cell, HonestProbes.fors_sign_secret_cell,
      replayCells_warmFor, replayCells_warmFor]
    exact hagree _ (hsigned tree)
  have hauth :
      (@Fors.sign Id _ (replayQuery (warmFor publicSeed left)) indices
        (left.1 .secretSeed) publicSeed key.address tree).authentication =
      (@Fors.sign Id _ (replayQuery (warmFor publicSeed right)) indices
        (right.1 .secretSeed) publicSeed key.address tree).authentication := by
    funext level
    rw [HonestProbes.fors_sign_authentication_cell, HonestProbes.fors_sign_authentication_cell,
      replayCells_warmFor, replayCells_warmFor]
    exact hagree _ (available_of_alwaysAvailable _ _ (revealedOf_le _) trivial)
  cases hleft : @Fors.sign Id _ (replayQuery (warmFor publicSeed left)) indices
      (left.1 .secretSeed) publicSeed key.address tree
  cases hright : @Fors.sign Id _ (replayQuery (warmFor publicSeed right)) indices
      (right.1 .secretSeed) publicSeed key.address tree
  rw [hleft, hright] at hsecret hauth
  exact congrArg₂ ForsTreeSignature.mk hsecret hauth

/-- Agreement on available cells gives the same signature for a digest that releases its
selected FORS cells. -/
theorem cellSig_congr (publicSeed prfLeft prfRight : Digest) (left right : Cells × Padding)
    (signed : ForsKey → Finset (Fin (forsTrees * 2 ^ forsHeight)))
    (hagree : ∀ node, Available (revealedOf left.1) signed node →
      left.1 node = right.1 node)
    (randomizer : Digest) (digest : HashOutput)
    (hsigned : ∀ tree : Fin forsTrees,
      forsIndex (MessageDigest.forsIndices digest) tree ∈ signed (HonestProbes.forsKeyOf digest)) :
    cellSig (Setup.warm ⟨prfLeft, publicSeed, left⟩) (Setup.sk ⟨prfLeft, publicSeed, left⟩)
        randomizer digest =
      cellSig (Setup.warm ⟨prfRight, publicSeed, right⟩) (Setup.sk ⟨prfRight, publicSeed, right⟩)
        randomizer digest := by
  let key := HonestProbes.forsKeyOf digest
  let indices := MessageDigest.forsIndices digest
  have hroots : left.1 (.structural (.forsRoots key)) = right.1 (.structural (.forsRoots key)) :=
    hagree _ (available_of_alwaysAvailable _ _ (revealedOf_le _) trivial)
  have hforsKey (table : Cells × Padding) :
      @Fors.publicKeyFromSignature Id _ (replayQuery (warmFor publicSeed table))
        (@Fors.sign Id _ (replayQuery (warmFor publicSeed table)) indices
          (table.1 .secretSeed) publicSeed key.address) indices publicSeed key.address =
        table.1 (.structural (.forsRoots key)) := by
    rw [@CanonicalGraph.fors_publicKey_cell (replayQuery (warmFor publicSeed table)) indices
      (table.1 .secretSeed) publicSeed key]
    exact congrFun (replayCells_warmFor publicSeed table) _
  have hfors := fors_sign_congr publicSeed left right signed hagree key indices hsigned
  have hhypertree := signLayers_congr_cells publicSeed left right signed hagree layers 0
    (MessageDigest.treeIndex digest).toNat (MessageDigest.leafIndex digest).toFin
    (MessageDigest.treeIndex digest).isLt
    (left.1 (.structural (.forsRoots key))) (by omega) (fun hl chain => by
      rw [revealedOf_zero]
      rfl)
  simp only [cellSig, signAfter, bind, pure,
    Setup.sk, Setup.secretSeed, Setup.pk, Hypertree.sign]
  change Signature.mk randomizer _ _ = Signature.mk randomizer _ _
  refine congrArg₂ (Signature.mk randomizer) hfors ?_
  change @Hypertree.signLayers Id _ (replayQuery (warmFor publicSeed left))
      (left.1 .secretSeed) publicSeed layers 0 (MessageDigest.treeIndex digest).toNat
      (MessageDigest.leafIndex digest).toFin
      (@Fors.publicKeyFromSignature Id _ (replayQuery (warmFor publicSeed left))
          (@Fors.sign Id _ (replayQuery (warmFor publicSeed left)) indices
            (left.1 .secretSeed) publicSeed key.address) indices publicSeed key.address) =
    @Hypertree.signLayers Id _ (replayQuery (warmFor publicSeed right))
      (right.1 .secretSeed) publicSeed layers 0 (MessageDigest.treeIndex digest).toNat
      (MessageDigest.leafIndex digest).toFin
      (@Fors.publicKeyFromSignature Id _ (replayQuery (warmFor publicSeed right))
          (@Fors.sign Id _ (replayQuery (warmFor publicSeed right)) indices
            (right.1 .secretSeed) publicSeed key.address) indices publicSeed key.address)
  rw [hforsKey left, hforsKey right, ← hroots]
  exact hhypertree

end SLHDSA.SHAKE128s.CanonicalOverlay
