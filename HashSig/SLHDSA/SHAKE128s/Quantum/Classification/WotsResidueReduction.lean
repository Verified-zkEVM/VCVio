/-
Copyright (c) 2026 Tom Wambsgans. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Classification.FaultCharge
public import HashSig.SLHDSA.SHAKE128s.Proof.ChecksumAntichain

/-!
# Early WOTS values in a verifier replay

At a faulty WOTS layer, a submitted chain value occurs strictly before the
value the honest signature discloses. The verifier's trajectory determines the
layer, chain, and digest digit used to name this cell.
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.SHAKE128s.WotsResidueReduction

open Extraction CanonicalGraph

section Residue

variable {hash : HasQuery HashSpec Id}

/-- The value a forgery holds on one chain of one layer's WOTS key: the honest chain, started
from the honest secret at that key's address and advanced only as far as the forged digit. -/
@[expose] def heldValue (hash : HasQuery HashSpec Id)
    (secretSeed publicSeed : Digest) (layer tree : Nat)
    (leaf : SLHDSA.SHAKE128s.Hypertree.LeafIndex) (forged : Digest) (chainIndex : Fin chains) :
    Digest :=
  SLHDSA.SHAKE128s.Wots.chain (m := Id) publicSeed
    (WotsPreimage.chainAddress (Extraction.Hypertree.wotsAddress layer tree leaf) chainIndex)
    0 (Checksum.encode forged chainIndex).val
    (Hashing.derive (m := Id) publicSeed secretSeed
      (SLHDSA.SHAKE128s.Wots.secretAddress (Extraction.Hypertree.wotsAddress layer tree leaf)
        chainIndex))

/-- At some layer the forgery holds a chain value strictly below the position that layer's key
disclosed. The recursion is `FaultCharge.WotsResidue`'s own, so the address is the address of
the layer the recursion has reached, the secret is derived from `secretSeed` at that address,
and the disclosed position is the digit of the message that key actually signed. -/
@[expose] def HoldsEarlyChainValue (hash : HasQuery HashSpec Id)
    (secretSeed publicSeed : Digest) :
    (remaining : Nat) → (Fin remaining → XmssSignature) → (layer tree : Nat) →
      SLHDSA.SHAKE128s.Hypertree.LeafIndex → (message expectedInput : Digest) → Prop
  | 0, _, _, _, _, _, _ => False
  | remaining + 1, signatures, layer, tree, leaf, message, expectedInput =>
    (∃ chainIndex : Fin chains,
      (signatures 0).wots chainIndex =
          heldValue hash secretSeed publicSeed layer tree leaf message chainIndex ∧
        (Checksum.encode message chainIndex).val <
          (Checksum.encode expectedInput chainIndex).val) ∨
    HoldsEarlyChainValue hash secretSeed publicSeed remaining (fun i => signatures i.succ)
      (layer + 1)
      (tree / 2 ^ subtreeHeight) (SLHDSA.SHAKE128s.Hypertree.nextLeaf tree)
      (SLHDSA.SHAKE128s.Merkle.publicKeyFromSignature (m := Id) leaf (signatures 0) message
        publicSeed (SLHDSA.SHAKE128s.Hypertree.address layer tree))
      (Extraction.HypertreeChain.honestNode hash secretSeed publicSeed layer tree)

/-- **The WOTS residue puts the forgery in possession of an undisclosed chain value.** -/
theorem holds_early_chain_value_of_residue (secretSeed publicSeed : Digest) :
    ∀ (remaining : Nat) (signatures : Fin remaining → XmssSignature) (layer tree : Nat)
      (leaf : SLHDSA.SHAKE128s.Hypertree.LeafIndex) (message expectedInput : Digest),
      FaultCharge.WotsResidue hash secretSeed publicSeed remaining signatures layer tree leaf
          message expectedInput →
        HoldsEarlyChainValue hash secretSeed publicSeed remaining signatures layer tree leaf
          message expectedInput := by
  intro remaining
  induction remaining with
  | zero => intro _ _ _ _ _ _ hresidue; exact hresidue.elim
  | succ remaining ih =>
    intro signatures layer tree leaf message expectedInput hresidue
    unfold FaultCharge.WotsResidue at hresidue
    rcases hresidue with ⟨hwots, hne⟩ | hrest
    · refine Or.inl ?_
      obtain ⟨chainIndex, hdigit⟩ := Checksum.exists_decreased_digit (Ne.symm hne)
      refine ⟨chainIndex, ?_, hdigit⟩
      rw [congrFun hwots chainIndex]
      exact WotsPreimage.sign_eq_chain message secretSeed publicSeed
        (Extraction.Hypertree.wotsAddress layer tree leaf) chainIndex
    · exact Or.inr (ih _ _ _ _ _ _ hrest)

end Residue

variable {hash : HasQuery HashSpec Id}

/-- **The residue, read at an explicit layer.** -/
theorem exists_held_value_of_residue (secretSeed publicSeed : Digest) :
    ∀ (remaining : Nat) (signatures : Fin remaining → XmssSignature) (layer tree : Nat)
      (leaf : SLHDSA.SHAKE128s.Hypertree.LeafIndex) (message expectedInput : Digest),
      HoldsEarlyChainValue hash secretSeed publicSeed remaining signatures layer tree leaf message
          expectedInput →
        ∃ (i : Fin remaining) (chainIndex : Fin chains),
          (signatures i).wots chainIndex =
              heldValue hash secretSeed publicSeed (layerAt layer i.val) (treeAt tree i.val)
                (leafAt leaf tree i.val)
                (forgedAt hash publicSeed remaining signatures layer tree leaf message i.val)
                chainIndex ∧
            (Checksum.encode
              (forgedAt hash publicSeed remaining signatures layer tree leaf message i.val)
              chainIndex).val <
              (Checksum.encode
                (revealedAt hash secretSeed publicSeed expectedInput layer tree i.val)
                chainIndex).val := by
  intro remaining
  induction remaining with
  | zero => intro _ _ _ _ _ _ hholds; exact hholds.elim
  | succ remaining ih =>
    intro signatures layer tree leaf message expectedInput hholds
    rcases hholds with ⟨chainIndex, hvalue, hdigit⟩ | hrest
    · exact ⟨0, chainIndex, hvalue, hdigit⟩
    · obtain ⟨i, chainIndex, hvalue, hdigit⟩ := ih _ _ _ _ _ _ hrest
      exact ⟨i.succ, chainIndex, hvalue, hdigit⟩

/-! ## The held value is a canonical cell

Read at a bounded layer, the key the residue names is a `CanonicalGraph.WotsKey`, and the value
the forgery holds is that key's cell at the chain position the forged digit stops at — a cell
strictly below the one the honest signature disclosed, and therefore one no signature ever
revealed. This is the vocabulary `WotsCharge` indexes by. -/

/-- The held value is the canonical graph's cell at that chain position. -/
theorem heldValue_eq_cell (secretSeed publicSeed : Digest) (location : Tree)
    (leaf : SLHDSA.SHAKE128s.Hypertree.LeafIndex) (forged : Digest) (chainIndex : Fin chains) :
    heldValue hash secretSeed publicSeed location.layer.val location.tree.val leaf forged
      chainIndex =
      value hash secretSeed publicSeed
        (.structural (wotsPosition ⟨location, leaf⟩ chainIndex
          (Checksum.encode forged chainIndex))) :=
  (value_wotsPosition secretSeed publicSeed ⟨location, leaf⟩ chainIndex
    (Checksum.encode forged chainIndex)).symm

/-- The next WOTS key's subtree and leaf recover the previous subtree index. -/
theorem treeAt_succ_add_leafAt (tree : Nat) :
    ∀ (i : Nat) (leaf : SLHDSA.SHAKE128s.Hypertree.LeafIndex),
      treeAt tree (i + 1) * 2 ^ subtreeHeight + (leafAt leaf tree (i + 1)).val =
        treeAt tree i := by
  intro i
  induction i generalizing tree with
  | zero =>
    intro leaf
    change tree / 2 ^ subtreeHeight * 2 ^ subtreeHeight + tree % 2 ^ subtreeHeight = tree
    rw [Nat.mul_comm]
    exact Nat.div_add_mod tree (2 ^ subtreeHeight)
  | succ i ih =>
    intro leaf
    exact ih (tree / 2 ^ subtreeHeight) (SLHDSA.SHAKE128s.Hypertree.nextLeaf tree)

/-- **The message the residue threads at step `i + 1`** is the honest node of the subtree the
previous step was looking at. -/
theorem revealedAt_succ {hash : HasQuery HashSpec Id} (secretSeed publicSeed : Digest) :
    ∀ (i : Nat) (expectedInput : Digest) (layer tree : Nat),
      revealedAt hash secretSeed publicSeed expectedInput layer tree (i + 1) =
        Extraction.HypertreeChain.honestNode hash secretSeed publicSeed (layerAt layer i)
          (treeAt tree i) := by
  intro i
  induction i with
  | zero =>
    intro expectedInput layer tree
    simp only [revealedAt, layerAt, treeAt]
  | succ i ih =>
    intro expectedInput layer tree
    rw [revealedAt.eq_2, ih]
    simp only [layerAt, treeAt]

end SLHDSA.SHAKE128s.WotsResidueReduction
