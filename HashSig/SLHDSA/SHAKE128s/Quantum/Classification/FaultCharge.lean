/-
Copyright (c) 2026 Tom Wambsgans. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Classification.Paths.MerkleCharge
public import HashSig.SLHDSA.SHAKE128s.Quantum.Classification.Paths.WotsCharge
public import HashSig.SLHDSA.SHAKE128s.Quantum.Classification.Paths.PathEntry
public import HashSig.SLHDSA.SHAKE128s.Quantum.Classification.Paths.WotsEntry
public import HashSig.SLHDSA.SHAKE128s.Proof.HypertreeDispatch
public import HashSig.SLHDSA.SHAKE128s.Proof.VerifierNaturality
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Replay.VerifierClaims

/-!
# Hypertree faults under verifier replay

An accepted hypertree either has a structural collision in its local
verification, carries an early WOTS chain value, or passes its fault to the
next layer. A structural witness uses the actual cached input at the faulty
chain step, endpoint compression, or Merkle path step.

A collision is recorded together with the availability of its parent
(`CollisionToDeviating.AvailableDeviatingCollision`). The only parents that can be unavailable
are WOTS chain steps below the digit the key's signature releases. A collision there joins the
honest chain, so the verifier's next chain step reads an honest value that no signature has
disclosed (`EarlyChainRead`).
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.SHAKE128s.FaultCharge

open CacheReplay Extraction CanonicalGraph VerifierProbes

/-! ## Where a layer's queries are

A layer's verification is one `Merkle.publicKeyFromSignature`: a WOTS recovery, then a fold up
the authentication path. The three collision shapes sit at three places in it, and each needs its
own descent — into the path fold (`PathEntry.queriesUnder_pathInput`), into the compression call
that ends the WOTS recovery, and into one chain of that recovery. -/

/-- The verifier's Merkle recovery is the WOTS recovery followed by the path fold whose steps
`PathEntry` names. -/
theorem merkle_eq_wots_bind_fold (index : Fin (2 ^ subtreeHeight)) (signature : XmssSignature)
    (message publicSeed : Digest) (address : Address) :
    (SLHDSA.SHAKE128s.Merkle.publicKeyFromSignature (m := OracleComp HashSpec) index signature
        message publicSeed address) =
      (SLHDSA.SHAKE128s.Wots.publicKeyFromSignature (m := OracleComp HashSpec) signature.wots
        message publicSeed (SLHDSA.SHAKE128s.Merkle.wotsAddress address index.val)) >>=
        fun leaf => (List.finRange subtreeHeight).foldlM (m := OracleComp HashSpec)
          (fun value j => Hashing.shortHash
            (PathEntry.pathInput publicSeed (SLHDSA.SHAKE128s.Merkle.nodeAddress address)
              index.val (Extraction.Merkle.siblings signature) value j)) leaf := by
  rw [Merkle.publicKeyFromSignature_eq_fold]
  refine congrArg (Bind.bind _) (funext fun leaf => ?_)
  refine congrArg (fun body => (List.finRange subtreeHeight).foldlM
    (m := OracleComp HashSpec) body leaf) (funext fun value => funext fun j => ?_)
  simp only [PathEntry.pathInput, Hashing.tweakable, BinaryPath.pairBytes, BinaryPath.ordered,
    Extraction.Merkle.siblings, dite_eq_left j.isLt, Fin.eta]
  split <;> rfl

/-- The replayed endpoints of a WOTS recovery are the extraction's. -/
theorem simulateQ_endpoints (cache : QueryCache HashSpec) (signature : WotsSignature)
    (message publicSeed : Digest) (address : Address) :
    (simulateQ (CacheReplay.replay cache)
        (sequenceFin chains fun i =>
          SLHDSA.SHAKE128s.Wots.chain (m := OracleComp HashSpec) publicSeed
            { address with chainOrHeight := BitVec.ofNat 32 i.val }
            (Checksum.encode message i).val (w - 1 - (Checksum.encode message i).val)
            (signature i)) : Id (Fin chains → Digest)) =
      Extraction.Wots.endpoints (CacheReplay.replayQuery cache) signature message publicSeed
        address := by
  rw [VerifierNaturality.sequenceFin_simulate (CacheReplay.replay cache)]
  rw [Correctness.sequenceFin_id]
  funext i
  exact @VerifierNaturality.chain_simulate Id Id.instMonad _ (CacheReplay.replay cache)
    (CacheReplay.replayQuery cache) (replay_agrees cache) _ _ _ _ _

/-- **The compression call of a WOTS recovery consults the extraction's endpoint bytes.** -/
theorem queriesUnder_wots_compression (cache : QueryCache HashSpec)
    (signature : WotsSignature) (message publicSeed : Digest) (address : Address) :
    QueriesUnder cache
      (SLHDSA.SHAKE128s.Wots.publicKeyFromSignature (m := OracleComp HashSpec) signature message
        publicSeed address)
      (Hashing.tweakableInput publicSeed (SLHDSA.SHAKE128s.Wots.publicKeyAddress address)
        (digestArrayBytes (Extraction.Wots.endpoints (CacheReplay.replayQuery cache)
          signature message publicSeed address))) := by
  rw [Wots.publicKeyFromSignature_eq, ← simulateQ_endpoints cache signature message publicSeed
    address]
  exact queriesUnder_compression cache _ publicSeed _ digestArrayBytes

/-- **Every chain step of a WOTS recovery consults the chain's own partial value.** -/
theorem queriesUnder_wots_chain (cache : QueryCache HashSpec) (signature : WotsSignature)
    (message publicSeed : Digest) (address : Address) (chainIndex : Fin chains) (offset : Nat)
    (hoffset : offset < w - 1 - (Checksum.encode message chainIndex).val) :
    QueriesUnder cache
      (SLHDSA.SHAKE128s.Wots.publicKeyFromSignature (m := OracleComp HashSpec) signature message
        publicSeed address)
      (Hashing.tweakableInput publicSeed
        { { address with chainOrHeight := BitVec.ofNat 32 chainIndex.val } with
          hashOrIndex :=
            BitVec.ofNat 32 ((Checksum.encode message chainIndex).val + offset) }
        (bytesBE n (@SLHDSA.SHAKE128s.Wots.chain Id _ (CacheReplay.replayQuery cache) publicSeed
          { address with chainOrHeight := BitVec.ofNat 32 chainIndex.val }
          (Checksum.encode message chainIndex).val offset (signature chainIndex)))) := by
  rw [Wots.publicKeyFromSignature_eq]
  refine queriesUnder_bind cache _ _ _ ?_
  refine queriesUnder_sequenceFin cache chains _ chainIndex _ ?_
  exact WotsEntry.queriesUnder_chain cache publicSeed
    { address with chainOrHeight := BitVec.ofNat 32 chainIndex.val }
    (w - 1 - (Checksum.encode message chainIndex).val) offset
    (Checksum.encode message chainIndex).val (signature chainIndex) hoffset

/-! ## Inside the layer

`Merkle.publicKeyFromSignature` binds the WOTS recovery to the path fold, so the WOTS sites are
reached by descending into the prefix and the path sites by stepping over it. Stepping over it
fixes the fold's leaf to the replayed WOTS public key, which is exactly the leaf
`Extraction.Hypertree.LayerCollision` states its path collision about. -/

/-- Descend into this layer's WOTS recovery. -/
theorem queriesUnder_merkle_wots (cache : QueryCache HashSpec)
    (index : Fin (2 ^ subtreeHeight)) (signature : XmssSignature)
    (message publicSeed : Digest) (address : Address) (probe : Bytes)
    (hquery : QueriesUnder cache
      (SLHDSA.SHAKE128s.Wots.publicKeyFromSignature (m := OracleComp HashSpec) signature.wots
        message publicSeed (SLHDSA.SHAKE128s.Merkle.wotsAddress address index.val)) probe) :
    QueriesUnder cache
      (SLHDSA.SHAKE128s.Merkle.publicKeyFromSignature (m := OracleComp HashSpec) index signature
        message publicSeed address) probe :=
  queriesUnder_bind cache _ _ probe hquery

/-- **Every step of this layer's authentication path consults its input**, at the running
value the extraction's `BinaryPath.value` names. -/
theorem queriesUnder_merkle_path (cache : QueryCache HashSpec)
    (index : Fin (2 ^ subtreeHeight)) (signature : XmssSignature)
    (message publicSeed : Digest) (address : Address) (step : Fin subtreeHeight) :
    QueriesUnder cache
      (SLHDSA.SHAKE128s.Merkle.publicKeyFromSignature (m := OracleComp HashSpec) index signature
        message publicSeed address)
      (PathEntry.pathInput publicSeed (SLHDSA.SHAKE128s.Merkle.nodeAddress address) index.val
        (Extraction.Merkle.siblings signature)
        (BinaryPath.value
          (PathEntry.pathCombine cache publicSeed (SLHDSA.SHAKE128s.Merkle.nodeAddress address))
          index.val
          (@SLHDSA.SHAKE128s.Wots.publicKeyFromSignature Id _ (CacheReplay.replayQuery cache)
            signature.wots message publicSeed
            (SLHDSA.SHAKE128s.Merkle.wotsAddress address index.val))
          (Extraction.Merkle.siblings signature) step.val)
        step) := by
  rw [merkle_eq_wots_bind_fold]
  refine queriesUnder_bind_right cache _ _ _ ?_
  rw [show (simulateQ (CacheReplay.replay cache)
      (SLHDSA.SHAKE128s.Wots.publicKeyFromSignature (m := OracleComp HashSpec) signature.wots
        message publicSeed (SLHDSA.SHAKE128s.Merkle.wotsAddress address index.val)) :
        Id Digest) =
      @SLHDSA.SHAKE128s.Wots.publicKeyFromSignature Id _ (CacheReplay.replayQuery cache)
        signature.wots message publicSeed
        (SLHDSA.SHAKE128s.Merkle.wotsAddress address index.val) from
    @VerifierNaturality.wots_simulate Id Id.instMonad _ (CacheReplay.replay cache)
      (CacheReplay.replayQuery cache) (replay_agrees cache) _ _ _ _]
  exact PathEntry.queriesUnder_pathInput cache publicSeed _ index.val _ _ step

/-! ## The honest endpoints are the graph's chain tops -/

/-- The extraction's endpoints of the *canonical* WOTS signature are the canonical graph's
chain-top cells: advancing from the signed digit to the top is advancing from the derived
secret all the way. -/
theorem endpoints_sign_eq_cells (cache : QueryCache HashSpec)
    (secretSeed publicSeed message : Digest) (key : WotsKey) :
    Extraction.Wots.endpoints (CacheReplay.replayQuery cache)
        (@SLHDSA.SHAKE128s.Wots.sign Id Id.instMonad (CacheReplay.replayQuery cache) message
          secretSeed publicSeed key.address)
        message publicSeed key.address =
      fun chainIndex => value (CacheReplay.replayQuery cache) secretSeed publicSeed
        (.structural (.wotsHash key chainIndex ⟨w - 2, by decide⟩)) := by
  funext chainIndex
  have hdigit : (Checksum.encode message chainIndex).val < w :=
    (Checksum.encode message chainIndex).isLt
  have hsplit : (Checksum.encode message chainIndex).val +
      (w - 1 - (Checksum.encode message chainIndex).val) = w - 1 := by
    simp only [w, winternitzBits] at hdigit ⊢
    omega
  have htop : value (CacheReplay.replayQuery cache) secretSeed publicSeed
      (.structural (.wotsHash key chainIndex ⟨w - 2, by decide⟩)) =
      @SLHDSA.SHAKE128s.Wots.chain Id Id.instMonad (CacheReplay.replayQuery cache) publicSeed
        { key.address with chainOrHeight := BitVec.ofNat 32 chainIndex.val } 0 (w - 1)
        (@Hashing.derive Id Id.instMonad (CacheReplay.replayQuery cache) publicSeed secretSeed
          (SLHDSA.SHAKE128s.Wots.secretAddress key.address chainIndex)) := by
    have h := @value_wotsPosition (CacheReplay.replayQuery cache) secretSeed publicSeed key
      chainIndex ⟨w - 1, by decide⟩
    rwa [show wotsPosition key chainIndex ⟨w - 1, by decide⟩ =
      .wotsHash key chainIndex ⟨w - 2, by decide⟩ from by
        simp only [wotsPosition, w, winternitzBits]; rfl] at h
  rw [htop]
  simp only [Extraction.Wots.endpoints]
  rw [show (@SLHDSA.SHAKE128s.Wots.sign Id Id.instMonad (CacheReplay.replayQuery cache) message
        secretSeed publicSeed key.address) chainIndex =
      @SLHDSA.SHAKE128s.Wots.chain Id Id.instMonad (CacheReplay.replayQuery cache) publicSeed
        { key.address with chainOrHeight := BitVec.ofNat 32 chainIndex.val } 0
        (Checksum.encode message chainIndex).val
        (@Hashing.derive Id Id.instMonad (CacheReplay.replayQuery cache) publicSeed secretSeed
          (SLHDSA.SHAKE128s.Wots.secretAddress key.address chainIndex)) from by
      rw [@wots_sign_cells (CacheReplay.replayQuery cache) message secretSeed publicSeed key]
      exact @value_wotsPosition (CacheReplay.replayQuery cache) secretSeed publicSeed key
        chainIndex (Checksum.encode message chainIndex)]
  have hadd := @Correctness.Wots.chain_add (CacheReplay.replayQuery cache) publicSeed
    { key.address with chainOrHeight := BitVec.ofNat 32 chainIndex.val } 0
    (Checksum.encode message chainIndex).val
    (w - 1 - (Checksum.encode message chainIndex).val)
    (@Hashing.derive Id Id.instMonad (CacheReplay.replayQuery cache) publicSeed secretSeed
      (SLHDSA.SHAKE128s.Wots.secretAddress key.address chainIndex))
  rw [hsplit, Nat.zero_add] at hadd
  exact hadd.symm

/-! ## Early chain reads -/

/-- The verifier reaches, through `reach`, the canonical input of a WOTS chain step whose
incoming honest value lies strictly below the position the key's signature releases. -/
@[expose] def EarlyChainRead (reach : Bytes → Prop) (publicSeed : Digest) (cells : Cells) :
    Prop :=
  ∃ (key : WotsKey) (chainIndex : Fin chains) (step : Fin (w - 1)),
    step.val < CanonicalAvailability.revealedOf cells key chainIndex ∧
      reach (CanonicalAvailability.inputOf publicSeed
        (CanonicalAvailability.wotsHashNode key chainIndex step)
        (cells (CanonicalAvailability.wotsHashNode key chainIndex step).child))

/-- **A chain collision below the released digit is followed by an early chain read.** The
collision joins the honest chain, so the next step of the verifier's chain consults the honest
value at the next position, which the key's signature has not disclosed. -/
theorem earlyChainRead_of_chainBranch (secretSeed publicSeed : Digest)
    (cache : QueryCache HashSpec) (location : Tree) (leaf : SLHDSA.SHAKE128s.Hypertree.LeafIndex)
    (message : Digest) (xsig : XmssSignature) (reach : Bytes → Prop)
    (hreach : ∀ probe, QueriesUnder cache
      (SLHDSA.SHAKE128s.Merkle.publicKeyFromSignature (m := OracleComp HashSpec) leaf xsig
        message publicSeed location.address) probe → reach probe)
    (chainIndex : Fin chains) (offset : Nat)
    (hcollision : Wots.ChainCollision (CacheReplay.replayQuery cache) publicSeed
      { (⟨location, leaf⟩ : WotsKey).address with chainOrHeight := BitVec.ofNat 32 chainIndex.val }
      (Checksum.encode message chainIndex).val (xsig.wots chainIndex)
      (@SLHDSA.SHAKE128s.Wots.sign Id _ (CacheReplay.replayQuery cache) message secretSeed
        publicSeed (⟨location, leaf⟩ : WotsKey).address chainIndex) offset)
    (hearly : (Checksum.encode message chainIndex).val + offset + 1 <
      CanonicalAvailability.revealedOf
        (value (CacheReplay.replayQuery cache) secretSeed publicSeed) ⟨location, leaf⟩
        chainIndex) :
    EarlyChainRead reach publicSeed
      (value (CacheReplay.replayQuery cache) secretSeed publicSeed) := by
  let H := CacheReplay.replayQuery cache
  let key : WotsKey := ⟨location, leaf⟩
  let address := { key.address with chainOrHeight := BitVec.ofNat 32 chainIndex.val }
  let digit := (Checksum.encode message chainIndex).val
  have hrevealed := CanonicalAvailability.revealedOf_le
    (value H secretSeed publicSeed) key chainIndex
  have hstep : digit + offset + 1 < w - 1 := lt_of_lt_of_le hearly hrevealed
  have hoffset : offset + 1 < w - 1 - digit := by omega
  refine ⟨key, chainIndex, ⟨digit + offset + 1, hstep⟩, hearly, ?_⟩
  have hq := hreach _ (queriesUnder_merkle_wots cache leaf xsig message publicSeed
    location.address _ (queriesUnder_wots_chain cache xsig.wots message publicSeed
      (SLHDSA.SHAKE128s.Merkle.wotsAddress location.address leaf.val) chainIndex (offset + 1)
      hoffset))
  -- The verifier's chain value one step past the collision is the honest one.
  have hsecret := @Extraction.WotsPreimage.sign_eq_chain H message secretSeed publicSeed
    key.address chainIndex
  have hjoin : @SLHDSA.SHAKE128s.Wots.chain Id _ H publicSeed address digit (offset + 1)
      (xsig.wots chainIndex) =
      @SLHDSA.SHAKE128s.Wots.chain Id _ H publicSeed address 0 (digit + offset + 1)
        (@Hashing.derive Id _ H publicSeed secretSeed
          (SLHDSA.SHAKE128s.Wots.secretAddress key.address chainIndex)) := by
    rw [@Correctness.Wots.chain_add H, SLHDSA.SHAKE128s.Wots.chain_one, hcollision.2,
      ← SLHDSA.SHAKE128s.Wots.chain_one,
      ← @Correctness.Wots.chain_add H, hsecret]
    have hadd := @Correctness.Wots.chain_add H publicSeed address 0 digit (offset + 1)
      (@Hashing.derive Id _ H publicSeed secretSeed
        (SLHDSA.SHAKE128s.Wots.secretAddress key.address chainIndex))
    rw [Nat.zero_add, ← Nat.add_assoc] at hadd
    exact hadd.symm
  have hcell : value H secretSeed publicSeed
      (CanonicalAvailability.wotsHashNode key chainIndex ⟨digit + offset + 1, hstep⟩).child =
      @SLHDSA.SHAKE128s.Wots.chain Id _ H publicSeed address digit (offset + 1)
        (xsig.wots chainIndex) := by
    rw [hjoin]
    exact @value_wotsPosition H secretSeed publicSeed key chainIndex _
  rw [hcell]
  exact hq

/-! ## A layer collision is charged -/

/-- **Each of the three shapes of a layer collision is a deviating collision at an available
parent, or an early chain read.** -/
theorem availableDeviatingCollision_or_earlyChainRead_of_layerCollision {α : Type}
    (secretSeed publicSeed : Digest) (cache : QueryCache HashSpec)
    (location : Tree) (leaf : SLHDSA.SHAKE128s.Hypertree.LeafIndex) (message : Digest)
    (xsig : XmssSignature) (reach : Bytes → Prop)
    (hcached : ∀ probe, QueriesUnder cache
      (SLHDSA.SHAKE128s.Merkle.publicKeyFromSignature (m := OracleComp HashSpec) leaf xsig
        message publicSeed location.address) probe → cache probe ≠ none)
    (hreach : ∀ probe, QueriesUnder cache
      (SLHDSA.SHAKE128s.Merkle.publicKeyFromSignature (m := OracleComp HashSpec) leaf xsig
        message publicSeed location.address) probe → reach probe)
    (hcollision : Extraction.Hypertree.LayerCollision (CacheReplay.replayQuery cache)
      secretSeed publicSeed message location.layer.val location.tree.val leaf xsig)
    (result : α × QueryCache HashSpec) (hcache : result.2 = cache) :
    CollisionToDeviating.AvailableDeviatingCollision publicSeed
        (value (CacheReplay.replayQuery cache) secretSeed publicSeed) result ∨
      EarlyChainRead reach publicSeed
        (value (CacheReplay.replayQuery cache) secretSeed publicSeed) := by
  rcases hcollision with ⟨j, hj, hpath⟩ | hcompression | ⟨chainIndex, offset, hoffset, hchain⟩
  · -- A collision on the authentication path.
    refine Or.inl ?_
    obtain ⟨output, hout⟩ := Option.ne_none_iff_exists'.mp
      (hcached _ (queriesUnder_merkle_path cache leaf xsig message publicSeed location.address
        ⟨j, hj⟩))
    have hbound : leaf.val / 2 ^ (j + 1) < 2 ^ (subtreeHeight - (j + 1)) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (j + 1)), ← pow_add,
        show subtreeHeight - (j + 1) + (j + 1) = subtreeHeight from by omega]
      exact leaf.isLt
    exact MerkleCharge.availableDeviatingCollision_of_pathBranch secretSeed publicSeed cache
      location leaf.val leaf.isLt _ (Extraction.Merkle.siblings xsig) ⟨j, hj⟩ hpath result output
      hcache hbound hout
  · -- A collision at the WOTS public-key compression.
    obtain ⟨output, hout⟩ := Option.ne_none_iff_exists'.mp
      (hcached _ (queriesUnder_merkle_wots cache leaf xsig message publicSeed location.address _
        (queriesUnder_wots_compression cache xsig.wots message publicSeed
          (SLHDSA.SHAKE128s.Merkle.wotsAddress location.address leaf.val))))
    obtain ⟨hinputs, hjoins⟩ := hcompression
    refine Or.inl (WotsCharge.availableDeviatingCollision_of_compressionCollision_canonical
        secretSeed publicSeed cache ⟨location, leaf⟩ _ ?_ ?_ result output hcache hout)
    · rw [← endpoints_sign_eq_cells cache secretSeed publicSeed message ⟨location, leaf⟩]
      exact hinputs
    · rw [← endpoints_sign_eq_cells cache secretSeed publicSeed message ⟨location, leaf⟩]
      exact hjoins
  · -- A collision inside one of the WOTS chains: at an available step, or below the release.
    by_cases hreleased : CanonicalAvailability.revealedOf
        (value (CacheReplay.replayQuery cache) secretSeed publicSeed) ⟨location, leaf⟩
        chainIndex ≤ (Checksum.encode message chainIndex).val + offset + 1
    swap
    · exact Or.inr (earlyChainRead_of_chainBranch secretSeed publicSeed cache location leaf
        message xsig reach hreach chainIndex offset hchain (Nat.lt_of_not_le hreleased))
    have hdigit := (Checksum.encode message chainIndex).isLt
    have hposition : (Checksum.encode message chainIndex).val + offset < w - 1 := by
      simp only [w, winternitzBits] at hdigit hoffset ⊢
      omega
    obtain ⟨output, hout⟩ := Option.ne_none_iff_exists'.mp
      (hcached _ (queriesUnder_merkle_wots cache leaf xsig message publicSeed location.address _
        (queriesUnder_wots_chain cache xsig.wots message publicSeed
          (SLHDSA.SHAKE128s.Merkle.wotsAddress location.address leaf.val) chainIndex offset
          hoffset)))
    exact Or.inl (WotsCharge.availableDeviatingCollision_of_chainBranch secretSeed publicSeed
      message cache ⟨location, leaf⟩ chainIndex (xsig.wots chainIndex) offset hoffset hchain result
      output hcache hposition hout hreleased)

/-! ## WOTS residue in the hypertree -/

/-- The one-wayness residue of a hypertree fault: some layer's WOTS signature is the honest
signature of a message differing from the honest input threaded into that layer. The recursion
mirrors `Extraction.HypertreeChain.HypertreeFault`'s own, so the signature at each layer is
still the component the forgery supplied and the message is still the one that layer was fed.
-/
@[expose] def WotsResidue (hash : HasQuery HashSpec Id)
    (secretSeed publicSeed : Digest) :
    (remaining : Nat) → (Fin remaining → XmssSignature) → (layer tree : Nat) →
      SLHDSA.SHAKE128s.Hypertree.LeafIndex → (message expectedInput : Digest) → Prop
  | 0, _, _, _, _, _, _ => False
  | remaining + 1, signatures, layer, tree, leaf, message, expectedInput =>
    ((signatures 0).wots = SLHDSA.SHAKE128s.Wots.sign (m := Id) message secretSeed publicSeed
        (Extraction.Hypertree.wotsAddress layer tree leaf) ∧ message ≠ expectedInput) ∨
    WotsResidue hash secretSeed publicSeed remaining (fun i => signatures i.succ) (layer + 1)
      (tree / 2 ^ subtreeHeight) (SLHDSA.SHAKE128s.Hypertree.nextLeaf tree)
      (SLHDSA.SHAKE128s.Merkle.publicKeyFromSignature (m := Id) leaf (signatures 0) message
        publicSeed (SLHDSA.SHAKE128s.Hypertree.address layer tree))
      (Extraction.HypertreeChain.honestNode hash secretSeed publicSeed layer tree)

/-! ## Classification of hypertree faults

The induction walks down the segment exactly as `HypertreeFault` does. At each layer the
collision case is discharged by `availableDeviatingCollision_or_earlyChainRead_of_layerCollision`,
reaching the layer's own queries through `HypertreeDispatch.queriesUnder_rootFromSignature_head`;
the WOTS case is kept; and the remaining case steps over the layer, which advances the message to
this layer's replayed root — the same value `HypertreeFault` threads, by the naturality of
`Merkle.publicKeyFromSignature`.

The layer and tree indices have to be *bounded* for the collision case: the charges are
indexed by `CanonicalGraph.Tree`, whose coordinates are `Fin layers` and
`Fin (2 ^ (totalHeight - subtreeHeight))`, while `HypertreeFault` carries bare naturals. Both
bounds are preserved by the step — the layer rises by one against a fixed total, the tree
index only shrinks — and both hold at the call `HypertreeDispatch.cases_of_accepted` makes,
where the segment is all `layers` layers and the tree index comes from a `TreeIndex`. -/

/-- **A hypertree fault is a charged structural collision at an available parent, an early chain
read, or a WOTS one-wayness residue.** The early read is reached through any `reach` that every
query of the segment's verification satisfies. -/
theorem availableDeviatingCollision_or_earlyChainRead_or_residue_of_fault {α : Type}
    (secretSeed publicSeed : Digest) (cache : QueryCache HashSpec) (reach : Bytes → Prop) :
    ∀ (remaining : Nat) (signatures : Fin remaining → XmssSignature) (layer tree : Nat)
      (leaf : SLHDSA.SHAKE128s.Hypertree.LeafIndex) (message expectedInput : Digest),
      layer + remaining ≤ layers → tree < 2 ^ (totalHeight - subtreeHeight) →
      (∀ probe, QueriesUnder cache
        (SLHDSA.SHAKE128s.Hypertree.rootFromSignature (m := OracleComp HashSpec) publicSeed
          remaining signatures layer tree leaf message) probe → cache probe ≠ none ∧ reach probe) →
      ∀ result : α × QueryCache HashSpec, result.2 = cache →
      Extraction.HypertreeChain.HypertreeFault (CacheReplay.replayQuery cache) secretSeed
        publicSeed remaining signatures layer tree leaf message expectedInput →
      CollisionToDeviating.AvailableDeviatingCollision publicSeed
          (value (CacheReplay.replayQuery cache) secretSeed publicSeed) result ∨
        EarlyChainRead reach publicSeed
          (value (CacheReplay.replayQuery cache) secretSeed publicSeed) ∨
        WotsResidue (CacheReplay.replayQuery cache) secretSeed publicSeed remaining signatures
          layer tree leaf message expectedInput := by
  intro remaining
  induction remaining with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ hfault
    exact hfault.elim
  | succ remaining ih =>
    intro signatures layer tree leaf message expectedInput hlayer htree hcached result hcache
      hfault
    unfold Extraction.HypertreeChain.HypertreeFault at hfault
    rcases hfault with hcollision | hwots | hrest
    · have hhead := fun probe hprobe => hcached probe
        (@HypertreeDispatch.queriesUnder_rootFromSignature_head cache publicSeed remaining
          signatures layer tree leaf message probe hprobe)
      rcases availableDeviatingCollision_or_earlyChainRead_of_layerCollision secretSeed publicSeed
          cache ⟨⟨layer, by omega⟩, ⟨tree, htree⟩⟩ leaf message (signatures 0) reach
          (fun probe hprobe => (hhead probe hprobe).1) (fun probe hprobe => (hhead probe hprobe).2)
          hcollision result hcache with hdev | hearly
      · exact Or.inl hdev
      · exact Or.inr (Or.inl hearly)
    · exact Or.inr (Or.inr (Or.inl hwots))
    · have hstep : ∀ probe, QueriesUnder cache
          (SLHDSA.SHAKE128s.Hypertree.rootFromSignature (m := OracleComp HashSpec) publicSeed
            remaining (fun i => signatures i.succ) (layer + 1) (tree / 2 ^ subtreeHeight)
            (SLHDSA.SHAKE128s.Hypertree.nextLeaf tree)
            (@SLHDSA.SHAKE128s.Merkle.publicKeyFromSignature Id Id.instMonad
              (CacheReplay.replayQuery cache) leaf (signatures 0) message publicSeed
              (SLHDSA.SHAKE128s.Hypertree.address layer tree))) probe →
            cache probe ≠ none ∧ reach probe := by
        intro probe hprobe
        refine hcached probe (@HypertreeDispatch.queriesUnder_rootFromSignature_tail
          cache publicSeed remaining signatures layer tree leaf
          message probe ?_)
        rwa [@VerifierNaturality.merkle_simulate Id Id.instMonad _ (CacheReplay.replay cache)
          (CacheReplay.replayQuery cache) (replay_agrees cache) leaf (signatures 0) message
          publicSeed (SLHDSA.SHAKE128s.Hypertree.address layer tree)]
      rcases ih (fun i => signatures i.succ) (layer + 1) (tree / 2 ^ subtreeHeight)
        (SLHDSA.SHAKE128s.Hypertree.nextLeaf tree) _ _ (by omega)
        (lt_of_le_of_lt (Nat.div_le_self _ _) htree) hstep result hcache hrest with
          hdev | hearly | hres
      · exact Or.inl hdev
      · exact Or.inr (Or.inl hearly)
      · exact Or.inr (Or.inr (Or.inr hres))

/-- **The fault of a whole hypertree signature is charged.** The two bounds hold at the top of
the hypertree, which is the only place `HypertreeDispatch.cases_of_accepted` produces a fault:
the segment is all `layers` layers, and the tree index is a `TreeIndex`. -/
theorem availableDeviatingCollision_or_earlyChainRead_or_residue_of_top_fault {α : Type}
    (secretSeed publicSeed : Digest) (cache : QueryCache HashSpec) (reach : Bytes → Prop)
    (signature : HypertreeSignature) (tree : SLHDSA.SHAKE128s.Hypertree.TreeIndex)
    (leaf : SLHDSA.SHAKE128s.Hypertree.LeafIndex) (message expectedInput : Digest)
    (hcached : ∀ probe, QueriesUnder cache
      (SLHDSA.SHAKE128s.Hypertree.rootFromSignature (m := OracleComp HashSpec) publicSeed layers
        signature 0 tree.toNat leaf message) probe → cache probe ≠ none ∧ reach probe)
    (result : α × QueryCache HashSpec) (hcache : result.2 = cache)
    (hfault : Extraction.HypertreeChain.HypertreeFault (CacheReplay.replayQuery cache)
      secretSeed publicSeed layers signature 0 tree.toNat leaf message expectedInput) :
    CollisionToDeviating.AvailableDeviatingCollision publicSeed
        (value (CacheReplay.replayQuery cache) secretSeed publicSeed) result ∨
      EarlyChainRead reach publicSeed
        (value (CacheReplay.replayQuery cache) secretSeed publicSeed) ∨
      WotsResidue (CacheReplay.replayQuery cache) secretSeed publicSeed layers signature 0
        tree.toNat leaf message expectedInput :=
  availableDeviatingCollision_or_earlyChainRead_or_residue_of_fault secretSeed publicSeed cache
      reach layers signature 0
    tree.toNat leaf message expectedInput (by omega) tree.isLt hcached result hcache hfault

end SLHDSA.SHAKE128s.FaultCharge
