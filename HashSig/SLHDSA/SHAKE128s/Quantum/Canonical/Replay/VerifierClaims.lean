/-
Copyright (c) 2026 Tom Wambsgans. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans
-/

module

public import HashSig.SLHDSA.SHAKE128s.Proof.Extraction.Fors
public import HashSig.SLHDSA.SHAKE128s.Proof.HypertreeDispatch
public import HashSig.SLHDSA.SHAKE128s.Proof.VerifierNaturality
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Availability

/-!
# Canonical claims queried by the SHAKE-128s verifier

Replay gives the digest and FORS public key that determine the verifier's hypertree path.
The verifier hashes every submitted FORS secret and starts each nonempty WOTS recovery
chain by hashing the submitted chain value at its encoded digit. These queries identify the
canonical graph cells claimed by the signature.
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.SHAKE128s

namespace VerifierProbes

open CacheReplay

/-- The message digest the verifier reads when executed against a fixed cache. -/
@[expose] def digestOf (cache : QueryCache HashSpec) (pk : PublicKey) (message : Bytes)
    (parsed : Signature) : HashOutput :=
  @Hashing.messageDigest Id (replayQuery cache) parsed.randomizer pk message

/-- The FORS public key recovered by the verifier when executed against a fixed cache. -/
@[expose] def forsKeyOf (cache : QueryCache HashSpec) (pk : PublicKey) (message : Bytes)
    (parsed : Signature) : Digest :=
  @Fors.publicKeyFromSignature Id Id.instMonad (replayQuery cache) parsed.fors
    (MessageDigest.forsIndices (digestOf cache pk message parsed)) pk.seed
    (Scheme.forsAddress (digestOf cache pk message parsed))

/-- Interpreting a hash call with the replay handler returns the fixed cache answer. -/
theorem replay_agrees (cache : QueryCache HashSpec) (input : Bytes) :
    replay cache input = (@query _ HashSpec Id (replayQuery cache) input : Id HashOutput) := rfl

/-- Simulating the verifier's first computation yields its replayed message digest. -/
theorem simulateQ_messageDigest (cache : QueryCache HashSpec) (pk : PublicKey)
    (message : Bytes) (parsed : Signature) :
    (simulateQ (replay cache)
      (Hashing.messageDigest (m := OracleComp HashSpec) parsed.randomizer pk message) :
        Id HashOutput) = digestOf cache pk message parsed := rfl

/-- After framing and parsing, the wire verifier runs the digest, FORS and hypertree checks. -/
theorem verify_of_frame (pk : PublicKey) (request : Message) (wire message : Bytes)
    (parsed : Signature) (hframe : request.frame = some message)
    (hparsed : Signature.fromBytes? wire = some parsed) :
    (Scheme.verify (m := OracleComp HashSpec) pk request wire) = (do
      let digest ← Hashing.messageDigest parsed.randomizer pk message
      let key ← Fors.publicKeyFromSignature parsed.fors (MessageDigest.forsIndices digest)
        pk.seed (Scheme.forsAddress digest)
      Hypertree.verify key parsed.hypertree pk (MessageDigest.treeIndex digest)
        (MessageDigest.leafIndex digest).toFin : OracleComp HashSpec Bool) := by
  simp only [Scheme.verify, SignatureAlg.SigningView.Encoding.verify, hframe, hparsed,
    Scheme.verifyInternal_components]

/-- The verifier reaches its message digest computation. -/
theorem queriesUnder_verify_digest (cache : QueryCache HashSpec) (pk : PublicKey)
    (request : Message) (wire message : Bytes) (parsed : Signature)
    (hframe : request.frame = some message) (hparsed : Signature.fromBytes? wire = some parsed)
    (probe : Bytes) (hquery : QueriesUnder cache
      (Hashing.messageDigest (m := OracleComp HashSpec) parsed.randomizer pk message) probe) :
    QueriesUnder cache (Scheme.verify (m := OracleComp HashSpec) pk request wire) probe := by
  rw [verify_of_frame pk request wire message parsed hframe hparsed]
  exact queriesUnder_bind cache _ _ probe hquery

/-- The verifier reaches its FORS recovery at the replayed message digest. -/
theorem queriesUnder_verify_fors (cache : QueryCache HashSpec) (pk : PublicKey)
    (request : Message) (wire message : Bytes) (parsed : Signature)
    (hframe : request.frame = some message) (hparsed : Signature.fromBytes? wire = some parsed)
    (probe : Bytes) (hquery : QueriesUnder cache
      (Fors.publicKeyFromSignature (m := OracleComp HashSpec) parsed.fors
        (MessageDigest.forsIndices (digestOf cache pk message parsed)) pk.seed
        (Scheme.forsAddress (digestOf cache pk message parsed))) probe) :
    QueriesUnder cache (Scheme.verify (m := OracleComp HashSpec) pk request wire) probe := by
  rw [verify_of_frame pk request wire message parsed hframe hparsed]
  refine queriesUnder_bind_right cache _ _ probe ?_
  rw [simulateQ_messageDigest]
  exact queriesUnder_bind cache _ _ probe hquery

/-- The verifier reaches its hypertree recovery at the replayed digest and FORS public key. -/
theorem queriesUnder_verify_hypertree (cache : QueryCache HashSpec) (pk : PublicKey)
    (request : Message) (wire message : Bytes) (parsed : Signature)
    (hframe : request.frame = some message) (hparsed : Signature.fromBytes? wire = some parsed)
    (probe : Bytes) (hquery : QueriesUnder cache
      (Hypertree.rootFromSignature (m := OracleComp HashSpec) pk.seed layers parsed.hypertree 0
        (MessageDigest.treeIndex (digestOf cache pk message parsed)).toNat
        (MessageDigest.leafIndex (digestOf cache pk message parsed)).toFin
        (forsKeyOf cache pk message parsed)) probe) :
    QueriesUnder cache (Scheme.verify (m := OracleComp HashSpec) pk request wire) probe := by
  rw [verify_of_frame pk request wire message parsed hframe hparsed]
  refine queriesUnder_bind_right cache _ _ probe ?_
  rw [simulateQ_messageDigest]
  refine queriesUnder_bind_right cache _ _ probe ?_
  rw [@VerifierNaturality.fors_simulate Id Id.instMonad _ (replay cache)
    (replayQuery cache) (replay_agrees cache)]
  exact queriesUnder_bind cache _ _ probe hquery

/-- Each component in a finite sequence of computations is reached in order. -/
theorem queriesUnder_sequenceFin {α : Type} (cache : QueryCache HashSpec) :
    ∀ (size : Nat) (f : Fin size → OracleComp HashSpec α) (i : Fin size) (probe : Bytes),
      QueriesUnder cache (f i) probe → QueriesUnder cache (sequenceFin size f) probe := by
  intro size
  induction size with
  | zero => intro _ i; exact Fin.elim0 i
  | succ size ih =>
    intro f i probe hquery
    induction i using Fin.cases with
    | zero => exact queriesUnder_bind cache _ _ probe hquery
    | succ j =>
      refine queriesUnder_bind_right cache (f 0) _ probe ?_
      exact queriesUnder_bind cache _ _ probe (ih (fun i => f i.succ) j probe hquery)

/-- Each FORS tree recovery hashes the leaf secret submitted for that tree. -/
theorem queriesUnder_fors_leaf (cache : QueryCache HashSpec) (signature : ForsSignature)
    (indices : Fors.Indices) (publicSeed : Digest) (address : Address) (i : Fin forsTrees) :
    QueriesUnder cache
      (Fors.publicKeyFromSignature (m := OracleComp HashSpec) signature indices publicSeed address)
      (Hashing.tweakableInput publicSeed
        (Fors.nodeAddress address 0 (Extraction.Fors.leafIndex indices i))
        (bytesBE n (signature i).secret)) := by
  unfold Fors.publicKeyFromSignature
  apply queriesUnder_bind
  apply queriesUnder_sequenceFin cache _ _ i
  exact queriesUnder_tweakable cache _ _ _ _

end VerifierProbes

namespace WotsResidueReduction

/-- The layer reached after the given number of recovery steps. -/
@[expose] def layerAt (layer : Nat) : Nat → Nat
  | 0 => layer
  | i + 1 => layerAt (layer + 1) i

/-- The subtree index reached after the given number of recovery steps. -/
@[expose] def treeAt (tree : Nat) : Nat → Nat
  | 0 => tree
  | i + 1 => treeAt (tree / 2 ^ subtreeHeight) i

/-- The next key's XMSS leaf at each step along the hypertree recovery. -/
@[expose] def leafAt (leaf : Hypertree.LeafIndex) (tree : Nat) : Nat → Hypertree.LeafIndex
  | 0 => leaf
  | i + 1 => leafAt (Hypertree.nextLeaf tree) (tree / 2 ^ subtreeHeight) i

/-- The layer increases by one at each step. -/
theorem layerAt_eq (layer : Nat) : ∀ i : Nat, layerAt layer i = layer + i := by
  intro i
  induction i generalizing layer with
  | zero => rfl
  | succ i ih =>
    rw [layerAt, ih (layer + 1)]
    omega

/-- A subtree index never increases when moving up the hypertree. -/
theorem treeAt_le (tree : Nat) : ∀ i : Nat, treeAt tree i ≤ tree := by
  intro i
  induction i generalizing tree with
  | zero => exact Nat.le_refl tree
  | succ i ih => exact (ih (tree / 2 ^ subtreeHeight)).trans (Nat.div_le_self _ _)

/-- The canonical message the key at the indicated hypertree layer signs. -/
@[expose] def revealedAt (hash : HasQuery HashSpec Id)
    (secretSeed publicSeed expectedInput : Digest) (layer tree : Nat) : Nat → Digest
  | 0 => expectedInput
  | i + 1 => revealedAt hash secretSeed publicSeed
      (Extraction.HypertreeChain.honestNode hash secretSeed publicSeed layer tree) (layer + 1)
      (tree / 2 ^ subtreeHeight) i

/-- The input message to the indicated hypertree layer, recovered from the lower layers
of the submitted signature. -/
@[expose] def forgedAt (hash : HasQuery HashSpec Id) (publicSeed : Digest) :
    (remaining : Nat) → (Fin remaining → XmssSignature) → (layer tree : Nat) →
      Hypertree.LeafIndex → Digest → Nat → Digest
  | 0, _, _, _, _, message, _ => message
  | _ + 1, _, _, _, _, message, 0 => message
  | remaining + 1, signatures, layer, tree, leaf, message, i + 1 =>
    forgedAt hash publicSeed remaining (fun j => signatures j.succ) (layer + 1)
      (tree / 2 ^ subtreeHeight) (Hypertree.nextLeaf tree)
      (Merkle.publicKeyFromSignature (m := Id) leaf (signatures 0) message
        publicSeed (Hypertree.address layer tree)) i

end WotsResidueReduction

namespace ClaimedProbes

open CanonicalGraph WotsResidueReduction

/-- The earliest hash step available at a recovery digit, clamped at the last hash. -/
@[expose] def clampStep (digit : Nat) : Fin (w - 1) :=
  ⟨min digit (w - 2), by
    have hw : 2 ≤ w := by decide
    omega⟩

/-- For a nonempty recovery chain, its first step is exactly the encoded digit. -/
theorem clampStep_val {digit : Nat} (hdigit : digit < w - 1) :
    (clampStep digit).val = digit := by
  apply min_eq_left
  omega

/-- The first hash-step coordinate of the recovered chain at each layer. -/
@[expose] def forgedSteps (hash : HasQuery HashSpec Id)
    (publicSeed : Digest) (signature : Signature) (tree : Nat)
    (leaf : Hypertree.LeafIndex) (forsKey : Digest) : Fin layers → Fin chains → Fin (w - 1) :=
  fun layer chain =>
    let message := forgedAt hash publicSeed layers signature.hypertree 0 tree leaf forsKey layer.val
    clampStep (Checksum.encode message chain).val

/-- The WOTS key associated with the submitted hypertree signature at a layer. -/
@[expose] def forgedKey (tree : Fin (2 ^ (totalHeight - subtreeHeight)))
    (leaf : Hypertree.LeafIndex) (layer : Fin layers) : WotsKey :=
  ⟨⟨layer, ⟨treeAt tree.val layer.val,
      lt_of_le_of_lt (treeAt_le tree.val layer.val) tree.isLt⟩⟩,
    leafAt leaf tree.val layer.val⟩

/-- The WOTS key records the layer, subtree and leaf at its recovery step. -/
theorem forgedKey_coords (tree : Fin (2 ^ (totalHeight - subtreeHeight)))
    (leaf : Hypertree.LeafIndex) (layer : Fin layers) :
    (forgedKey tree leaf layer).tree.layer.val = layer.val ∧
      (forgedKey tree leaf layer).tree.tree.val = treeAt tree.val layer.val ∧
      (forgedKey tree leaf layer).leaf = leafAt leaf tree.val layer.val :=
  ⟨rfl, rfl, rfl⟩

end ClaimedProbes

namespace ClaimsQueried

open CacheReplay VerifierProbes WotsResidueReduction ClaimedProbes

/-- The verifier hashes the submitted FORS leaf secret at its canonical graph address. -/
theorem queriesUnder_verify_forsClaim (cache : QueryCache HashSpec) (pk : PublicKey)
    (request : Message) (wire message : Bytes) (parsed : Signature)
    (hframe : request.frame = some message) (hparsed : Signature.fromBytes? wire = some parsed)
    (tree : Fin forsTrees) :
    QueriesUnder cache (Scheme.verify (m := OracleComp HashSpec) pk request wire)
      (CanonicalAvailability.inputOf pk.seed
        (CanonicalAvailability.forsLeafNode
          (HonestProbes.forsKeyOf (digestOf cache pk message parsed))
          (CanonicalAvailability.forsIndex
            (MessageDigest.forsIndices (digestOf cache pk message parsed)) tree))
        (parsed.fors tree).secret) :=
  queriesUnder_verify_fors cache pk request wire message parsed hframe hparsed _
    (queriesUnder_fors_leaf cache parsed.fors _ pk.seed _ tree)

private theorem queriesUnder_wots_first (cache : QueryCache HashSpec) (signature : WotsSignature)
    (message publicSeed : Digest) (address : Address) (chain : Fin chains)
    (hdigit : (Checksum.encode message chain).val < w - 1) :
    QueriesUnder cache
      (Wots.publicKeyFromSignature (m := OracleComp HashSpec) signature message publicSeed address)
      (Hashing.tweakableInput publicSeed
        { { address with chainOrHeight := BitVec.ofNat 32 chain.val } with
          hashOrIndex := BitVec.ofNat 32 (Checksum.encode message chain).val }
        (bytesBE n (signature chain))) := by
  rw [Wots.publicKeyFromSignature_eq]
  refine queriesUnder_bind cache _ _ _ (queriesUnder_sequenceFin cache _ _ chain _ ?_)
  have hsteps : w - 1 - (Checksum.encode message chain).val =
      (w - 1 - (Checksum.encode message chain).val - 1) + 1 := by omega
  dsimp only
  rw [hsteps, Wots.chain_succ]
  exact queriesUnder_tweakable cache _ _ _ _

private theorem queriesUnder_root_chain (cache : QueryCache HashSpec) (publicSeed : Digest) :
    ∀ (remaining : Nat) (signatures : Fin remaining → XmssSignature) (layer tree : Nat)
      (leaf : Hypertree.LeafIndex) (message : Digest) (i : Fin remaining) (chain : Fin chains),
      (Checksum.encode (forgedAt (replayQuery cache) publicSeed remaining signatures layer tree
          leaf message i.val) chain).val < w - 1 →
      QueriesUnder cache
        (Hypertree.rootFromSignature (m := OracleComp HashSpec) publicSeed remaining signatures
          layer tree leaf message)
        (Hashing.tweakableInput publicSeed
          { { Merkle.wotsAddress (Hypertree.address (layerAt layer i.val) (treeAt tree i.val))
                (leafAt leaf tree i.val).val with chainOrHeight := BitVec.ofNat 32 chain.val } with
            hashOrIndex := BitVec.ofNat 32
              (Checksum.encode (forgedAt (replayQuery cache) publicSeed remaining signatures
                layer tree leaf message i.val) chain).val }
          (bytesBE n ((signatures i).wots chain))) := by
  intro remaining
  induction remaining with
  | zero => intro _ _ _ _ _ i; exact Fin.elim0 i
  | succ remaining ih =>
    intro signatures layer tree leaf message i chain hdigit
    induction i using Fin.cases with
    | zero =>
      refine HypertreeDispatch.queriesUnder_rootFromSignature_head cache publicSeed remaining
        signatures layer tree leaf message _ ?_
      exact queriesUnder_bind cache _ _ _ (queriesUnder_wots_first cache _ _ _ _ _ hdigit)
    | succ j =>
      refine HypertreeDispatch.queriesUnder_rootFromSignature_tail cache publicSeed remaining
        signatures layer tree leaf message _ ?_
      rw [@VerifierNaturality.merkle_simulate Id Id.instMonad _ (replay cache)
        (replayQuery cache) (replay_agrees cache)]
      exact ih (fun k => signatures k.succ) (layer + 1) (tree / 2 ^ subtreeHeight)
        (Hypertree.nextLeaf tree) _ j chain hdigit

/-- Below the final WOTS digit, the verifier's first chain hash queries the submitted WOTS value
at its canonical graph address. -/
theorem queriesUnder_verify_wotsClaim (cache : QueryCache HashSpec) (pk : PublicKey)
    (request : Message) (wire message : Bytes) (parsed : Signature)
    (hframe : request.frame = some message) (hparsed : Signature.fromBytes? wire = some parsed)
    (layer : Fin layers) (chain : Fin chains)
    (hdigit : (Checksum.encode (forgedAt (replayQuery cache) pk.seed layers parsed.hypertree 0
        (MessageDigest.treeIndex (digestOf cache pk message parsed)).toNat
        (MessageDigest.leafIndex (digestOf cache pk message parsed)).toFin
        (forsKeyOf cache pk message parsed) layer.val) chain).val < w - 1) :
    QueriesUnder cache (Scheme.verify (m := OracleComp HashSpec) pk request wire)
      (CanonicalAvailability.inputOf pk.seed
        (CanonicalAvailability.wotsHashNode
          (forgedKey (MessageDigest.treeIndex (digestOf cache pk message parsed)).toFin
            (MessageDigest.leafIndex (digestOf cache pk message parsed)).toFin layer) chain
          (forgedSteps (replayQuery cache) pk.seed parsed
            (MessageDigest.treeIndex (digestOf cache pk message parsed)).toNat
            (MessageDigest.leafIndex (digestOf cache pk message parsed)).toFin
            (forsKeyOf cache pk message parsed) layer chain))
        ((parsed.hypertree layer).wots chain)) := by
  have h := queriesUnder_root_chain cache pk.seed layers parsed.hypertree 0 _ _ _ layer chain hdigit
  have hstep : (forgedSteps (replayQuery cache) pk.seed parsed
      (MessageDigest.treeIndex (digestOf cache pk message parsed)).toNat
      (MessageDigest.leafIndex (digestOf cache pk message parsed)).toFin
      (forsKeyOf cache pk message parsed) layer chain).val =
      (Checksum.encode (forgedAt (replayQuery cache) pk.seed layers parsed.hypertree 0
        (MessageDigest.treeIndex (digestOf cache pk message parsed)).toNat
        (MessageDigest.leafIndex (digestOf cache pk message parsed)).toFin
        (forsKeyOf cache pk message parsed) layer.val) chain).val :=
    clampStep_val hdigit
  refine queriesUnder_verify_hypertree cache pk request wire message parsed hframe hparsed _ ?_
  rw [layerAt_eq, Nat.zero_add, ← hstep] at h
  exact h

end ClaimsQueried

end SLHDSA.SHAKE128s
