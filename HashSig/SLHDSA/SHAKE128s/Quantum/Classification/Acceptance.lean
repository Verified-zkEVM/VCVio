/-
Copyright (c) 2026 Tom Wambsgans. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Classification.FaultCharge
public import HashSig.SLHDSA.SHAKE128s.Quantum.Classification.ForsDispatch
public import HashSig.SLHDSA.SHAKE128s.Quantum.Classification.VerifierFORSQueries
public import HashSig.SLHDSA.SHAKE128s.Proof.GameBridge
public import HashSig.SLHDSA.SHAKE128s.Proof.HonestProbes

/-!
# An accepted signature under a fixed hash table

A verifier replay identifies either a deviating structural query at a parent available before
any signing, a verifier read of an honest WOTS chain value below the released digit, a WOTS
chain value at an earlier position than the honest signature disclosed, or the canonical FORS
and hypertree signature at the verified digest.
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.SHAKE128s.VerifierProbes

open CacheReplay Extraction CanonicalGraph

/-- Every input the verifier's hypertree recovery consults is in the final cache. -/
private theorem cached_hypertree_probe (cache initialCache : QueryCache HashSpec) (pk : PublicKey)
    (request : Message) (signature : Bytes) (message : Bytes) (parsed : Signature)
    (verified : Bool)
    (hframe : request.frame = some message)
    (hparsed : Signature.fromBytes? signature = some parsed)
    (hmem : (verified, cache) ∈ support ((simulateQ randomOracle
      (Scheme.verify (m := OracleComp HashSpec) pk request signature)).run initialCache)) :
    ∀ probe, QueriesUnder cache
      (SLHDSA.SHAKE128s.Hypertree.rootFromSignature (m := OracleComp HashSpec) pk.seed layers
        parsed.hypertree 0 (MessageDigest.treeIndex (digestOf cache pk message parsed)).toNat
        (MessageDigest.leafIndex (digestOf cache pk message parsed)).toFin
        (forsKeyOf cache pk message parsed)) probe → cache probe ≠ none :=
  fun probe hquery => cached_of_queriesUnder _ initialCache cache verified probe
    (queriesUnder_verify_hypertree cache pk request signature message parsed hframe hparsed probe
      hquery) hmem

/-- The FORS root compression's input is in the final cache. -/
private theorem cached_fors_compression_probe (cache initialCache : QueryCache HashSpec)
    (pk : PublicKey) (request : Message) (signature : Bytes) (message : Bytes)
    (parsed : Signature) (verified : Bool)
    (hframe : request.frame = some message)
    (hparsed : Signature.fromBytes? signature = some parsed)
    (hmem : (verified, cache) ∈ support ((simulateQ randomOracle
      (Scheme.verify (m := OracleComp HashSpec) pk request signature)).run initialCache)) :
    cache (Hashing.tweakableInput pk.seed
      (Extraction.Fors.rootAddress (Scheme.forsAddress (digestOf cache pk message parsed)))
      (digestArrayBytes (Extraction.Fors.recoveredRoot (CacheReplay.replayQuery cache)
        parsed.fors (MessageDigest.forsIndices (digestOf cache pk message parsed)) pk.seed
        (Scheme.forsAddress (digestOf cache pk message parsed))))) ≠ none :=
  cached_of_queriesUnder _ initialCache cache verified _
    (queriesUnder_verify_fors cache pk request signature message parsed hframe hparsed _
      (queriesUnder_fors_compression cache parsed.fors _ pk.seed _)) hmem

/-- Every FORS authentication-path input is in the final cache. -/
private theorem cached_fors_path_probe (cache initialCache : QueryCache HashSpec)
    (pk : PublicKey) (request : Message) (signature : Bytes) (message : Bytes)
    (parsed : Signature) (verified : Bool)
    (hframe : request.frame = some message)
    (hparsed : Signature.fromBytes? signature = some parsed)
    (hmem : (verified, cache) ∈ support ((simulateQ randomOracle
      (Scheme.verify (m := OracleComp HashSpec) pk request signature)).run initialCache))
    (i : Fin forsTrees) (step : Fin forsHeight) :
    cache (PathEntry.pathInput pk.seed
      (SLHDSA.SHAKE128s.Fors.nodeAddress (Scheme.forsAddress (digestOf cache pk message parsed)))
      (Extraction.Fors.leafIndex (MessageDigest.forsIndices (digestOf cache pk message parsed)) i)
      (Extraction.Fors.siblings parsed.fors i)
      (BinaryPath.value
        (PathEntry.pathCombine cache pk.seed (SLHDSA.SHAKE128s.Fors.nodeAddress
          (Scheme.forsAddress (digestOf cache pk message parsed))))
        (Extraction.Fors.leafIndex (MessageDigest.forsIndices (digestOf cache pk message parsed)) i)
        (Extraction.Fors.recoveredLeaf (CacheReplay.replayQuery cache) parsed.fors
          (MessageDigest.forsIndices (digestOf cache pk message parsed)) pk.seed
          (Scheme.forsAddress (digestOf cache pk message parsed)) i)
        (Extraction.Fors.siblings parsed.fors i) step.val) step) ≠ none :=
  cached_of_queriesUnder _ initialCache cache verified _
    (queriesUnder_verify_fors cache pk request signature message parsed hframe hparsed _
      (queriesUnder_fors_path cache parsed.fors _ pk.seed _ i step)) hmem

/-- Every revealed FORS secret's compression input is in the final cache. -/
private theorem cached_fors_leaf_probe (cache initialCache : QueryCache HashSpec)
    (pk : PublicKey) (request : Message) (signature : Bytes) (message : Bytes)
    (parsed : Signature) (verified : Bool)
    (hframe : request.frame = some message)
    (hparsed : Signature.fromBytes? signature = some parsed)
    (hmem : (verified, cache) ∈ support ((simulateQ randomOracle
      (Scheme.verify (m := OracleComp HashSpec) pk request signature)).run initialCache))
    (i : Fin forsTrees) :
    cache (Hashing.tweakableInput pk.seed
      (SLHDSA.SHAKE128s.Fors.nodeAddress (Scheme.forsAddress (digestOf cache pk message parsed)) 0
        (Extraction.Fors.leafIndex
          (MessageDigest.forsIndices (digestOf cache pk message parsed)) i))
      (bytesBE n (parsed.fors i).secret)) ≠ none :=
  cached_of_queriesUnder _ initialCache cache verified _
    (queriesUnder_verify_fors cache pk request signature message parsed hframe hparsed _
      (queriesUnder_fors_leaf cache parsed.fors _ pk.seed _ i)) hmem

/-- **A hypertree fault of a verified forgery is charged or leaves the WOTS residue.** -/
private theorem availableDeviatingCollision_or_earlyChainRead_or_residue_of_verified {α : Type}
    (secretSeed : Digest)
    (cache initialCache : QueryCache HashSpec) (pk : PublicKey) (request : Message)
    (signature : Bytes) (message : Bytes) (parsed : Signature) (verified : Bool)
    (expectedInput : Digest)
    (hframe : request.frame = some message)
    (hparsed : Signature.fromBytes? signature = some parsed)
    (hmem : (verified, cache) ∈ support ((simulateQ randomOracle
      (Scheme.verify (m := OracleComp HashSpec) pk request signature)).run initialCache))
    (result : α × QueryCache HashSpec) (hcache : result.2 = cache)
    (hfault : Extraction.HypertreeChain.HypertreeFault (CacheReplay.replayQuery cache)
      secretSeed pk.seed layers parsed.hypertree 0
      (MessageDigest.treeIndex (digestOf cache pk message parsed)).toNat
      (MessageDigest.leafIndex (digestOf cache pk message parsed)).toFin
      (forsKeyOf cache pk message parsed) expectedInput) :
    CollisionToDeviating.AvailableDeviatingCollision pk.seed
        (value (CacheReplay.replayQuery cache) secretSeed pk.seed) result ∨
      FaultCharge.EarlyChainRead
        (QueriesUnder cache (Scheme.verify (m := OracleComp HashSpec) pk request signature))
        pk.seed (value (CacheReplay.replayQuery cache) secretSeed pk.seed) ∨
      FaultCharge.WotsResidue (CacheReplay.replayQuery cache) secretSeed pk.seed layers
        parsed.hypertree 0 (MessageDigest.treeIndex (digestOf cache pk message parsed)).toNat
        (MessageDigest.leafIndex (digestOf cache pk message parsed)).toFin
        (forsKeyOf cache pk message parsed) expectedInput :=
  FaultCharge.availableDeviatingCollision_or_earlyChainRead_or_residue_of_top_fault secretSeed
      pk.seed cache _
    parsed.hypertree (MessageDigest.treeIndex (digestOf cache pk message parsed))
    (MessageDigest.leafIndex (digestOf cache pk message parsed)).toFin
    (forsKeyOf cache pk message parsed) expectedInput
    (fun probe hprobe => ⟨cached_hypertree_probe cache initialCache pk request signature message
      parsed verified hframe hparsed hmem probe hprobe,
      queriesUnder_verify_hypertree cache pk request signature message parsed hframe hparsed
        probe hprobe⟩)
    result hcache hfault

/-- **The verifier's FORS branch, pinning the whole signature.** Either a charged collision, or
the forgery's FORS part is the one the signer writes at that key — paths as well as secrets. -/
private theorem availableDeviatingCollision_or_canonical_of_verified {α : Type}
    (secretSeed : Digest)
    (cache initialCache : QueryCache HashSpec) (pk : PublicKey) (request : Message)
    (signature : Bytes) (message : Bytes) (parsed : Signature) (verified : Bool)
    (key : ForsKey)
    (hkeyAddress : key.address = Scheme.forsAddress (digestOf cache pk message parsed))
    (hframe : request.frame = some message)
    (hparsed : Signature.fromBytes? signature = some parsed)
    (hmem : (verified, cache) ∈ support ((simulateQ randomOracle
      (Scheme.verify (m := OracleComp HashSpec) pk request signature)).run initialCache))
    (result : α × QueryCache HashSpec) (hcache : result.2 = cache)
    (hkey : @SLHDSA.SHAKE128s.Fors.publicKeyFromSignature Id Id.instMonad
        (CacheReplay.replayQuery cache) parsed.fors
        (MessageDigest.forsIndices (digestOf cache pk message parsed)) pk.seed key.address =
      @Hashing.tweakable Id Id.instMonad (CacheReplay.replayQuery cache) pk.seed
        (Extraction.Fors.rootAddress key.address)
        (digestArrayBytes (Extraction.Fors.canonicalRoots (CacheReplay.replayQuery cache)
          secretSeed pk.seed key.address))) :
    CollisionToDeviating.AvailableDeviatingCollision pk.seed
        (value (CacheReplay.replayQuery cache) secretSeed pk.seed) result ∨
      parsed.fors = @SLHDSA.SHAKE128s.Fors.sign Id Id.instMonad (CacheReplay.replayQuery cache)
        (MessageDigest.forsIndices (digestOf cache pk message parsed)) secretSeed pk.seed
        key.address := by
  rcases Extraction.Fors.collision_or_eq_sign secretSeed pk.seed key.address _ parsed.fors hkey
    with hcollision | hcanonical
  · refine Or.inl (ForsDispatch.availableDeviatingCollision_of_forsCollision secretSeed pk.seed
      cache key _ parsed.fors hcollision result hcache ?_ ?_ ?_)
    · have hroots : (StructuralNode.forsRoots key).address =
          Extraction.Fors.rootAddress key.address := rfl
      rw [hroots, hkeyAddress]
      exact cached_fors_compression_probe cache initialCache pk request signature message parsed
        verified hframe hparsed hmem
    · intro i step
      rw [hkeyAddress]
      exact cached_fors_path_probe cache initialCache pk request signature message parsed
        verified hframe hparsed hmem i step
    · intro i
      rw [hkeyAddress]
      exact cached_fors_leaf_probe cache initialCache pk request signature message parsed
        verified hframe hparsed hmem i
  · exact Or.inr hcanonical

end SLHDSA.SHAKE128s.VerifierProbes

namespace SLHDSA.SHAKE128s.CanonicalSplit

open CacheReplay Extraction CanonicalGraph VerifierProbes

/-- The honest FORS public key computed through the verifier's hash table. -/
@[expose] def honestForsKey (secretSeed publicSeed : Digest) (cache : QueryCache HashSpec)
    (address : Address) : Digest :=
  @Hashing.tweakable Id Id.instMonad (replayQuery cache) publicSeed
    (Extraction.Fors.rootAddress address)
    (digestArrayBytes (Extraction.Fors.canonicalRoots (replayQuery cache)
      secretSeed publicSeed address))

/-- The FORS key in the honest graph is the recomputed key at the same address. -/
theorem honestForsKey_eq_cell (secretSeed publicSeed : Digest) (cache : QueryCache HashSpec)
    (key : ForsKey) :
    honestForsKey secretSeed publicSeed cache key.address =
      value (replayQuery cache) secretSeed publicSeed (.structural (.forsRoots key)) := rfl

/-- An accepted signature under a cache that contains its verifier queries is either
canonical at the verified digest or supplies a structural fault. -/
theorem cases_of_accepted {α : Type} (seed : Digest) (cache initial : QueryCache HashSpec)
    (pk : PublicKey) (request : Message) (wire : Bytes)
    (hroot : pk.root = Extraction.HypertreeChain.honestNode (replayQuery cache)
      seed pk.seed (layers - 1) 0)
    (hmem : (true, cache) ∈ support ((simulateQ randomOracle
      (Scheme.verify (m := OracleComp HashSpec) pk request wire)).run initial))
    (result : α × QueryCache HashSpec) (hcache : result.2 = cache) :
    ∃ (frame : Bytes) (signature : Signature),
      request.frame = some frame ∧ Signature.fromBytes? wire = some signature ∧
      let H := replayQuery cache
      let digest := digestOf cache pk frame signature
      let forsKey := honestForsKey seed pk.seed cache (Scheme.forsAddress digest)
      let tree := MessageDigest.treeIndex digest
      let leaf := (MessageDigest.leafIndex digest).toFin
      CollisionToDeviating.AvailableDeviatingCollision pk.seed (value H seed pk.seed) result ∨
        FaultCharge.EarlyChainRead
          (QueriesUnder cache (Scheme.verify (m := OracleComp HashSpec) pk request wire))
          pk.seed (value H seed pk.seed) ∨
        FaultCharge.WotsResidue H seed pk.seed layers signature.hypertree 0
          tree.toNat leaf (forsKeyOf cache pk frame signature) forsKey ∨
        (forsKeyOf cache pk frame signature = forsKey ∧
          signature.fors = @Fors.sign Id Id.instMonad H (MessageDigest.forsIndices digest)
          seed pk.seed (Scheme.forsAddress digest) ∧
        signature.hypertree = @Hypertree.signLayers Id Id.instMonad H
          seed pk.seed layers 0 tree.toNat leaf forsKey) := by
  have accepted := (GameBridge.verify_eq_replay _ _ _ _ _ _ hmem).symm
  obtain ⟨frame, sig, hframe, hsig, hinternal⟩ :=
    @GameBridge.verifyInternal_of_verify (replayQuery cache) _ _ _ accepted
  refine ⟨frame, sig, hframe, hsig, ?_⟩
  let digest := digestOf cache pk frame sig
  let key := honestForsKey seed pk.seed cache (Scheme.forsAddress digest)
  rcases @HypertreeDispatch.cases_of_accepted_signed (replayQuery cache) seed pk.seed pk
    (MessageDigest.treeIndex digest) (MessageDigest.leafIndex digest).toFin
    (forsKeyOf cache pk frame sig) key sig.hypertree rfl hroot
    (@GameBridge.hypertree_of_verifyInternal (replayQuery cache) _ _ _ hinternal)
    with ⟨hkey, htree⟩ | fault
  · rcases availableDeviatingCollision_or_canonical_of_verified seed cache initial pk request
      wire frame
      sig true (HonestProbes.forsKeyOf digest) rfl hframe hsig hmem
      result hcache hkey with collision | hfors
    · exact Or.inl collision
    · exact Or.inr (Or.inr (Or.inr ⟨hkey, hfors, htree⟩))
  · rcases availableDeviatingCollision_or_earlyChainRead_or_residue_of_verified seed cache initial
      pk request wire frame
      sig true key hframe hsig hmem result hcache fault with collision | early | residue
    · exact Or.inl collision
    · exact Or.inr (Or.inl early)
    · exact Or.inr (Or.inr (Or.inl residue))

end SLHDSA.SHAKE128s.CanonicalSplit
