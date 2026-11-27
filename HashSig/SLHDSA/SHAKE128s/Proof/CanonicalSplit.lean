/-
Copyright (c) 2026 Tom Wambsgans. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans
-/

module

public import HashSig.SLHDSA.SHAKE128s.Proof.SplitCharged
public import HashSig.SLHDSA.SHAKE128s.Proof.CanonicalSignature

/-!
# A win leaves a fault, a collision, or the signer's own signature

The hypertree dichotomy recovers the full signature array in the absence of a
fault. The FORS dichotomy recovers the signed paths as well as the disclosed
secrets. `cases_of_accepted` combines the dichotomies for a verifier replay,
and `cases_of_win_canonical` applies the split to the warmed ROM game.

The canonical parts identify the signer's signature through
`CanonicalSignature.eq_signInternal`. This lets the strong freshness check
exclude a forgery that repeats a served message and randomizer.
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.SHAKE128s.CanonicalSplit

open Security CacheReplay Extraction CanonicalGraph VerifierProbes SplitCharged

attribute [local irreducible] WarmedGame.afterSeeds Scheme.verify Scheme.sign
  Security.signingOracle Security.countQueries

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
      StructuralTerm.DeviatingCollision pk.seed (value H seed pk.seed) result ∨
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
  · rcases VerifierProbes.deviatingCollision_or_canonical_of_verified seed cache initial pk request
      wire frame
      sig true (forsKeyOfDigest digest) (forsKeyOfDigest_address _) hframe hsig hmem
      result hcache hkey with collision | hfors
    · exact Or.inl collision
    · exact Or.inr (Or.inr ⟨hkey, hfors, htree⟩)
  · rcases VerifierProbes.deviatingCollision_or_residue_of_verified seed cache initial pk request
      wire frame
      sig true key hframe hsig hmem result hcache fault with collision | residue
    · exact Or.inl collision
    · exact Or.inr (Or.inl residue)

/-- **A win in the warmed tail is a charged structural collision, a WOTS one-wayness residue, or
a forgery whose FORS part and hypertree are both the signer's own.** -/
theorem cases_of_win_canonical (adversary : Adversary)
    {walk : ((Digest × Digest × Digest) × CanonicalGraph.Cells) × QueryCache HashSpec}
    {result : (Outcome × Nat) × QueryCache HashSpec}
    (hresult : result ∈ support (WarmedGame.tail adversary walk))
    (hverified : result.1.1.verified = true) :
    ∃ (message : Bytes) (parsed : Signature),
      result.1.1.forgery.message.frame = some message ∧
        Signature.fromBytes? result.1.1.forgery.signature = some parsed ∧
          (StructuralTerm.DeviatingCollision walk.1.1.2.2
              (value (CacheReplay.replayQuery result.2) walk.1.1.1 walk.1.1.2.2) result ∨
            FaultCharge.WotsResidue (CacheReplay.replayQuery result.2) walk.1.1.1 walk.1.1.2.2
                layers parsed.hypertree 0
                (MessageDigest.treeIndex (digestOf result.2
                  (generatedKey walk.1.1.1 walk.1.1.2.1 walk.1.1.2.2 result.2)
                  message parsed)).toNat
                (MessageDigest.leafIndex (digestOf result.2
                  (generatedKey walk.1.1.1 walk.1.1.2.1 walk.1.1.2.2 result.2)
                  message parsed)).toFin
                (forsKeyOf result.2 (generatedKey walk.1.1.1 walk.1.1.2.1 walk.1.1.2.2 result.2)
                  message parsed)
                (honestForsKey walk.1.1.1 walk.1.1.2.2 result.2
                  (Scheme.forsAddress (digestOf result.2
                    (generatedKey walk.1.1.1 walk.1.1.2.1 walk.1.1.2.2 result.2)
                    message parsed))) ∨
              (forsKeyOf result.2 (generatedKey walk.1.1.1 walk.1.1.2.1 walk.1.1.2.2 result.2)
                  message parsed =
                  honestForsKey walk.1.1.1 walk.1.1.2.2 result.2
                    (Scheme.forsAddress (digestOf result.2
                      (generatedKey walk.1.1.1 walk.1.1.2.1 walk.1.1.2.2 result.2)
                      message parsed)) ∧
                parsed.fors = @SLHDSA.SHAKE128s.Fors.sign Id Id.instMonad
                  (CacheReplay.replayQuery result.2)
                  (MessageDigest.forsIndices (digestOf result.2
                    (generatedKey walk.1.1.1 walk.1.1.2.1 walk.1.1.2.2 result.2) message parsed))
                  walk.1.1.1 walk.1.1.2.2
                  (Scheme.forsAddress (digestOf result.2
                    (generatedKey walk.1.1.1 walk.1.1.2.1 walk.1.1.2.2 result.2)
                    message parsed)) ∧
                parsed.hypertree = @SLHDSA.SHAKE128s.Hypertree.signLayers Id Id.instMonad
                  (CacheReplay.replayQuery result.2) walk.1.1.1 walk.1.1.2.2 layers 0
                  (MessageDigest.treeIndex (digestOf result.2
                    (generatedKey walk.1.1.1 walk.1.1.2.1 walk.1.1.2.2 result.2)
                    message parsed)).toNat
                  (MessageDigest.leafIndex (digestOf result.2
                    (generatedKey walk.1.1.1 walk.1.1.2.1 walk.1.1.2.2 result.2)
                    message parsed)).toFin
                  (honestForsKey walk.1.1.1 walk.1.1.2.2 result.2
                    (Scheme.forsAddress (digestOf result.2
                      (generatedKey walk.1.1.1 walk.1.1.2.1 walk.1.1.2.2 result.2)
                      message parsed))))) := by
  -- The verification sub-run, at the key the walk's seeds generated.
  have hrun : result ∈ support ((simulateQ KeygenUniform.rom
      (countAllHashes (WarmedGame.afterSeeds adversary walk.1.1))).run walk.2) := hresult
  obtain ⟨keys, keyCache, verifyCache, hkeys, hpersist, hverify⟩ :=
    WarmedSplit.split_afterSeeds adversary walk.1.1 walk.2 result hrun
  rw [WarmedSplit.keygenInternal_liftM, WarmedSplit.run_rom_liftM] at hkeys
  rw [WarmedSplit.verify_liftM, WarmedSplit.run_rom_liftM] at hverify
  -- Support hypotheses are passed through `assumption`, not as terms: elaborating `h` as a term
  -- puts its type in weak head normal form, which evaluates the whole run it is about.
  have hkeyreplay : keys = @Scheme.keygenInternal Id Id.instMonad
      (CacheReplay.replayQuery result.2) walk.1.1.1 walk.1.1.2.1 walk.1.1.2.2 :=
    WarmedSplit.keygenInternal_eq_replay_of_subset _ _ _ walk.2 keyCache result.2 keys
      (by clear * - hkeys; assumption) hpersist
  rw [hkeyreplay] at hverify
  have hverifyAccepted := hverify
  rw [hverified] at hverifyAccepted
  exact cases_of_accepted walk.1.1.1 result.2 verifyCache _ _ _
    (GameBridge.keygen_publicKey walk.1.1.1 walk.1.1.2.1 walk.1.1.2.2 result.2).2
    hverifyAccepted result rfl

end SLHDSA.SHAKE128s.CanonicalSplit
