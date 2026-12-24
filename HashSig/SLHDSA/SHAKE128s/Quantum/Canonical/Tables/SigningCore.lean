/-
Copyright (c) 2026 Tom Wambsgans, Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Setup
import HashSig.SLHDSA.SHAKE128s.Proof.HonestProbes
import HashSig.SLHDSA.SHAKE128s.Proof.Correctness.Naturality
import HashSig.SLHDSA.SHAKE128s.Proof.VerifierNaturality

/-!
# The signer after its message digest

The supplied-randomizer signer reads the message digest before running the structural
signing program. With the digest fixed, that program queries only canonical graph inputs.
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open CanonicalGraph CacheReplay HonestProbes

/-- The common signing program after its message digest has been drawn. -/
@[expose] def signAfter {m : Type → Type} [Monad m] [HasQuery HashSpec m]
    (randomizer : Digest) (sk : SecretKey) (digest : HashOutput) : m Signature := do
  let indices := MessageDigest.forsIndices digest
  let address := Scheme.forsAddress digest
  let fors ← Fors.sign indices sk.seed sk.publicKey.seed address
  let forsKey ← Fors.publicKeyFromSignature fors indices sk.publicKey.seed address
  let hypertree ← Hypertree.sign forsKey sk.seed sk.publicKey.seed
    (MessageDigest.treeIndex digest) (MessageDigest.leafIndex digest).toFin
  return ⟨randomizer, fors, hypertree⟩

/-- The supplied-randomizer signer reads one digest and runs the structural signing program. -/
theorem signInternalWithRandomizer_eq {m : Type → Type} [Monad m]
    [HasQuery HashSpec m] (sk : SecretKey) (frame : Bytes) (randomizer : Digest) :
    Scheme.signInternalWithRandomizer (m := m) sk frame randomizer =
      Hashing.messageDigest randomizer sk.publicKey frame >>= signAfter randomizer sk := by
  rfl

/-- The signature at a given randomizer and digest, interpreted through the supplied cache. -/
@[expose] noncomputable def cellSig (cache : QueryCache HashSpec) (sk : SecretKey)
    (randomizer : Digest) (digest : HashOutput) : Signature :=
  @signAfter Id _ (replayQuery cache) randomizer sk digest

/-- The structural signature carries the randomizer supplied to the signer. -/
theorem cellSig_randomizer (cache : QueryCache HashSpec) (sk : SecretKey)
    (randomizer : Digest) (digest : HashOutput) :
    (cellSig cache sk randomizer digest).randomizer = randomizer := rfl

/-- The FORS and hypertree components determine the structural signature at its randomizer. -/
theorem cellSig_eq_of_parts (cache : QueryCache HashSpec) (sk : SecretKey)
    (digest : HashOutput) (sig : Signature)
    (hfors : sig.fors = @Fors.sign Id _ (replayQuery cache) (MessageDigest.forsIndices digest)
      sk.seed sk.publicKey.seed (Scheme.forsAddress digest))
    (hhypertree : sig.hypertree = @Hypertree.signLayers Id _ (replayQuery cache) sk.seed
      sk.publicKey.seed layers 0 (MessageDigest.treeIndex digest).toNat
      (MessageDigest.leafIndex digest).toFin
      (@Fors.publicKeyFromSignature Id _ (replayQuery cache) sig.fors
        (MessageDigest.forsIndices digest) sk.publicKey.seed (Scheme.forsAddress digest))) :
    sig = cellSig cache sk sig.randomizer digest := by
  obtain ⟨randomizer, fors, hypertree⟩ := sig
  dsimp only at hfors hhypertree
  subst fors
  subst hypertree
  rfl

private theorem probes_signAfter (cache : QueryCache HashSpec) (randomizer : Digest)
    (sk : SecretKey) (digest : HashOutput) :
    Probes cache (signAfter (m := OracleComp HashSpec) randomizer sk digest)
      (Canonical sk.publicKey.seed (replayCells cache sk.seed sk.publicKey.seed)) := by
  refine probes_bind cache _ _ _
    (@Fors.sign Id _ (replayQuery cache) (MessageDigest.forsIndices digest) sk.seed
      sk.publicKey.seed (forsKeyOf digest).address)
    (fors_sign_replay cache (MessageDigest.forsIndices digest) sk.seed sk.publicKey.seed
      (forsKeyOf digest).address)
    (probes_fors_sign cache sk.seed sk.publicKey.seed (forsKeyOf digest)
      (MessageDigest.forsIndices digest)) ?_
  refine probes_bind_replay cache _ _ _
    (probes_fors_publicKeyFromSignature cache sk.seed sk.publicKey.seed
      (forsKeyOf digest) (MessageDigest.forsIndices digest) _
      (fun _ => by rw [fors_sign_entry]) (fun _ _ => by rw [fors_sign_entry])) ?_
  refine probes_bind_replay cache _ _ _
    (probes_hypertree_signLayers cache sk.seed sk.publicKey.seed layers 0
      (MessageDigest.treeIndex digest).toNat (MessageDigest.leafIndex digest).toFin _
      (by omega) (MessageDigest.treeIndex digest).isLt) ?_
  exact probes_pure cache _ _

private theorem signAfter_simulate {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl HashSpec m) [HasQuery HashSpec m]
    (himpl : ∀ input, impl input = (query (spec := HashSpec) input : m HashOutput))
    (randomizer : Digest) (sk : SecretKey) (digest : HashOutput) :
    simulateQ impl (signAfter (m := OracleComp HashSpec) randomizer sk digest) =
      (signAfter randomizer sk digest : m Signature) := by
  simp only [signAfter, simulateQ_bind,
    simulateQ_pure, Correctness.Naturality.fors_sign_simulate impl himpl,
    VerifierNaturality.fors_simulate impl himpl, Correctness.Naturality.hypertree_sign_simulate
      impl himpl]

/-- Structural signing reads only the warm cache, so extending that cache preserves the
signature at a fixed digest and randomizer. -/
theorem cellSig_eq_of_warm_le (setup : Setup) (cache : QueryCache HashSpec)
    (extendsWarm : ∀ input answer, setup.warm input = some answer → cache input = some answer)
    (randomizer : Digest) (digest : HashOutput) :
    cellSig cache setup.sk randomizer digest = cellSig setup.warm setup.sk randomizer digest := by
  have hcache (input : Bytes)
      (hquery : QueriesUnder setup.warm
        (signAfter (m := OracleComp HashSpec) randomizer setup.sk digest) input) :
      setup.warm input = cache input := by
    obtain ⟨parent, hinput⟩ := probes_signAfter setup.warm randomizer setup.sk digest input hquery
    change input = canonicalInput setup.publicSeed
      (value (replayQuery setup.warm) setup.secretSeed setup.publicSeed) parent at hinput
    rw [setup.value_replay_warm] at hinput
    subst input
    obtain hw := setup.warm_lookup parent
    exact hw.trans (extendsWarm _ _ hw).symm
  have h := simulateQ_replay_congr
    (signAfter (m := OracleComp HashSpec) randomizer setup.sk digest) setup.warm cache hcache
  rw [@signAfter_simulate Id Id.instMonad _ (replay setup.warm)
      (replayQuery setup.warm) (fun _ => rfl)] at h
  rw [@signAfter_simulate Id Id.instMonad _ (replay cache)
      (replayQuery cache) (fun _ => rfl)] at h
  exact h.symm

/-- On the full table, signing after the digest returns the signature from the warm cache. -/
theorem signAfter_full (setup : Setup) (base : Bytes → HashOutput)
    (randomizer : Digest) (digest : HashOutput) :
    @signAfter Id Id.instMonad (⟨full setup base⟩ : HasQuery HashSpec Id)
      randomizer setup.sk digest = cellSig setup.warm setup.sk randomizer digest := by
  let table : QueryCache HashSpec := QueryCache.ofFn (some ∘ full setup base)
  exact cellSig_eq_of_warm_le setup table
    (fun input answer h => by
      change some (full setup base input) = some answer
      simp [full, h])
    randomizer digest

end SLHDSA.SHAKE128s.CanonicalOverlay
