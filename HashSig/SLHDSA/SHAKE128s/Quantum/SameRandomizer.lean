/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Proof.CanonicalSignature
public import HashSig.SLHDSA.SHAKE128s.Proof.GameBridge
public import HashSig.SLHDSA.SHAKE128s.Bridge.Scheme

/-!
# A fixed-oracle witness for a different signature on the same message

The verifier and signer use one fixed hash function. For an accepted signature, the
FORS and hypertree parts either match the signature at the supplied randomizer or determine
a structural fault. The comparison applies to signatures returned by both the deterministic
signer and a signer with memoized randomizers.
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.SHAKE128s.SameRandomizer

variable {hash : HasQuery HashSpec Id}

/-- The two fixed-oracle witness cases at the positions selected by the forgery. -/
def Fault (hash : HasQuery HashSpec Id) (sk : SecretKey) (msg : Bytes) (sig : Signature) : Prop :=
  let pk := sk.publicKey
  let digest := Hashing.messageDigest (m := Id) sig.randomizer pk msg
  let address := Scheme.forsAddress digest
  let indices := MessageDigest.forsIndices digest
  let key := Fors.publicKeyFromSignature (m := Id) sig.fors indices pk.seed address
  let honest := Hashing.tweakable (m := Id) pk.seed (Extraction.Fors.rootAddress address)
    (digestArrayBytes (Extraction.Fors.canonicalRoots hash sk.seed pk.seed address))
  ForsDispatch.ForsCollision hash sk.seed pk.seed address indices sig.fors ∨
    Extraction.HypertreeChain.HypertreeFault hash sk.seed pk.seed layers sig.hypertree 0
      (MessageDigest.treeIndex digest).toNat (MessageDigest.leafIndex digest).toFin key honest

/-- An accepted signature at an honest public key has a structural fault or equals the
honest signature at its submitted randomizer. -/
theorem fault_or_eq_signInternalAt (sk : SecretKey) (msg : Bytes) (sig : Signature)
    (hroot : sk.publicKey.root =
      Extraction.HypertreeChain.honestNode hash sk.seed sk.publicKey.seed (layers - 1) 0)
    (hv : Scheme.verifyInternal (m := Id) sk.publicKey msg sig = true) :
    Fault hash sk msg sig ∨
      sig = SignerRandomiser.signInternalAt (m := Id) sig.randomizer sk msg := by
  unfold Fault
  dsimp only
  rcases HypertreeDispatch.cases_of_accepted_signed sk.seed sk.publicKey.seed sk.publicKey
      _ _ _ _ sig.hypertree rfl hroot (GameBridge.hypertree_of_verifyInternal _ _ _ hv)
    with h | h
  · obtain ⟨hk, ht⟩ := h
    rcases ForsDispatch.forsCollision_or_canonical_signature sk.seed sk.publicKey.seed
      _ _ sig.fors hk with h | hf
    · exact Or.inl (Or.inl h)
    · exact Or.inr (CanonicalSignature.eq_signInternalAt sk msg sig hf (hk ▸ ht))
  · exact Or.inl (Or.inr h)

/-- An accepted signature distinct from the deterministic signer's output at the same
randomizer has a structural fault. -/
theorem fault_of_alternative (sk : SecretKey) (msg : Bytes) (sig : Signature)
    (hroot : sk.publicKey.root =
      Extraction.HypertreeChain.honestNode hash sk.seed sk.publicKey.seed (layers - 1) 0)
    (hr : sig.randomizer = Hashing.randomizer (m := Id) sk.prf sk.publicKey.seed msg)
    (hv : Scheme.verifyInternal (m := Id) sk.publicKey msg sig = true)
    (hne : sig ≠ Scheme.signInternal (m := Id) sk msg) : Fault hash sk msg sig := by
  rcases fault_or_eq_signInternalAt sk msg sig hroot hv with hfault | hsig
  · exact hfault
  · exact False.elim (hne (by rwa [SignerRandomiser.signInternal_eq, ← hr]))

/-- Strong freshness excludes the canonical branch when the signing log contains
the honest signature for the same request and randomizer. -/
theorem fault_of_logged_randomizer (sk : SecretKey) (signed : Security.SigningLog)
    (forgery : Security.Forgery) (msg : Bytes) (sig : Signature)
    (hroot : sk.publicKey.root =
      Extraction.HypertreeChain.honestNode hash sk.seed sk.publicKey.seed (layers - 1) 0)
    (hframe : forgery.message.frame = some msg)
    (hparse : Signature.fromBytes? forgery.signature = some sig)
    (hv : Scheme.verify (m := Id) sk.publicKey forgery.message forgery.signature = true)
    (hfresh : Security.Fresh signed forgery)
    (hlog : (⟨forgery.message,
      some (SignerRandomiser.signInternalAt (m := Id) sig.randomizer sk msg).toBytes⟩ :
        (request : Security.SigningSpec.Domain) × Security.SigningSpec.Range request) ∈ signed) :
    Fault hash sk msg sig := by
  have hinternal : Scheme.verifyInternal (m := Id) sk.publicKey msg sig = true := by
    simpa [Scheme.verify, hframe, hparse] using hv
  rcases fault_or_eq_signInternalAt sk msg sig hroot hinternal with hfault | hsig
  · exact hfault
  · have hwire : forgery.signature =
        (SignerRandomiser.signInternalAt (m := Id) sig.randomizer sk msg).toBytes :=
      (Signature.toBytes_fromBytes hparse).symm.trans (congrArg Signature.toBytes hsig)
    exact False.elim (hfresh ⟨_, hlog, rfl, congrArg some hwire.symm⟩)

/-- Fixed-oracle byte-level form for a verified wire signature on a previously signed request.
Strong freshness supplies the inequality against the actual signing response. -/
theorem fault_of_wire (sk : SecretKey) (request : Message) (wire : Bytes)
    (msg : Bytes) (sig : Signature)
    (hroot : sk.publicKey.root =
      Extraction.HypertreeChain.honestNode hash sk.seed sk.publicKey.seed (layers - 1) 0)
    (hframe : request.frame = some msg) (hparse : Signature.fromBytes? wire = some sig)
    (hr : sig.randomizer = Hashing.randomizer (m := Id) sk.prf sk.publicKey.seed msg)
    (hv : Scheme.verify (m := Id) sk.publicKey request wire = true)
    (hnew : Scheme.sign (m := Id) sk request ≠ some wire) : Fault hash sk msg sig := by
  apply fault_of_alternative sk msg sig hroot hr
  · simpa [Scheme.verify, hframe, hparse] using hv
  · intro he
    apply hnew
    rw [CanonicalSignature.signature_eq_toBytes sk msg wire sig hparse he]
    simp [Scheme.sign, hframe]
    rfl

/-- Read a fixed FIPS table through the exact 30-byte answer encoding. -/
def paperTable (F : QueryImpl (Game.World FIPS205.Answer) Id) : QueryImpl HashSpec Id :=
  fun x => Bridge.answerEquiv.symm (F (.inr x))

private theorem fixed_run {α : Type} (F : QueryImpl (Game.World FIPS205.Answer) Id)
    (p : OracleComp HashSpec α) :
    simulateQ F (simulateQ (Bridge.relabel Bridge.answerEquiv)
      (simulateQ (fun x => (query (spec := HashSpec) x : OracleComp OracleWorld _)) p)) =
        simulateQ (paperTable F) p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind x k ih =>
    have hq : simulateQ F (simulateQ (Bridge.relabel Bridge.answerEquiv)
        (query (spec := HashSpec) x : OracleComp OracleWorld _)) = paperTable F x := by
      change simulateQ F (simulateQ (Bridge.relabel Bridge.answerEquiv)
        (liftM ((Game.World HashOutput).query (.inr x)))) = _
      rw [simulateQ_spec_query, Bridge.relabel_apply_inr, simulateQ_map, simulateQ_spec_query]
      rfl
    simp only [simulateQ_bind, simulateQ_spec_query, hq]
    exact ih _

private theorem fixed_verify (F : QueryImpl (Game.World FIPS205.Answer) Id)
    (pk : PublicKey) (request : Message) (wire : Bytes) :
    simulateQ F (FIPS205.scheme.verify (Bridge.pkMap pk) request wire) =
      @Scheme.verify Id Id.instMonad (paperTable F).toHasQuery pk request wire := by
  let : HasQuery HashSpec Id := (paperTable F).toHasQuery
  let forward : QueryImpl HashSpec (OracleComp OracleWorld) := fun x => query (spec := HashSpec) x
  rw [← Bridge.simulateQ_relabel_verify,
    ← VerifierNaturality.verify_simulate forward (fun _ => rfl), fixed_run,
    VerifierNaturality.verify_simulate (paperTable F) (fun _ => rfl)]

/-- With an arbitrary fixed raw table, the stock FIPS 205 verifier and signer imply a
structural fault for a distinct accepted wire signature using the deterministic randomizer. -/
theorem fault_of_fips205_wire (F : QueryImpl (Game.World FIPS205.Answer) Id)
    (sk : SecretKey) (request : Message) (wire msg : Bytes) (sig : Signature)
    (hroot : sk.publicKey.root = Extraction.HypertreeChain.honestNode (paperTable F).toHasQuery
      sk.seed sk.publicKey.seed (layers - 1) 0)
    (hframe : request.frame = some msg) (hparse : Signature.fromBytes? wire = some sig)
    (hr : sig.randomizer = @Hashing.randomizer Id Id.instMonad (paperTable F).toHasQuery
      sk.prf sk.publicKey.seed msg)
    (hv : simulateQ F (FIPS205.scheme.verify (Bridge.pkMap sk.publicKey) request wire) = true)
    (hnew : simulateQ F (FIPS205.scheme.sign (Bridge.skMap sk) request) ≠ some wire) :
    Fault (paperTable F).toHasQuery sk msg sig := by
  let : HasQuery HashSpec Id := (paperTable F).toHasQuery
  let forward : QueryImpl HashSpec (OracleComp OracleWorld) := fun x => query (spec := HashSpec) x
  rw [fixed_verify] at hv
  rw [← Bridge.simulateQ_relabel_sign,
    ← Correctness.Naturality.sign_simulate forward (fun _ => rfl), fixed_run,
    Correctness.Naturality.sign_simulate (paperTable F) (fun _ => rfl)] at hnew
  exact fault_of_wire sk request wire msg sig hroot hframe hparse hr hv hnew

/-- The stock verifier's acceptance of a fresh wire signature at a logged randomizer
implies a structural fault under the shared raw table. -/
theorem fault_of_fips205_logged_randomizer (F : QueryImpl (Game.World FIPS205.Answer) Id)
    (sk : SecretKey) (signed : Security.SigningLog) (forgery : Security.Forgery)
    (msg : Bytes) (sig : Signature)
    (hroot : sk.publicKey.root = Extraction.HypertreeChain.honestNode (paperTable F).toHasQuery
      sk.seed sk.publicKey.seed (layers - 1) 0)
    (hframe : forgery.message.frame = some msg)
    (hparse : Signature.fromBytes? forgery.signature = some sig)
    (hv : simulateQ F (FIPS205.scheme.verify (Bridge.pkMap sk.publicKey)
      forgery.message forgery.signature) = true)
    (hfresh : Security.Fresh signed forgery)
    (hlog : (⟨forgery.message, some (@SignerRandomiser.signInternalAt Id Id.instMonad
      (paperTable F).toHasQuery sig.randomizer sk msg).toBytes⟩ :
        (request : Security.SigningSpec.Domain) × Security.SigningSpec.Range request) ∈ signed) :
    Fault (paperTable F).toHasQuery sk msg sig := by
  let : HasQuery HashSpec Id := (paperTable F).toHasQuery
  rw [fixed_verify] at hv
  exact fault_of_logged_randomizer sk signed forgery msg sig hroot hframe hparse hv hfresh hlog

end SLHDSA.SHAKE128s.SameRandomizer
