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

The verifier and the deterministic signer use one fixed hash function. Reusing the signer's
randomizer fixes the digest and the FORS address. If the new signature verifies, its bytes
therefore determine a FORS collision or a fault in the hypertree relative to the honest key.
-/

@[expose] public section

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

/-- Any accepted alternative to the signer's signature using the same randomizer has a
structural witness under the fixed table, independently of the process that produced it. -/
theorem fault_of_alternative (sk : SecretKey) (msg : Bytes) (sig : Signature)
    (hroot : sk.publicKey.root =
      Extraction.HypertreeChain.honestNode hash sk.seed sk.publicKey.seed (layers - 1) 0)
    (hr : sig.randomizer = Hashing.randomizer (m := Id) sk.prf sk.publicKey.seed msg)
    (hv : Scheme.verifyInternal (m := Id) sk.publicKey msg sig = true)
    (hne : sig ≠ Scheme.signInternal (m := Id) sk msg) : Fault hash sk msg sig := by
  unfold Fault
  dsimp only
  apply Or.elim (HypertreeDispatch.cases_of_accepted_signed sk.seed sk.publicKey.seed
    sk.publicKey _ _ _ _ sig.hypertree rfl hroot (GameBridge.hypertree_of_verifyInternal _ _ _ hv))
  · rintro ⟨hk, ht⟩
    rcases ForsDispatch.forsCollision_or_canonical_signature sk.seed sk.publicKey.seed
      _ _ sig.fors hk with h | hf
    · exact Or.inl h
    · exact False.elim (hne (CanonicalSignature.eq_signInternal sk msg sig hr hf (hk ▸ ht)))
  · exact Or.inr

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
  rw [← Bridge.simulateQ_relabel_verify,
    ← VerifierNaturality.verify_simulate forward (fun _ => rfl), fixed_run,
    VerifierNaturality.verify_simulate (paperTable F) (fun _ => rfl)] at hv
  rw [← Bridge.simulateQ_relabel_sign,
    ← Correctness.Naturality.sign_simulate forward (fun _ => rfl), fixed_run,
    Correctness.Naturality.sign_simulate (paperTable F) (fun _ => rfl)] at hnew
  exact fault_of_wire sk request wire msg sig hroot hframe hparse hr hv hnew

end SLHDSA.SHAKE128s.SameRandomizer
