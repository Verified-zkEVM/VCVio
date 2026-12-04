/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Bridge.Scheme
public import HashSig.SLHDSA.SHAKE128s.Proof.GameBridge
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Replay.ForsSignatureWitness
import HashSig.SLHDSA.SHAKE128s.Proof.SignatureCanonical

/-!
# Verification with a fixed oracle table

The verifier interprets a fixed table through the exact encoding of its 30-byte answers.
The verification equation relates the byte-level verifier to the typed SHAKE-128s verifier.
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.SHAKE128s.SameRandomizer

/-- Read a fixed FIPS table through the exact 30-byte answer encoding. -/
@[expose, simps]
def paperTable (F : QueryImpl (Game.World FIPS205.Answer) Id) : QueryImpl HashSpec Id where
  toFun x := Bridge.answerEquiv.symm (F (.inr x))

private theorem fixed_run {α : Type} (F : QueryImpl (Game.World FIPS205.Answer) Id)
    (p : OracleComp HashSpec α) :
    simulateQ F (simulateQ (Bridge.relabel Bridge.answerEquiv)
      (simulateQ (QueryImpl.ofLift HashSpec (OracleComp OracleWorld)) p)) =
        simulateQ (paperTable F) p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind x k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact ih _

private theorem fixed_verify (F : QueryImpl (Game.World FIPS205.Answer) Id)
    (pk : PublicKey) (request : Message) (wire : Bytes) :
    simulateQ F (FIPS205.scheme.verify (Bridge.pkMap pk) request wire) =
      @Scheme.verify Id Id.instMonad (paperTable F).toHasQuery pk request wire := by
  let : HasQuery HashSpec Id := (paperTable F).toHasQuery
  let forward := QueryImpl.ofLift HashSpec (OracleComp OracleWorld)
  rw [← Bridge.simulateQ_relabel_verify,
    ← VerifierNaturality.verify_simulate forward (fun _ => rfl), fixed_run,
    VerifierNaturality.verify_simulate (paperTable F) (fun _ => rfl)]

end SLHDSA.SHAKE128s.SameRandomizer
