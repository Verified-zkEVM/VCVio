/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.SignatureAlg.Transcript

/-!
# Signing with a private evolving secret

The public client has the ordinary signing interface. The handler threads a secret between
requests, logs only messages and signatures, and shares the ambient oracles with the client.
The transcript records the initial secret as in `unforgeableTranscriptExperiment`.
-/

public section

open OracleComp OracleSpec

namespace SignatureAlg

variable {ι : Type*} {spec : OracleSpec ι} {M PK SK S α : Type}

/-- Run a client with a private signing state. A client has no query for reading or replacing
that state. Each signing reply is recorded once, in order, even for a repeated message. -/
@[expose] def runWithStatefulSigner (step : SK → M → OracleComp spec (S × SK)) (sk : SK)
    (client : OracleComp (spec + (M →ₒ S)) α) : OracleComp spec (α × QueryLog (M →ₒ S)) :=
  let signer : QueryImpl (M →ₒ S) (StateT SK (OracleComp spec)) :=
    ⟨fun m => StateT.mk fun s => step s m⟩
  let ambient := (QueryImpl.id' spec).liftTarget (StateT SK (OracleComp spec))
  let combined := ambient.liftTarget
    (WriterT (QueryLog (M →ₒ S)) (StateT SK (OracleComp spec))) + signer.withLogging
  (simulateQ combined client).run.run' sk

/-- Keeping the signing key fixed recovers the ordinary client run including the log. -/
theorem runWithStatefulSigner_const (alg : SignatureAlg (OracleComp spec) M PK SK S)
    (pk : PK) (sk : SK) (client : OracleComp (spec + (M →ₒ S)) α) :
    runWithStatefulSigner (fun s m => (·, s) <$> alg.sign pk s m) sk client =
      alg.runWithSigningOracle pk sk client := by
  induction client using OracleComp.inductionOn with
  | pure a => simp [runWithStatefulSigner, runWithSigningOracle, StateT.run'_eq]
  | query_bind t k ih =>
    simp only [runWithStatefulSigner, runWithSigningOracle, signingOracle, StateT.run'_eq] at ih ⊢
    rcases t with t | m <;> simp [bind_assoc] at ih ⊢ <;> simp [← ih]

/-- Run the transcript experiment with an evolving signing key. The ordinary freshness
predicates on the transcript still distinguish existential and strong forgery. -/
@[expose] def statefulTranscriptExperiment (keygen : OracleComp spec (PK × SK))
    (step : PK → SK → M → OracleComp spec (S × SK))
    (verify : PK → M → S → OracleComp spec Bool)
    (adv : PK → OracleComp (spec + (M →ₒ S)) (M × S)) :
    OracleComp spec (UnforgeableTranscript M PK SK S) := do
  let (pk, sk) ← keygen
  let ((msg, sig), log) ← runWithStatefulSigner (step pk) sk (adv pk)
  let verified ← verify pk msg sig
  return ⟨pk, sk, log, msg, sig, verified⟩

/-- Stateless signing specializes to the entire ordinary transcript before either win test. -/
theorem statefulTranscriptExperiment_const {alg : SignatureAlg (OracleComp spec) M PK SK S}
    (adv : UnforgeableAdversary alg) :
    statefulTranscriptExperiment alg.keygen
      (fun pk s m => (·, s) <$> alg.sign pk s m) alg.verify adv.main =
      unforgeableTranscriptExperiment adv := by
  rw [unforgeableTranscriptExperiment_def, statefulTranscriptExperiment]
  simp only [runWithStatefulSigner_const]

end SignatureAlg
