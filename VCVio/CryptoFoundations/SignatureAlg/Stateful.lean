/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.SignatureAlg.Transcript
public import VCVio.OracleComp.QueryTracking.QueryBound.Weighted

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

/-- Charge an ambient request directly and a signing request at its per-message price.
The signer must respect that price from every signing state. Recording replies is free. -/
theorem isChargeBound_runWithStatefulSigner {ω : Type*}
    [AddMonoid ω] [Preorder ω] [AddLeftMono ω] [AddRightMono ω]
    {step : SK → M → OracleComp spec (S × SK)} (sk : SK)
    {client : OracleComp (spec + (M →ₒ S)) α} {c : ι → ω} {price : M → ω} {B : ω}
    (h : client.IsChargeBound (Sum.elim c price) B)
    (hs : ∀ s m, (step s m).IsChargeBound c (price m)) :
    (runWithStatefulSigner step sk client).IsChargeBound c B := by
  let signer : QueryImpl (M →ₒ S) (StateT SK (OracleComp spec)) :=
    ⟨fun m => StateT.mk fun s => step s m⟩
  change ((simulateQ (spec.passthrough + signer.withLogging) client).run.run' sk).IsChargeBound c B
  rw [StateT.run'_eq, PFunctor.FreeM.isChargeBound_map_iff']
  have erase := map_run_simulateQ_passthrough_add_withLogging signer client sk
  rw [← PFunctor.FreeM.isChargeBound_map_iff' (fun z => (z.1.1, z.2)), erase]
  refine isChargeBound_run_simulateQ ?_ h sk
  rintro (t | m) s
  · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
      QueryImpl.id'_apply]
    have hle : 0 + c t ≤ c t := by simp
    exact ⟨hle, fun _ => hle⟩
  · exact hs s m

/-- The transcript charges generation once, all client and signing work, and verification once. -/
theorem isChargeBound_statefulTranscriptExperiment {ω : Type*}
    [AddMonoid ω] [Preorder ω] [CanonicallyOrderedAdd ω] [AddLeftMono ω] [AddRightMono ω]
    {keygen : OracleComp spec (PK × SK)} {step : PK → SK → M → OracleComp spec (S × SK)}
    {verify : PK → M → S → OracleComp spec Bool}
    {adv : PK → OracleComp (spec + (M →ₒ S)) (M × S)}
    {c : ι → ω} {price : M → ω} {g b v : ω}
    (hg : keygen.IsChargeBound c g)
    (ha : ∀ pk, (adv pk).IsChargeBound (Sum.elim c price) b)
    (hs : ∀ pk s m, (step pk s m).IsChargeBound c (price m))
    (hv : ∀ pk m sig, (verify pk m sig).IsChargeBound c v) :
    (statefulTranscriptExperiment keygen step verify adv).IsChargeBound c (g + b + v) := by
  rw [add_assoc]
  unfold statefulTranscriptExperiment
  refine hg.bind fun keys => ?_
  refine (isChargeBound_runWithStatefulSigner keys.2 (ha keys.1) (hs keys.1)).bind fun z => ?_
  rcases z with ⟨⟨msg, sig⟩, log⟩
  simp only [bind_pure_comp, PFunctor.FreeM.isChargeBound_map_iff']
  exact hv keys.1 msg sig

end SignatureAlg
