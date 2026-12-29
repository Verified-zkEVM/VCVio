/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Bridge.Scheme
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay

/-!
# Memoized signing on the canonical full table

After drawing the randomizer and digest, the ordinary signer reads canonical
graph entries. Running those reads against the full table gives the assembled
signature.
-/

public section

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open OracleComp OracleSpec CacheReplay

/-- Reading the digest with one memoized randomizer and then running the ordinary
signer's remaining operations returns the canonical wire response. -/
theorem assembleSignature_draw_full (setup : Setup) (base : Bytes → HashOutput)
    (memo : Bytes → Digest) (request : Message) :
    assembleSignature setup (drawSigningDigest (full setup base) setup.pk memo request) =
      request.frame.map fun frame =>
        (@Scheme.signInternalWithRandomizer Id Id.instMonad
          (⟨full setup base⟩ : HasQuery HashSpec Id) setup.sk frame (memo frame)).toBytes := by
  unfold drawSigningDigest assembleSignature
  cases request.frame with
  | none => rfl
  | some frame =>
    simp only [Option.map_some, signInternalWithRandomizer_eq]
    let digest := full setup base (Hashing.messageInput (memo frame) setup.pk frame)
    change some (cellSig setup.warm setup.sk (memo frame) digest).toBytes =
      some (@signAfter Id Id.instMonad (⟨full setup base⟩ : HasQuery HashSpec Id)
        (memo frame) setup.sk digest).toBytes
    rw [signAfter_full]

/-- If the memo agrees with the full table at the signer's `PRF_msg` inputs,
the stock FIPS reply is the canonical assembled response. -/
theorem wireSign_full_eq_assemble (setup : Setup) (base : Bytes → HashOutput)
    (memo : Bytes → Digest) (request : Message)
    (hmemo : ∀ frame,
      memo frame = Hashing.truncate
        (full setup base (Hashing.randomizerInput setup.prf setup.publicSeed frame))) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (Bridge.answerEquiv ∘ full setup base)))
        (FIPS205.scheme.sign (Bridge.skMap setup.sk) request) =
      pure (assembleSignature setup
        (drawSigningDigest (full setup base) setup.pk memo request)) := by
  rw [← Bridge.simulateQ_relabel_sign]
  rw [QueryImpl.simulateQ_simulateQ_eq_of_apply
    (impl := unifFwdAnswerImpl (QueryImpl.ofFn (full setup base)))
    (fun t => by
      rcases t with n | x
      · rfl
      · simp only [Bridge.relabel, unifFwdAnswerImpl]
        change (Bridge.answerEquiv.symm <$> (pure _ : ProbComp FIPS205.Answer)) = pure _
        rw [map_pure]
        change (pure (Bridge.answerEquiv.symm (Bridge.answerEquiv (full setup base x))) :
          ProbComp HashOutput) = pure (full setup base x)
        rw [Equiv.symm_apply_apply])]
  cases h : request.frame with
  | none =>
    simp only [Scheme.sign, SignatureAlg.SigningView.Encoding.sign, h, simulateQ_pure,
      drawSigningDigest, assembleSignature,
      Option.map_none]
  | some frame =>
    have hcomp : (Scheme.sign (m := OracleComp OracleWorld) setup.sk request) =
        liftM (Scheme.sign (m := OracleComp HashSpec) setup.sk request) := by
      exact (Correctness.Naturality.sign_simulate
        (m := OracleComp OracleWorld) (QueryImpl.ofLift HashSpec (OracleComp OracleWorld))
        (fun _ => rfl) setup.sk request).symm
    rw [hcomp, unifFwdAnswerImpl]
    have hsum := QueryImpl.simulateQ_add_liftM_right (spec₁' := unifSpec) (spec₂' := HashSpec)
      (unifSpec.passthrough : QueryImpl unifSpec ProbComp)
      ((QueryImpl.ofFn (full setup base)).liftTarget ProbComp)
      (Scheme.sign (m := OracleComp HashSpec) setup.sk request)
    refine hsum.trans ?_
    rw [simulateQ_liftTarget, assembleSignature_draw_full]
    change (pure (simulateQ (QueryImpl.ofFn (full setup base))
      (Scheme.sign (m := OracleComp HashSpec) setup.sk request) : Id (Option Bytes)) :
        ProbComp (Option Bytes)) = _
    congr 1
    rw [@Correctness.Naturality.sign_simulate Id Id.instMonad _ (QueryImpl.ofFn (full setup base))
      (⟨full setup base⟩ : HasQuery HashSpec Id) (fun _ => rfl)]
    simp only [Scheme.sign, SignatureAlg.SigningView.Encoding.sign, h, Option.map_some]
    change some (@Scheme.signInternalWithRandomizer Id Id.instMonad
      (⟨full setup base⟩ : HasQuery HashSpec Id) setup.sk frame
        (Hashing.truncate (full setup base
          (Hashing.randomizerInput setup.prf setup.publicSeed frame)))).toBytes = _
    rw [← hmemo frame]

end SLHDSA.SHAKE128s.CanonicalOverlay
