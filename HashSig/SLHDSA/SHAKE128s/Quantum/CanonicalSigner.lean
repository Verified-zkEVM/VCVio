/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Bridge.Scheme
public import HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalOverlay
import all HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalOverlay
import HashSig.SLHDSA.SHAKE128s.Proof.ShareCouple

/-!
# Memoized signing on the canonical full table

After drawing the randomizer and digest, the ordinary signer reads canonical
graph entries. Running those reads against the full table gives the assembled
signature.
-/

public section

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open OracleComp OracleSpec ShareGame ShareSigner CacheReplay

/-- The total full table agrees with the warm cache on every hash used by
the remaining signer once its randomizer and digest are fixed. -/
theorem signAfter_full (setup : Setup) (base : Bytes → HashOutput)
    (randomizer : Digest) (digest : HashOutput) :
    @signAfter Id Id.instMonad (⟨full setup base⟩ : HasQuery HashSpec Id)
      randomizer setup.sk digest =
      cellSig setup.warm setup.sk randomizer digest := by
  let table : QueryCache HashSpec := QueryCache.ofFn (some ∘ full setup base)
  have hrep : ∀ input, replay table input = full setup base input := by
    intro input
    simp [replay, table]
  have hcache (input : Bytes)
      (hi : QueriesUnder setup.warm
        (signAfter (m := OracleComp HashSpec) randomizer setup.sk digest) input) :
      setup.warm input = table input := by
    have hn : setup.warm input ≠ none := by
      have hp := probes_signAfter setup.warm randomizer setup.sk digest input hi
      rw [ShareCouple.warm_eq_warmCache] at hp ⊢
      exact HonestProbes.warmCache_ne_none _ _ _ _ hp
    obtain ⟨output, hout⟩ := Option.ne_none_iff_exists'.mp hn
    simp [table, full, hout]
  have hsim := simulateQ_replay_congr
    (signAfter (m := OracleComp HashSpec) randomizer setup.sk digest) setup.warm table hcache
  rw [@signAfter_simulate Id Id.instMonad _ (replay setup.warm) (replayQuery setup.warm)
      (fun _ => rfl)] at hsim
  rw [@signAfter_simulate Id Id.instMonad _ (replay table)
      (⟨full setup base⟩ : HasQuery HashSpec Id) hrep] at hsim
  exact hsim.symm

/-- Reading the digest with one memoized randomizer and then running the ordinary
signer's remaining operations returns the canonical wire response. -/
theorem assembleSignature_draw_full (setup : Setup) (base : Bytes → HashOutput)
    (memo : Bytes → Digest) (request : Message) :
    assembleSignature setup (drawSigningDigest (full setup base) setup.pk memo request) =
      request.frame.map fun frame =>
        (@SignerRandomiser.signInternalAt Id Id.instMonad
          (⟨full setup base⟩ : HasQuery HashSpec Id) (memo frame) setup.sk frame).toBytes := by
  unfold drawSigningDigest assembleSignature
  cases h : request.frame with
  | none => rfl
  | some frame =>
    simp only [Option.map_some, ShareSigner.signInternalAt_eq]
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
      · simp only [Bridge.relabel, simulateQ_map, simulateQ_spec_query, unifFwdAnswerImpl]
        change (Bridge.answerEquiv.symm <$> (pure _ : ProbComp FIPS205.Answer)) = pure _
        rw [map_pure]
        change (pure (Bridge.answerEquiv.symm (Bridge.answerEquiv (full setup base x))) :
          ProbComp HashOutput) = pure (full setup base x)
        rw [Equiv.symm_apply_apply])]
  cases h : request.frame with
  | none =>
    simp only [Scheme.sign, h, simulateQ_pure, drawSigningDigest, assembleSignature,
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
    simp only [Scheme.sign, h, Option.map_some, SignerRandomiser.signInternal_eq, hmemo]
    rfl

end SLHDSA.SHAKE128s.CanonicalOverlay
