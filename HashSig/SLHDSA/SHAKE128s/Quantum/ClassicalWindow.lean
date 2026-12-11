/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Game
import HashSig.SLHDSA.SHAKE128s.Encoding
import HashSig.SLHDSA.SHAKE128s.Bridge.SharedExperiment.Recorded

/-!
# Bounded embedding of classical SHAKE-128s adversaries

`QuantumGame.boundedEmbedding` places a classical adversary for the FIPS 205 signature game
in the quantum game. It runs the adversary as one classical block. A signing reply that is
neither a rejection nor 7,856 bytes ends the run with the empty forgery. The honest signer
never returns such a reply. The block therefore satisfies `QuantumGame.Fits` at the byte
window `QuantumGame.classicalWindow`, which is computed from the adversary itself.

The embedding keeps both syntactic query caps (`QuantumGame.within_boundedEmbedding`) and
the strong-forgery probability (`QuantumGame.advantage_boundedEmbedding`). The quantum
theorems therefore apply to every classical adversary with the two caps, with no
caller-supplied window. For classical adversaries the direct classical bound
`SLHDSA.SHAKE128s.slhDsa_sufCma_le` is stronger.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace SLHDSA.SHAKE128s.QuantumGame

private abbrev Calls := Game.World FIPS205.Answer + Game.SigningSpec

private def validSigningReply : Option Bytes → Prop
  | none => True
  | some bytes => bytes.length = 7856

private def validReply : (index : Calls.Domain) → Calls.Range index → Prop
  | .inl _, _ => True
  | .inr _, reply => validSigningReply reply

private instance (index : Calls.Domain) : DecidablePred (validReply index) := by
  rcases index with input | request
  · intro reply
    exact isTrue trivial
  · change DecidablePred validSigningReply
    intro reply
    cases reply with
    | none => exact isTrue trivial
    | some bytes =>
      change Decidable (bytes.length = 7856)
      infer_instance

/-- Run `program`, ending with `fallback` after the first reply that fails `validReply`. -/
private noncomputable def restrictReplies {α : Type}
    (fallback : α) (program : OracleComp Calls α) : OracleComp Calls α :=
  program.recOn pure fun index _ next => (liftM (Calls.query index)) >>= fun reply =>
    if validReply index reply then next reply else pure fallback

private theorem restrictReplies_pure {α : Type} (fallback value : α) :
    restrictReplies fallback (pure value) = pure value := rfl

private theorem restrictReplies_query_bind {α : Type} (fallback : α) (index : Calls.Domain)
    (next : Calls.Range index → OracleComp Calls α) :
    restrictReplies fallback (liftM (Calls.query index) >>= next) =
      (liftM (Calls.query index) >>= fun reply =>
        if validReply index reply then restrictReplies fallback (next reply) else pure fallback) :=
  rfl

private theorem validSigningReply_of_mem_support (key : SecretKeyCore FIPS205.core)
    (request : Message) (reply : Option Bytes)
    (h : reply ∈ support (FIPS205.scheme.sign key request)) : validSigningReply reply := by
  cases reply with
  | none => trivial
  | some bytes =>
    change bytes.length = 7856
    change some bytes ∈ support (FIPS205.signingView.sign
      (FIPS205.SecretKeyCore.publicKey key) key request) at h
    rw [FIPS205.signingView_sign] at h
    split at h
    · simp at h
    · obtain ⟨signature, _, encoded⟩ := mem_support_map_peel _ _ h
      rw [Option.some.inj encoded, SLHDSA.encodeSignature_length, Bridge.params_signatureBytes]
      decide

private theorem finite_validSigningReply :
    Finite {reply : Option Bytes // validSigningReply reply} := by
  let encode (x : {reply : Option Bytes // validSigningReply reply}) : Option (Vector UInt8 7856) :=
    match x with
    | ⟨none, _⟩ => none
    | ⟨some bytes, h⟩ => some ⟨bytes.toArray, by simpa [validSigningReply] using h⟩
  refine Finite.of_injective encode ?_
  intro ⟨left, hl⟩ ⟨right, hr⟩ h
  apply Subtype.ext
  rcases left with _ | left <;> rcases right with _ | right
  · rfl
  · cases h
  · cases h
  · exact congrArg some (congrArg (fun v : Vector UInt8 7856 => v.toArray.toList)
      (Option.some.inj h))

private theorem finite_validReply (index : Calls.Domain) :
    Finite {reply : Calls.Range index // validReply index reply} := by
  rcases index with (n | input) | request
  · change Finite {reply : Fin (n + 1) // True}
    infer_instance
  · change Finite {reply : FIPS205.Answer // True}
    infer_instance
  · exact finite_validSigningReply

private def directInputLength : Calls.Domain → ℕ
  | .inl (.inr input) => input.length
  | _ => 0

/-- The largest direct hash input length on any path of `program` whose replies all satisfy
`validReply`. -/
private noncomputable def replyWindow {α : Type} (program : OracleComp Calls α) : ℕ :=
  program.recOn (fun _ => 0) fun index _ next =>
    max (directInputLength index)
      (⨆ reply : {reply : Calls.Range index // validReply index reply}, next reply.val)

private theorem replyWindow_query_bind {α : Type} (index : Calls.Domain)
    (next : Calls.Range index → OracleComp Calls α) :
    replyWindow (liftM (Calls.query index) >>= next) =
      max (directInputLength index)
        (⨆ reply : {reply : Calls.Range index // validReply index reply},
          replyWindow (next reply.val)) :=
  rfl

private theorem replyWindow_le_of_valid {α : Type} (index : Calls.Domain)
    (next : Calls.Range index → OracleComp Calls α) (reply : Calls.Range index)
    (valid : validReply index reply) :
    replyWindow (next reply) ≤ replyWindow (liftM (Calls.query index) >>= next) := by
  have := finite_validReply index
  rw [replyWindow_query_bind]
  exact le_max_of_le_right (le_ciSup (f := fun reply : {reply // validReply index reply} =>
    replyWindow (next reply.val)) (Set.finite_range _).bddAbove ⟨reply, valid⟩)

private theorem fits_mono {α : Type} (program : OracleComp Calls α) {A B : ℕ}
    (fits : Fits A program) (h : A ≤ B) : Fits B program := by
  refine fits.mono ?_
  rintro ((n | input) | request) allowed
  · trivial
  · exact allowed.trans h
  · trivial

private theorem fits_restrictReplies {α : Type} (fallback : α) (program : OracleComp Calls α) :
    Fits (replyWindow program) (restrictReplies fallback program) := by
  induction program using OracleComp.inductionOn with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind index next ih =>
    rw [restrictReplies_query_bind]
    apply (allQueriesSatisfy_query_bind_iff ..).2
    constructor
    · rcases index with (n | input) | request
      · trivial
      · exact (le_max_left (directInputLength (.inl (.inr input))) _).trans_eq
          (replyWindow_query_bind _ next).symm
      · trivial
    · intro reply
      by_cases valid : validReply index reply
      · rw [ite_eq_left valid]
        exact fits_mono _ (ih reply) (replyWindow_le_of_valid index next reply valid)
      · rw [ite_eq_right valid]
        exact allQueriesSatisfy_pure _ _

private theorem isQueryBoundP_restrictReplies {α : Type}
    (fallback : α) (program : OracleComp Calls α) (charged : Calls.Domain → Prop)
    [DecidablePred charged] {cap : ℕ}
    (bound : IsQueryBoundP program charged cap) :
    IsQueryBoundP (restrictReplies fallback program) charged cap := by
  induction program using OracleComp.inductionOn generalizing cap with
  | pure value => exact isQueryBoundP_pure _ _ _
  | query_bind index next ih =>
    rw [isQueryBoundP_query_bind_iff] at bound
    rw [restrictReplies_query_bind, isQueryBoundP_query_bind_iff]
    refine ⟨bound.1, fun reply => ?_⟩
    by_cases valid : validReply index reply
    · rw [ite_eq_left valid]
      exact ih reply (bound.2 reply)
    · rw [ite_eq_right valid]
      exact isQueryBoundP_pure _ _ _

private theorem runPhase_restrictReplies {α : Type} (fallback : α) (program : OracleComp Calls α)
    (key : SecretKeyCore FIPS205.core) (log : Game.SigningLog) :
    Game.runPhase FIPS205.scheme key (restrictReplies fallback program) log =
      Game.runPhase FIPS205.scheme key program log := by
  induction program using OracleComp.inductionOn generalizing log with
  | pure value => rw [restrictReplies_pure]
  | query_bind index next ih =>
    rw [restrictReplies_query_bind]
    rcases index with input | request
    · simp only [Game.runPhase_query_bind_world]
      apply bind_congr
      intro reply
      rw [ite_eq_left (show validReply (.inl input) reply from trivial), ih]
    · simp only [Game.runPhase_query_bind_sign]
      apply OracleComp.bind_congr_of_forall_mem_support
      intro reply member
      have valid : validReply (.inr request) reply :=
        validSigningReply_of_mem_support key request reply member
      rw [ite_eq_left valid, ih]

private abbrev PK := PublicKeyCore FIPS205.core

private theorem finitePK : Finite PK := by
  refine Finite.of_injective (fun pk : PK => (pk.pkSeed, pk.pkRoot)) ?_
  rintro ⟨ls, lr⟩ ⟨rs, rr⟩ h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  rfl

/-- `a` with every signing reply checked: a reply that is neither a rejection nor 7,856 bytes
ends the run with the empty forgery. -/
private noncomputable def restrictSigningReplies (a : Game.Adversary FIPS205.Answer PK) :
    Game.Adversary FIPS205.Answer PK :=
  ⟨fun pk => restrictReplies ⟨⟨[], []⟩, []⟩ (a.main pk)⟩

/-- The largest direct hash input length of the classical adversary `a`, over every public
key and every execution path on which each signing reply is a rejection or has 7,856 bytes.
Uniform draws, hash answers, these signing replies and public keys all range over finite
sets, so this maximum exists. -/
noncomputable def classicalWindow
    (a : Game.Adversary FIPS205.Answer (PublicKeyCore FIPS205.core)) : ℕ :=
  ⨆ pk, replyWindow (a.main pk)

private theorem fits_classicalWindow (a : Game.Adversary FIPS205.Answer PK) (pk : PK) :
    Fits (classicalWindow a) ((restrictSigningReplies a).main pk) := by
  have := finitePK
  exact fits_mono _ (fits_restrictReplies _ (a.main pk))
    (le_ciSup (f := fun pk => replyWindow (a.main pk)) (Set.finite_range _).bddAbove pk)

/-- The classical adversary `a` as one classical block of the quantum game, with byte window
`classicalWindow a`. A signing reply that is neither a rejection nor 7,856 bytes ends the
block with the empty forgery. -/
noncomputable def boundedEmbedding
    (a : Game.Adversary FIPS205.Answer (PublicKeyCore FIPS205.core)) :
    Adversary (classicalWindow a) Unit (PublicKeyCore FIPS205.core) :=
  ofClassical (restrictSigningReplies a) (fits_classicalWindow a)

/-- The embedding keeps the syntactic hash and signing caps of the classical adversary. -/
theorem within_boundedEmbedding
    (a : Game.Adversary FIPS205.Answer (PublicKeyCore FIPS205.core))
    {pk : PublicKeyCore FIPS205.core} {q s : ℕ}
    (hashCap : IsQueryBoundP (a.main pk) (SignatureAlg.IsHashQuery
      (hs := RandomOracleModel.HashSpec Bytes FIPS205.Answer) (M := Message)
      (S := Option Bytes)) q)
    (signCap : IsQueryBoundP (a.main pk) (SignatureAlg.IsSignQuery
      (hs := RandomOracleModel.HashSpec Bytes FIPS205.Answer) (M := Message)
      (S := Option Bytes)) s) :
    ((boundedEmbedding a).main pk).Within q s :=
  (within_ofClassical_iff _ _ pk q s).2
    ⟨isQueryBoundP_restrictReplies _ _ _ hashCap, isQueryBoundP_restrictReplies _ _ _ signCap⟩

private theorem afterKeygen_restrictSigningReplies (a : Game.Adversary FIPS205.Answer PK)
    (keys : SecretKeyCore FIPS205.core × PK) :
    Game.afterKeygen FIPS205.scheme (restrictSigningReplies a) keys =
      Game.afterKeygen FIPS205.scheme a keys := by
  simp only [Game.afterKeygen_eq_runPhase, restrictSigningReplies, runPhase_restrictReplies]

/-- The embedding has the strong-forgery probability of the classical adversary in the
FIPS 205 signature game. -/
theorem advantage_boundedEmbedding
    (a : Game.Adversary FIPS205.Answer (PublicKeyCore FIPS205.core)) :
    advantage (boundedEmbedding a) = (Game.securityGame FIPS205.scheme).advantage () a := by
  rw [boundedEmbedding, advantage_ofClassical]
  simp [SecurityGame.advantage, Game.securityGame, Game.runBySource,
    Game.experimentBySource_eq_countAllHashes, afterKeygen_restrictSigningReplies]

end SLHDSA.SHAKE128s.QuantumGame
