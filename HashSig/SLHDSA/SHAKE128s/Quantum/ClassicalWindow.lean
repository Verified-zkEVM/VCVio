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
# Finite direct-query windows for classical SHAKE-128s adversaries

An honest signer returns no signature or a fixed-length byte string. A classical adversary
can terminate on other replies. The resulting program has a finite direct-query window and
preserves the counted executions and the syntactic query bounds.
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

private theorem fits_mono {α : Type} (program : OracleComp Calls α) {A B : ℕ}
    (fits : Fits A program) (h : A ≤ B) : Fits B program := by
  refine fits.mono ?_
  rintro ((n | input) | request) allowed
  · trivial
  · exact allowed.trans h
  · trivial

private theorem exists_fits_restrictReplies {α : Type}
    (fallback : α) (program : OracleComp Calls α) :
    ∃ B, Fits B (restrictReplies fallback program) := by
  induction program using OracleComp.inductionOn with
  | pure value => exact ⟨0, allQueriesSatisfy_pure _ _⟩
  | query_bind index next ih =>
    let _ := finite_validReply index
    let _ := Fintype.ofFinite {reply : Calls.Range index // validReply index reply}
    let limit (reply : {reply : Calls.Range index // validReply index reply}) :=
      Classical.choose (ih reply.val)
    let B := max (directInputLength index) (Finset.univ.sup limit)
    refine ⟨B, ?_⟩
    rw [restrictReplies_query_bind]
    apply (allQueriesSatisfy_query_bind_iff ..).2
    constructor
    · rcases index with (n | input) | request
      · trivial
      · exact le_max_left _ _
      · trivial
    · intro reply
      by_cases valid : validReply index reply
      · rw [ite_eq_left valid]
        have fits : Fits (limit ⟨reply, valid⟩) (restrictReplies fallback (next reply)) :=
          Classical.choose_spec (ih reply)
        exact fits_mono _ fits
          ((Finset.le_sup (f := limit) (Finset.mem_univ _)).trans (le_max_right _ _))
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

private noncomputable def normalized (a : Game.Adversary FIPS205.Answer PK) :
    Game.Adversary FIPS205.Answer PK :=
  ⟨fun pk => restrictReplies ⟨⟨[], []⟩, []⟩ (a.main pk)⟩

private theorem normalized_fits (a : Game.Adversary FIPS205.Answer PK) :
    ∃ B, ∀ pk, Fits B ((normalized a).main pk) := by
  let _ := finitePK
  let _ := Fintype.ofFinite PK
  choose limit fit using fun pk : PK => exists_fits_restrictReplies
    (⟨⟨[], []⟩, []⟩ : Game.Forgery) (a.main pk)
  refine ⟨Finset.univ.sup limit, fun pk => ?_⟩
  exact fits_mono _ (fit pk) (Finset.le_sup (f := limit) (Finset.mem_univ _))

private theorem afterKeygen_normalized (a : Game.Adversary FIPS205.Answer PK)
    (keys : SecretKeyCore FIPS205.core × PK) :
    Game.afterKeygen FIPS205.scheme (normalized a) keys =
      Game.afterKeygen FIPS205.scheme a keys := by
  simp only [Game.afterKeygen_eq_runPhase, normalized, runPhase_restrictReplies]

private theorem advantage_normalized (a : Game.Adversary FIPS205.Answer PK) :
    (Game.securityGame FIPS205.scheme).advantage () (normalized a) =
      (Game.securityGame FIPS205.scheme).advantage () a := by
  simp [SecurityGame.advantage, Game.securityGame, Game.runBySource,
    Game.experimentBySource_eq_countAllHashes, afterKeygen_normalized]

/-- Each classical adversary with syntactic hash and signing caps has an equal-advantage
embedding in a finite direct-query window. The embedding terminates on malformed signing
replies, which have zero probability under the FIPS 205 signer. -/
theorem exists_boundedClassicalEmbedding
    (a : Game.Adversary FIPS205.Answer (PublicKeyCore FIPS205.core)) {q s : ℕ}
    (hashCap : ∀ pk, IsQueryBoundP (a.main pk) (SignatureAlg.IsHashQuery
      (hs := Bytes →ₒ FIPS205.Answer) (M := Message) (S := Option Bytes)) q)
    (signCap : ∀ pk, IsQueryBoundP (a.main pk) (SignatureAlg.IsSignQuery
      (hs := Bytes →ₒ FIPS205.Answer) (M := Message) (S := Option Bytes)) s) :
    ∃ (B : ℕ) (b : Adversary B Unit (PublicKeyCore FIPS205.core)),
      (∀ pk, (b.main pk).Within q s) ∧
      advantage b = (Game.securityGame FIPS205.scheme).advantage () a := by
  obtain ⟨B, fits⟩ := normalized_fits a
  refine ⟨B, ofClassical (normalized a) fits, fun pk => ?_, ?_⟩
  · apply (within_ofClassical_iff ..).2
    exact ⟨isQueryBoundP_restrictReplies _ _ _ (hashCap pk),
      isQueryBoundP_restrictReplies _ _ _ (signCap pk)⟩
  · exact (advantage_ofClassical (normalized a) fits).trans (advantage_normalized a)

end SLHDSA.SHAKE128s.QuantumGame
