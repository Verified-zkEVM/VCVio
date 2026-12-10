/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Repeat
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Memo
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Memo
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Transport
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Calls
import all HashSig.SLHDSA.SHAKE128s.Quantum.Memo.SigningFrameDomain
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay

/-!
# Recorded answers in the deferred signing history

Each signed frame keeps its installed nonce and the raw digest returned by the
first signing read. Later calls preserve this recorded answer in the private
database. Repeated requests return the signatures at those recorded addresses
and preserve the disclosed leaf sets.
-/

public section

open Quantum OracleComp OracleSpec
open scoped ENNReal

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumGame ForsCoverage RandomizerGate QuantumComp CanonicalAvailability

/-- A frame's installed signing nonce paired with the digest read at that nonce. -/
abbrev SigningRecords := Bytes → Option (Digest × HashOutput)

/-- The nonce cache, disclosure ledger and compressed database agree with the
per-frame signing records. Repeated reads can add duplicate ledger entries. -/
structure RecordedSigningHistory (D : Finset Bytes) (setup : Setup)
    {A : Type*} (records : SigningRecords) (cache : NonceCache) (ledger : List HashOutput)
    (ρ : Matrix (A × Database D DigestBits) (A × Database D DigestBits) ℂ) : Prop where
  /-- The oracle register represents a total table. -/
  total : CompressedTotalTable ρ
  /-- The cache stores the nonce of each record. -/
  nonce_eq : ∀ f, cache f = (records f).map Prod.fst
  /-- The ledger and the records contain the same digests. -/
  ledger_mem_iff : ∀ word, word ∈ ledger ↔ ∃ f nonce, records f = some (nonce, word)
  /-- Every record fixes the complete raw answer at its own signing address. -/
  recorded : ∀ f nonce word, records f = some (nonce, word) →
    ∃ inside : Hashing.messageInput nonce setup.pk f ∈ D,
      CompressedRecordedAnswer ⟨_, inside⟩ (bitsEquiv word) ρ

/-- The empty database, empty cache and empty ledger agree before any signing. -/
theorem recordedSigningHistory_init (D : Finset Bytes) (setup : Setup)
    {A : QReg} (ρ : SubState A) :
    RecordedSigningHistory D setup (fun _ => none) (fun _ => none) []
      (ρ.prod (compressedRuntime D DigestBits).init).matrix := by
  refine ⟨compressedTotalTable_prod_init ρ, fun _ => rfl, fun word => ?_, ?_⟩
  · simp
  · simp

private theorem RecordedSigningHistory.run₂ {D : Finset Bytes} {setup : Setup}
    {A W : QReg} {α : Type} {records : SigningRecords} {cache : NonceCache}
    {ledger : List HashOutput} {ρ : Matrix (A × Database D DigestBits)
      (A × Database D DigestBits) ℂ}
    (history : RecordedSigningHistory D setup records cache ledger ρ)
    (p : QComp (qromSpec D DigestBits) A W α) (outcome : α) :
    RecordedSigningHistory D setup records cache ledger
      (((compressedRuntime D DigestBits).run₂ .instruments p).branch outcome ρ) := by
  rw [QuantumRuntime.branch_run₂]
  exact ⟨history.total.run_compressedRuntime .instruments p _,
    history.nonce_eq, history.ledger_mem_iff, fun f nonce word known => by
      obtain ⟨inside, answer⟩ := history.recorded f nonce word known
      exact ⟨inside, answer.run .instruments p _⟩⟩

/-- A local instrument on the workspace keeps the recorded signing history on each of its
post-states. -/
theorem RecordedSigningHistory.localPost {D : Finset Bytes} {setup : Setup}
    {A W : QReg} {α : Type} {records : SigningRecords} {cache : NonceCache}
    {ledger : List HashOutput} {ρ : SubState (A × Database D DigestBits)}
    (history : RecordedSigningHistory D setup records cache ledger ρ.matrix)
    (op : SubInstrument A W α) (b : α) :
    RecordedSigningHistory D setup records cache ledger
      ((op.frame (compressedRuntime D DigestBits).D).post ρ b).matrix := by
  rw [DSubInstrument.matrix_post]
  have same : (compressedRuntime D DigestBits).run₂ .instruments (QComp.act op) =
      op.frame (compressedRuntime D DigestBits).D := by
    rw [QuantumRuntime.run₂_act, SubInstrument.bind_pure]
  rw [← same]
  exact history.run₂ _ b

private theorem NonceCache.installed_of_some {cache : NonceCache} {frame : Bytes} {nonce : Digest}
    (known : cache frame = some nonce) : cache.installed frame = nonce := by
  simp [NonceCache.installed, known]

private theorem RecordedSigningHistory.record_of_nonce {D : Finset Bytes} {setup : Setup}
    {A : Type*} {records : SigningRecords} {cache : NonceCache} {ledger : List HashOutput}
    {ρ : Matrix (A × Database D DigestBits) (A × Database D DigestBits) ℂ}
    (history : RecordedSigningHistory D setup records cache ledger ρ)
    {frame : Bytes} {nonce : Digest} (known : cache frame = some nonce) :
    ∃ word, records frame = some (nonce, word) := by
  rw [history.nonce_eq] at known
  cases h : records frame with
  | none => simp [h] at known
  | some answer =>
    obtain ⟨value, word⟩ := answer
    simp only [h, Option.map_some, Option.some.injEq] at known
    exact ⟨word, by simp [known]⟩

private noncomputable def signingReply (setup : Setup)
    (nonce : Digest) (word : HashOutput) : SigningResult :=
  (some (nonce, word), assembleSignature setup (some (nonce, word)))

private theorem run₂_coveragePort_sign_branch {B : ℕ} (D : Finset Bytes)
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D) (setup : Setup)
    (nonce : Bytes → Digest) {A : QReg} (request : Message) (W : QReg) (e : A ≃ Unit × W)
    (ledger : List HashOutput) (result : SigningResult)
    (ρ : Matrix (A × Database D DigestBits) (A × Database D DigestBits) ℂ) :
    ((compressedRuntime D DigestBits).run₂ .instruments
      (coveragePort D inside setup nonce (.inr request) W e ledger)).branch result ρ =
    ((compressedRuntime D DigestBits).run₂ .instruments
      (coverageSign D (QReg.of (Unit × W)) setup nonce request)).branch result
      (((SubInstrument.relabel e).frame (compressedRuntime D DigestBits).D).branch () ρ) := by
  change ((compressedRuntime D DigestBits).run₂ .instruments
    ((QComp.act (B := QReg.of (Unit × W)) (SubInstrument.relabel e)).bind
      fun _ => coverageSign D (QReg.of (Unit × W)) setup nonce request)).branch result ρ = _
  rw [QuantumRuntime.run₂_act_bind, DSubInstrument.branch_bind_unit]
  rfl

private theorem coverageSign_reply_of_ne_zero {D : Finset Bytes} (setup : Setup)
    (memo : Bytes → Digest) {A : QReg} (request : Message) {frame : Bytes}
    (valid : request.frame = some frame)
    (inside : Hashing.messageInput (memo frame) setup.pk frame ∈ D)
    (result : SigningResult) {ρ : Matrix (A × Database D DigestBits)
      (A × Database D DigestBits) ℂ}
    (nonzero : ((compressedRuntime D DigestBits).run₂ .instruments
      (coverageSign D A setup memo request)).branch result ρ ≠ 0) :
    ∃ word, result = signingReply setup (memo frame) word := by
  classical
  by_contra missing
  apply nonzero
  simp only [coverageSign, valid, coverageRead, dite_eq_left inside, QuantumRuntime.run₂_bind,
    QuantumRuntime.run₂_pure, SubInstrument.bind, DSubInstrument.branch_bind_apply]
  push Not at missing
  simp only [signingReply] at missing
  simp_rw [SubInstrument.branch_pure_of_ne (missing _), LinearMap.zero_apply]
  exact tsum_zero

/-- A repeat exposes the recorded digest and gives exactly the same branch as
a pure return after exposing the source port's register. -/
theorem RecordedSigningHistory.repeatPort {B : ℕ} {D : Finset Bytes}
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D) {setup : Setup} {A : QReg}
    {records : SigningRecords} {cache : NonceCache} {ledger : List HashOutput}
    {ρ : SubState (A × Database D DigestBits)}
    (history : RecordedSigningHistory D setup records cache ledger ρ.matrix)
    (request : Message) (W : QReg) (e : A ≃ Unit × W)
    {frame : Bytes} (valid : request.frame = some frame)
    {nonce : Digest} (known : cache frame = some nonce) :
    ∃ word, records frame = some (nonce, word) ∧ word ∈ ledger ∧
      ∀ result, ((compressedRuntime D DigestBits).run₂ .instruments
        (coveragePort D inside setup cache.installed (.inr request) W e ledger)).branch result
            ρ.matrix =
        (SubInstrument.pure (some (nonce, word), assembleSignature setup (some (nonce, word)))
          : SubInstrument ((Unit × W) × Database D DigestBits) _ SigningResult).branch result
          (((SubInstrument.relabel e).frame (compressedRuntime D DigestBits).D).branch ()
            ρ.matrix) := by
  obtain ⟨word, has⟩ := history.record_of_nonce known
  refine ⟨word, has, (history.ledger_mem_iff word).mpr ⟨frame, nonce, has⟩, fun result => ?_⟩
  let op := SubInstrument.relabel (B := QReg.of (Unit × W)) e
  let exposed := (op.frame (compressedRuntime D DigestBits).D).post ρ ()
  have hExp := history.localPost op ()
  obtain ⟨address, answer⟩ := hExp.recorded frame nonce word has
  have value : cache.installed frame = nonce := NonceCache.installed_of_some known
  change SigningResult at result
  erw [run₂_coveragePort_sign_branch]
  change ((compressedRuntime D DigestBits).run₂ .instruments
    (coverageSign D (QReg.of (Unit × W)) setup cache.installed request)).branch
      result exposed.matrix = (SubInstrument.pure _).branch result exposed.matrix
  have hx : Hashing.messageInput (cache.installed frame) setup.pk frame ∈ D := by
    rw [value]
    exact address
  have ha : CompressedRecordedAnswer ⟨_, hx⟩ (bitsEquiv word) exposed.matrix := by
    rw [show (⟨_, hx⟩ : D) = ⟨_, address⟩ from Subtype.ext (congrArg
      (fun r => Hashing.messageInput r setup.pk frame) value)]
    exact answer
  rw [run₂_coverageSign_recorded setup cache.installed request valid hx word ha result, value]

private theorem RecordedSigningHistory.appendKnown {D : Finset Bytes} {setup : Setup}
    {A : Type*} {records : SigningRecords} {cache : NonceCache} {ledger : List HashOutput}
    {ρ : Matrix (A × Database D DigestBits) (A × Database D DigestBits) ℂ}
    (history : RecordedSigningHistory D setup records cache ledger ρ)
    {word : HashOutput} (old : word ∈ ledger) :
    RecordedSigningHistory D setup records cache (ledger ++ [word]) ρ := by
  refine ⟨history.total, history.nonce_eq, fun y => ?_, history.recorded⟩
  rw [← history.ledger_mem_iff]
  simp only [List.mem_append, List.mem_singleton]
  exact or_iff_left_of_imp (fun he => he ▸ old)

private theorem RecordedSigningHistory.insert {D : Finset Bytes} {setup : Setup}
    {A : Type*} {records : SigningRecords} {cache : NonceCache} {ledger : List HashOutput}
    {ρ : Matrix (A × Database D DigestBits) (A × Database D DigestBits) ℂ}
    (history : RecordedSigningHistory D setup records cache ledger ρ)
    {frame : Bytes} {nonce : Digest} {word : HashOutput} (absent : records frame = none)
    (inside : Hashing.messageInput nonce setup.pk frame ∈ D)
    (answer : CompressedRecordedAnswer ⟨_, inside⟩ (bitsEquiv word) ρ) :
    RecordedSigningHistory D setup (Function.update records frame (some (nonce, word)))
      (Function.update cache frame (some nonce)) (ledger ++ [word]) ρ := by
  classical
  refine ⟨history.total, fun f => ?_, fun y => ?_, fun f r y has => ?_⟩
  · by_cases same : f = frame
    · subst f
      simp
    · simp [Function.update_of_ne same, history.nonce_eq]
  · rw [List.mem_append, List.mem_singleton, history.ledger_mem_iff]
    constructor
    · rintro (⟨f, r, has⟩ | rfl)
      · have ne : f ≠ frame := fun same => by subst f; simp [absent] at has
        exact ⟨f, r, by rwa [Function.update_of_ne ne]⟩
      · exact ⟨frame, nonce, Function.update_self ..⟩
    · rintro ⟨f, r, has⟩
      by_cases same : f = frame
      · subst f
        rw [Function.update_self, Option.some.injEq, Prod.mk.injEq] at has
        exact Or.inr has.2.symm
      · exact Or.inl ⟨f, r, by rwa [Function.update_of_ne same] at has⟩
  · by_cases same : f = frame
    · subst f
      rw [Function.update_self, Option.some.injEq, Prod.mk.injEq] at has
      rcases has with ⟨rfl, rfl⟩
      exact ⟨inside, answer⟩
    · apply history.recorded f r y
      rwa [Function.update_of_ne same] at has

private theorem RecordedSigningHistory.absent_record {D : Finset Bytes} {setup : Setup}
    {A : Type*} {records : SigningRecords} {cache : NonceCache} {ledger : List HashOutput}
    {ρ : Matrix (A × Database D DigestBits) (A × Database D DigestBits) ℂ}
    (history : RecordedSigningHistory D setup records cache ledger ρ)
    {frame : Bytes} (absent : cache frame = none) : records frame = none := by
  rw [history.nonce_eq] at absent
  simpa using absent

/-- Each nonzero first-signing branch installs its nonce and records the raw digest
that the actual basis read returned. -/
theorem RecordedSigningHistory.freshPort {B : ℕ} {D : Finset Bytes}
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D) {setup : Setup} {A : QReg}
    {records : SigningRecords} {cache : NonceCache} {ledger : List HashOutput}
    {ρ : SubState (A × Database D DigestBits)}
    (history : RecordedSigningHistory D setup records cache ledger ρ.matrix)
    (request : Message) (W : QReg) (e : A ≃ Unit × W) {frame : Bytes}
    (valid : request.frame = some frame) (absent : cache frame = none)
    (nonce : Digest) (mem : Hashing.messageInput nonce setup.pk frame ∈ D)
    (result : SigningResult)
    (live : let given : NonceCache := Function.update cache frame (some nonce)
      (((compressedRuntime D DigestBits).run₂ .instruments
        (coveragePort D inside setup given.installed (.inr request) W e ledger)).post
        ρ result).matrix ≠ 0) :
    ∃ word, result = (some (nonce, word), assembleSignature setup (some (nonce, word))) ∧
      let given : NonceCache := Function.update cache frame (some nonce)
      let call := coveragePort D inside setup given.installed (.inr request) W e ledger
      RecordedSigningHistory D setup (Function.update records frame (some (nonce, word))) given
        (serveSigningDigest ledger result.1)
        (((compressedRuntime D DigestBits).run₂ .instruments call).post ρ result).matrix := by
  let given : NonceCache := Function.update cache frame (some nonce)
  let op := SubInstrument.relabel (B := QReg.of (Unit × W)) e
  let exposed := (op.frame (compressedRuntime D DigestBits).D).post ρ ()
  let call := coveragePort D inside setup given.installed (.inr request) W e ledger
  have val : given.installed frame = nonce := NonceCache.installed_of_some (Function.update_self ..)
  have raw : Hashing.messageInput (given.installed frame) setup.pk frame ∈ D :=
    val.symm ▸ mem
  have signLive : ((compressedRuntime D DigestBits).run₂ .instruments
      (coverageSign D (QReg.of (Unit × W)) setup given.installed request)).branch result
      exposed.matrix ≠ 0 := by
    change (((compressedRuntime D DigestBits).run₂ .instruments call).post
      ρ result).matrix ≠ 0 at live
    erw [DSubInstrument.matrix_post, run₂_coveragePort_sign_branch] at live
    exact live
  obtain ⟨word, produced⟩ := coverageSign_reply_of_ne_zero setup given.installed request
    valid raw result signLive
  have reply : result = signingReply setup nonce word := by
    simpa only [val] using produced
  refine ⟨word, reply, ?_⟩
  have prior := history.run₂ call result
  erw [← DSubInstrument.matrix_post] at prior
  rw [reply]
  change RecordedSigningHistory D setup _ given (ledger ++ [word])
    (((compressedRuntime D DigestBits).run₂ .instruments call).post
      ρ (signingReply setup nonce word)).matrix
  rw [reply] at prior
  apply prior.insert (history.absent_record absent) mem
  erw [DSubInstrument.matrix_post, run₂_coveragePort_sign_branch]
  have read := record_coverageSign setup given.installed request valid raw word
    (history.localPost op ()).total
  change CompressedRecordedAnswer (⟨_, mem⟩ : D) (bitsEquiv word)
    (((compressedRuntime D DigestBits).run₂ .instruments
      (coverageSign D (QReg.of (Unit × W)) setup given.installed request)).branch
        (signingReply setup nonce word) exposed.matrix)
  simpa only [val, signingReply] using read

private theorem signingReply_allowed {B : ℕ} (request : Message) (setup : Setup)
    (nonce : Digest) (word : HashOutput) :
    replyAllowed (B := B) (.inr request) (signingReply setup nonce word) :=
  ⟨some (cellSig setup.warm setup.sk nonce word), rfl⟩

variable {B : ℕ} (D : Finset Bytes) (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
  (setup : Setup) (S : Finset Bytes)

/-- A terminal payoff on an unnormalized coverage-program branch. -/
abbrev CoveragePayoff (D : Finset Bytes) (Z : QReg → Type) :=
  ∀ U, Z U → List HashOutput → SubState (U × Database D DigestBits) → ℝ≥0∞

end SLHDSA.SHAKE128s.CanonicalOverlay
