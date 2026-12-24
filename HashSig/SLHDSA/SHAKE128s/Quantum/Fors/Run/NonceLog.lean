/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.RunState
public import HashSig.SLHDSA.SHAKE128s.Quantum.Classification.SigningLog
public import HashSig.SLHDSA.SHAKE128s.Quantum.Structural.ForgeryFrameDomain
public import VCVio.Quantum.Comp.HistoryInvariant
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.RunState
import all HashSig.SLHDSA.SHAKE128s.Quantum.Classification.SigningLog
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Adversary
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Wire
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Transport
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.RankPrefix
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay
import all HashSig.SLHDSA.SHAKE128s.Quantum.Structural.ForgeryFrameDomain
import all HashSig.SLHDSA.SHAKE128s.Quantum.Memo.SigningFrameDomain
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.History
import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.SigningCore

/-!
# Nonce provenance in the deferred wire signing log

Every installed nonce has a corresponding log entry. Every valid entry records
a signature carrying that nonce. Consequently a terminal digest address that
is fresh for the wire log belongs to the cache-based eligibility mask.
-/

public section

open Quantum OracleComp OracleSpec IPFunctor
namespace SLHDSA.SHAKE128s.CanonicalOverlay
open QuantumGame ForsCoverage
open QuantumComp

private abbrev NonceLogSpec (B : ℕ) := referenceSpec (QuantumGame.Address B)

/-- The installed cache and wire signing log agree on every signed frame and nonce. -/
structure NonceLogTracks (c : NonceCache) (log : Game.SigningLog) : Prop where
  /-- An installed frame occurs in the wire log. -/
  present : ∀ f n, c f = some n → ∃ entry ∈ log, entry.1.frame = some f
  /-- Every log entry with a valid frame includes a signature with its installed nonce. -/
  nonce : ∀ entry ∈ log, ∀ f, entry.1.frame = some f →
    ∃ sig : Signature, entry.2.bind Signature.fromBytes? = some sig ∧ c f = some sig.randomizer

/-- The empty log agrees with the initial nonce cache. -/
theorem nonceLogTracks_empty : NonceLogTracks (fun _ => none) [] := by
  constructor <;> simp

private theorem NonceLogTracks.append_invalid {c : NonceCache} {log : Game.SigningLog}
    (track : NonceLogTracks c log) (request : Message) (invalid : request.frame = none) :
    NonceLogTracks c (log ++ [⟨request, none⟩]) := by
  constructor
  · intro frame r present
    obtain ⟨entry, member, has⟩ := track.present frame r present
    exact ⟨entry, List.mem_append_left _ member, has⟩
  · intro entry member frame has
    rcases List.mem_append.mp member with old | added
    · exact track.nonce entry old frame has
    · obtain rfl := List.mem_singleton.mp added
      simp [invalid] at has

private theorem NonceLogTracks.append_signature {c : NonceCache} {log : Game.SigningLog}
    (track : NonceLogTracks c log) (request : Message) (frame : Bytes)
    (framed : request.frame = some frame) (nonce : Digest) (wire : Bytes) (sig : Signature)
    (parsed : Signature.fromBytes? wire = some sig) (carried : sig.randomizer = nonce)
    (known : c frame = none ∨ c frame = some nonce) :
    NonceLogTracks (Function.update c frame (some nonce))
      (log ++ [⟨request, some wire⟩]) := by
  classical
  constructor
  · intro f value written
    by_cases eq : f = frame
    · subst f
      exact ⟨⟨request, some wire⟩, List.mem_append_right _ (List.mem_singleton.mpr rfl),
        framed⟩
    · rw [Function.update_of_ne eq] at written
      obtain ⟨entry, member, has⟩ := track.present f value written
      exact ⟨entry, List.mem_append_left _ member, has⟩
  · intro entry member f has
    rcases List.mem_append.mp member with old | added
    · obtain ⟨oldSig, parsed, installed⟩ := track.nonce entry old f has
      refine ⟨oldSig, parsed, ?_⟩
      by_cases eq : f = frame
      · subst f
        rw [Function.update_self]
        rcases known with absent | same
        · exact False.elim (by rw [installed] at absent; cases absent)
        · exact same.symm.trans installed
      · rwa [Function.update_of_ne eq]
    · obtain rfl := List.mem_singleton.mp added
      obtain rfl : f = frame := (Option.some.inj (has.symm.trans framed))
      refine ⟨sig, ?_, ?_⟩
      · exact parsed
      · rw [Function.update_self, carried]

private theorem NonceLogTracks.append_reply {B : ℕ} (setup : Setup)
    {c : NonceCache} {log : Game.SigningLog} (track : NonceLogTracks c log)
    (request : Message) (r : SigningResult)
    (allowed : cacheReplyAllowed setup (B := B) (.inr request) r c) :
    NonceLogTracks (cacheAfterReply (B := B) (.inr request) r c)
      (log ++ [⟨request, r.2⟩]) := by
  classical
  cases framed : request.frame with
  | none =>
    simp only [cacheReplyAllowed, framed] at allowed
    subst r
    simpa only [cacheAfterReply, framed] using track.append_invalid request framed
  | some frame =>
    simp only [cacheReplyAllowed, framed] at allowed
    obtain ⟨nonce, word, rfl, known⟩ := allowed
    let sig := cellSig setup.warm setup.sk nonce word
    have reply : assembleSignature setup (some (nonce, word)) = some sig.toBytes := rfl
    have update : cacheAfterReply (B := B) (.inr request)
        (some (nonce, word), assembleSignature setup (some (nonce, word))) c =
        Function.update c frame (some nonce) := by
      simp only [cacheAfterReply, framed]
    rw [update]
    change NonceLogTracks _ (log ++ [⟨request, assembleSignature setup (some (nonce, word))⟩])
    rw [reply]
    exact track.append_signature request frame framed nonce sig.toBytes sig
      (Signature.fromBytes_toBytes sig) (cellSig_randomizer setup.warm setup.sk nonce word) known

/-- The terminal log detects every raw digest address excluded by the cache. -/
theorem NonceLogTracks.loggedDigestAddress_of_cache {c : NonceCache} {log : Game.SigningLog}
    (track : NonceLogTracks c log) (pk : PublicKey) {f : Bytes} {r : Digest}
    (known : c f = some r) :
    LoggedDigestAddress pk (loggedNonce log) log (Hashing.messageInput r pk f) := by
  classical
  obtain ⟨entry, member, has⟩ := track.present f r known
  refine ⟨entry, member, f, has, ?_⟩
  have present : ∃ e ∈ log, e.1.frame = some f := ⟨entry, member, has⟩
  obtain ⟨sig, parsed, value⟩ :=
    track.nonce present.choose present.choose_spec.1 f present.choose_spec.2
  have same : sig.randomizer = r := Option.some.inj (value.symm.trans known)
  rw [loggedNonce, dite_eq_left present, parsed, Option.map_some, Option.getD_some, same]

private abbrev LogValid {B : ℕ} (setup : Setup) {A C : QReg} {α : Type}
    (P : NonceCache → α → Prop) (x : QComp (NonceLogSpec B) A C α) (c : NonceCache) : Prop :=
  HistoryValid (fun _ _ h => h) cacheAfterReply
    (fun o r _ => (LocalSig.Interp.instruments o).branch r ≠ 0)
    (cacheReplyAllowed setup) (fun c _ y => P c y.2) x c

variable {B : ℕ} {setup : Setup} {A C F E : QReg} {α β : Type} {c : NonceCache}

private theorem logValid_bind
    {P : NonceCache → α → Prop} {Q : NonceCache → β → Prop}
    (x : QComp (NonceLogSpec B) A C α) (k : α → QComp (NonceLogSpec B) C F β)
    (hx : LogValid setup P x c)
    (hk : ∀ g a, P g a → LogValid setup Q (k a) g) :
    LogValid setup Q (x.bind k) c := by
  refine QuantumComp.historyValid_bind (Z := QuantumComp₂.Leaf C α) (T := QuantumComp₂.Leaf F β)
    (fun _ _ h => h) _ _ _ (fun h _ y => P h y.2)
    (fun h reg (y : QuantumComp₂.Leaf F β reg) => Q h y.2) x _ c hx ?_
  rintro state _ ⟨rfl, a⟩ ha
  exact hk state a ha

private theorem logValid_act (P : NonceCache → α → Prop)
    (op : SubInstrument A C α)
    (hp : ∀ b, op.branch b ≠ 0 → P c b) :
    LogValid setup P (QComp.act (spec := NonceLogSpec B) op) c :=
  hp

private theorem logValid_query (i : (NonceLogSpec B).Port) (W : QReg)
    (e : A ≃ (NonceLogSpec B).In i × W)
    (P : NonceCache → (NonceLogSpec B).Result i → Prop)
    (hp : ∀ r, cacheReplyAllowed setup i r c → P (cacheAfterReply i r c) r) :
    LogValid setup P (QuantumComp₂.query (L := LocalSig.instruments.{0}) i W e) c :=
  hp

private theorem logValid_callBasis (i : (NonceLogSpec B).Port) (W : QReg)
    (a : (NonceLogSpec B).In i) (read : (NonceLogSpec B).Out i → (NonceLogSpec B).Result i → α)
    (P : NonceCache → α → Prop)
    (hp : ∀ r, cacheReplyAllowed setup i r c →
      ∀ out, P (cacheAfterReply i r c) (read out r)) :
    LogValid setup P (QComp.callBasis i W a read) c := by
  unfold QComp.callBasis
  refine logValid_bind (P := fun state _ => state = c) _ _
    (logValid_act _ _ (fun _ _ => rfl)) ?_
  intro state _ hs
  subst state
  refine logValid_bind (P := fun g r =>
    cacheReplyAllowed setup i r c ∧ g = cacheAfterReply i r c) _ _
    (logValid_query (A := QReg.of ((NonceLogSpec B).In i × W)) i W (Equiv.refl _)
      _ (fun r hr => ⟨hr, rfl⟩)) ?_
  rintro _ r ⟨hr, rfl⟩
  apply logValid_act
  intro b hb
  by_contra no
  exact hb (callBasisMeasure_branch_eq_zero_of_notMem_range i W read r b
    (fun out eq => no (eq ▸ hp r hr out)))

private theorem block_nonceLog_valid
    (p : OracleComp (Game.World FIPS205.Answer + Game.SigningSpec) α)
    (fits : Fits B p) (log : Game.SigningLog) (track : NonceLogTracks c log) :
    LogValid setup (fun state a => NonceLogTracks state a.2) (block E p fits log) c := by
  induction p using OracleComp.inductionOn generalizing c log with
  | pure a => exact track
  | query_bind t k ih =>
    rw [block, OracleComp.construct_query_bind]
    let W := QReg.of (Workspace B E)
    rcases t with (n | raw) | msg
    · refine logValid_bind (P := fun state _ => state = c) _ _
        (logValid_act _ _ (fun _ _ => rfl)) ?_
      rintro _ a rfl
      exact ih a _ _ track
    · refine logValid_bind (P := fun state _ => state = c) _ _
        (logValid_callBasis (.inl ()) W _ _ _ fun _ _ _ => rfl) ?_
      rintro _ a rfl
      exact ih a _ _ track
    · refine logValid_bind
        (P := fun state sig => NonceLogTracks state (log ++ [⟨msg, sig⟩]))
        _ _ (logValid_callBasis (.inr msg) W () _ _ ?_) ?_
      · exact fun r hr _ => track.append_reply setup msg r hr
      · exact fun _ sig hs => ih sig _ _ hs

/-- At each terminal outcome of the wire compiler, the actual signing log agrees with
the nonces installed by the preceding signing replies. -/
theorem wireProgram_nonceLog_valid (p : Program B E) (log : Game.SigningLog)
    (track : NonceLogTracks c log) :
    HistoryValid (fun _ _ h => h) cacheAfterReply
      (fun o r _ => (LocalSig.Interp.instruments o).branch r ≠ 0)
      (cacheReplyAllowed setup) (fun state _ y => NonceLogTracks state y.2.2)
      (wireProgram p log) c := by
  change LogValid setup (fun state a => NonceLogTracks state a.2) (wireProgram p log) c
  induction p generalizing c log with
  | finish g => exact track
  | block p fits k ih =>
    rw [wireProgram]
    refine logValid_bind _ _ (block_nonceLog_valid p fits log track) ?_
    exact fun _ a ha => ih a.1 a.2 ha
  | hash k ih =>
    rw [wireProgram]
    refine logValid_bind (P := fun state _ => state = c) _ _
      (logValid_query (B := B) (A := QReg.of (Workspace B E))
        (.inl ()) E (exposeWire B E) _ (fun _ _ => rfl)) ?_
    intro state _ hs
    subst state
    refine logValid_bind (P := fun state _ => state = c) _ _
      (logValid_act _ _ (fun _ _ => rfl)) ?_
    rintro _ _ rfl
    exact ih log track
  | act op k ih =>
    rw [wireProgram]
    refine logValid_bind (P := fun state _ => state = c) _ _
      (logValid_act _ _ (fun _ _ => rfl)) ?_
    rintro _ b rfl
    exact ih b log track

private theorem nonceHistory_withFrameCover
    {Z : QReg → Type} {P : NonceCache → ∀ U, Z U → Prop} {Q : ∀ U, Z U → Prop}
    (p : QuantumComp LocalSig.instruments (NonceLogSpec B) Z A) (h : List HashOutput)
    (cacheValid : HistoryValid (fun _ _ h => h) cacheAfterReply
      (fun o b _ => (LocalSig.Interp.instruments o).branch b ≠ 0)
      (cacheReplyAllowed setup) P p c)
    (frameValid : HistoryValid (fun _ _ h => h) (referenceLedger (QuantumGame.Address B))
      (fun o b _ => (LocalSig.Interp.instruments o).branch b ≠ 0)
      (fun i r _ => replyAllowed i r) (fun _ U y => Q U y) p h) :
    HistoryValid (fun _ _ h => h) cacheAfterReply
      (fun o b _ => (LocalSig.Interp.instruments o).branch b ≠ 0)
      (cacheReplyAllowed setup) (fun c U y => P c U y ∧ Q U y) p c := by
  induction p using QuantumComp.inductionOn generalizing c h with
  | pure U y => exact ⟨cacheValid, frameValid⟩
  | primBind U o k ih =>
    intro b allowed
    exact ih b h (cacheValid b allowed) (frameValid b allowed)
  | queryBind U i W e k ih =>
    intro b allowed
    exact ih b (referenceLedger (QuantumGame.Address B) i b h)
      (cacheValid b allowed) (frameValid b (replyAllowed_of_cacheReplyAllowed setup i b c allowed))

/-- Every live terminal outcome of the stock deferred run has valid nonce provenance
and a forgery frame in the finite raw-domain cover. -/
theorem wireProgram_forsTerminal_valid (setup : Setup)
    (a : Adversary B E (PublicKeyCore FIPS205.core)) :
    HistoryValid (fun _ _ h => h) cacheAfterReply
      (fun o r _ => (LocalSig.Interp.instruments o).branch r ≠ 0)
      (cacheReplyAllowed setup)
      (fun c _ y => NonceLogTracks c y.2.2 ∧
        ∀ f, y.2.1.message.frame = some f → f ∈ referenceForgeryFrames a)
      (wireProgram (a.main (Bridge.pkMap setup.pk)) []) (fun _ => none) := by
  exact nonceHistory_withFrameCover _ []
    (wireProgram_nonceLog_valid _ [] nonceLogTracks_empty)
    (forgery_frames_valid a setup.pk [])

end SLHDSA.SHAKE128s.CanonicalOverlay
