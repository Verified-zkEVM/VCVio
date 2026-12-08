/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.FirstFrameSigning
public import VCVio.Quantum.Oracle.DomainEmbedding
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay

/-!
# Base-table calls for the fresh covered-digest event

The honest signer and the terminal coverage test read their raw digests in the
computational basis while preserving the caller's workspace.
-/

public section

open Quantum OracleComp
namespace SLHDSA.SHAKE128s.CanonicalOverlay

open ForsCoverage

/-- Decode the full additive table with the reference experiment's off-domain default. -/
noncomputable def rawBase (D : Finset Bytes) (H : D → DigestBits) : Bytes → HashOutput :=
  extendTable (R := fun _ : Bytes => HashOutput) D (fun x => bitsEquiv.symm (H x))

/-- Inside the domain the decoded table reads the additive table. -/
@[simp] theorem rawBase_val (D : Finset Bytes) (H : D → DigestBits) (x : D) :
    rawBase D H x.1 = bitsEquiv.symm (H x) := by
  rw [rawBase, extendTable_subtype]

/-- Outside the domain the decoded table reads the stock default. -/
theorem rawBase_of_notMem (D : Finset Bytes) (H : D → DigestBits) {x : Bytes} (hx : x ∉ D) :
    rawBase D H x = Classical.arbitrary HashOutput := by
  simp only [rawBase, extendTable, hx, dite_false]

/-- Read a raw base-table entry without disturbing the held register, and return a
classical function of the 30-byte answer. Off-domain inputs use the stock default. -/
noncomputable def coverageRead {α : Type} (D : Finset Bytes) (W : QReg) (input : Bytes)
    (observe : HashOutput → α) : QComp (qromSpec D DigestBits) W W α :=
  if hp : input ∈ D then
    (QComp.callBasis (spec := qromSpec D DigestBits) () W ((⟨input, hp⟩ : D), 0)
      (fun p _ => p.2)).bind fun y => QuantumComp₂.pure (observe (bitsEquiv.symm y))
  else QuantumComp₂.pure (observe (Classical.arbitrary HashOutput))

/-- Inside the domain the coverage read is one basis read of the input's cell. -/
theorem coverageRead_of_mem {α : Type} (D : Finset Bytes) (W : QReg) {input : Bytes}
    (observe : HashOutput → α) (hp : input ∈ D) :
    coverageRead D W input observe =
      (QComp.callBasis (spec := qromSpec D DigestBits) () W ((⟨input, hp⟩ : D), 0)
        (fun p _ => p.2)).bind fun y => QuantumComp₂.pure (observe (bitsEquiv.symm y)) := by
  rw [coverageRead, dite_eq_left hp]

/-- Outside the domain the coverage read returns the observation of the stock default without a
query. -/
theorem coverageRead_of_notMem {α : Type} (D : Finset Bytes) (W : QReg) {input : Bytes}
    (observe : HashOutput → α) (hp : input ∉ D) :
    coverageRead D W input observe =
      QuantumComp₂.pure (observe (Classical.arbitrary HashOutput)) := by
  rw [coverageRead, dite_eq_right hp]

/-- The basis read returns exactly the reference answer and preserves the full held state. -/
theorem run₂_coverageRead {α : Type} (D : Finset Bytes) (H : D → DigestBits)
    (W : QReg) (input : Bytes) (observe : HashOutput → α) :
    (additiveOracleRuntime H).run₂ .instruments (coverageRead D W input observe) =
      SubInstrument.pure (observe (rawBase D H input)) := by
  classical
  by_cases hp : input ∈ D
  · let x : D := ⟨input, hp⟩
    have fixed : (additiveOracleRuntime H).run₂ .instruments
        (QComp.callBasis (spec := qromSpec D DigestBits) () W (x, 0) (fun p _ => p.2)) =
        SubInstrument.pure (H x) := by
      apply DSubInstrument.ext
      funext y
      rw [AdditiveOracle.branch_read]
      by_cases hy : H x = y
      · subst y
        simp only [ite_true, SubInstrument.branch_pure_self]
      · simp only [hy, ite_false, SubInstrument.branch_pure_of_ne (Ne.symm hy)]
    simp only [coverageRead, dite_eq_left hp, QuantumRuntime.run₂_bind, QuantumRuntime.run₂_pure]
    rw [fixed, SubInstrument.pure_bind]
    simp [rawBase, extendTable, hp, x]
  · simp [coverageRead, rawBase, extendTable, hp]

/-- Execute the reference signing port using one basis read at the memoized nonce. -/
noncomputable def coverageSign (D : Finset Bytes) (W : QReg) (setup : Setup)
    (memo : Bytes → Digest) (request : Message) : QComp (qromSpec D DigestBits) W W SigningResult :=
  match request.frame with
  | none => QuantumComp₂.pure (none, none)
  | some frame =>
    let nonce := memo frame
    coverageRead D W (Hashing.messageInput nonce setup.pk frame) fun digest =>
      let draw := some (nonce, digest)
      (draw, assembleSignature setup draw)

/-- On every publicly separated setup the basis read produces the complete signing
result of the open table at the incoming ledger, including on repeated requests. -/
theorem run₂_coverageSign (D : Finset Bytes) (H : D → DigestBits) (W : QReg) (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (memo : Bytes → Digest) (served : List HashOutput) (request : Message) :
    (additiveOracleRuntime H).run₂ .instruments (coverageSign D W setup memo request) =
      SubInstrument.pure (signingResult memo setup (reference setup served (rawBase D H))
        request) := by
  cases hf : request.frame with
  | none => simp [coverageSign, signingResult, drawSigningDigest, assembleSignature, hf]
  | some frame => simp only [coverageSign, hf, run₂_coverageRead,
      signingResult_of_frame setup separated _ memo served request frame hf]

open Classical in
/-- Test freshness and leaf coverage at the digest named by the actual terminal
signature. Invalid frames and malformed signatures end the test immediately. -/
noncomputable def terminalCoverageCall (D : Finset Bytes) (W : QReg) (setup : Setup)
    (memo : Bytes → Digest) (served : List HashOutput) (forge : Game.Forgery)
    (log : Game.SigningLog) : QComp (qromSpec D DigestBits) W W Bool :=
  match forge.message.frame, Signature.fromBytes? forge.signature with
  | some frame, some sig =>
    coverageRead D W (Hashing.messageInput sig.randomizer setup.pk frame) fun digest =>
      decide (FreshCoveredDigest setup (fun _ => digest) memo served forge log)
  | _, _ => QuantumComp₂.pure false

open Classical in
/-- At a framed message and a parsed signature, the terminal call reads the forged message-digest
input and decides the fresh covered-digest predicate at the digest it reads. -/
theorem terminalCoverageCall_of_parsed (D : Finset Bytes) (W : QReg) (setup : Setup)
    (memo : Bytes → Digest) (served : List HashOutput) (forge : Game.Forgery)
    (log : Game.SigningLog) {frame : Bytes} {sig : Signature}
    (framed : forge.message.frame = some frame)
    (parsed : Signature.fromBytes? forge.signature = some sig) :
    terminalCoverageCall D W setup memo served forge log =
      coverageRead D W (Hashing.messageInput sig.randomizer setup.pk frame) fun digest =>
        decide (FreshCoveredDigest setup (fun _ => digest) memo served forge log) := by
  rw [terminalCoverageCall, framed, parsed]

/-- Without a framed message and a parsed signature, the terminal call rejects without a
query. -/
theorem terminalCoverageCall_of_not_parsed (D : Finset Bytes) (W : QReg) (setup : Setup)
    (memo : Bytes → Digest) (served : List HashOutput) (forge : Game.Forgery)
    (log : Game.SigningLog)
    (unparsed : ∀ frame sig, forge.message.frame = some frame →
      Signature.fromBytes? forge.signature ≠ some sig) :
    terminalCoverageCall D W setup memo served forge log = QuantumComp₂.pure false := by
  rw [terminalCoverageCall]
  cases hf : forge.message.frame with
  | none => rfl
  | some frame =>
    cases hs : Signature.fromBytes? forge.signature with
    | none => rfl
    | some sig => exact absurd hs (unparsed frame sig hf)

open Classical in
/-- The terminal call decides the stock fresh covered-digest predicate at each
fixed table. Its read preserves the terminal workspace and the entire signing log. -/
theorem run₂_terminalCoverageCall (D : Finset Bytes) (H : D → DigestBits) (W : QReg)
    (setup : Setup) (memo : Bytes → Digest) (served : List HashOutput) (forge : Game.Forgery)
    (log : Game.SigningLog) :
    (additiveOracleRuntime H).run₂ .instruments
      (terminalCoverageCall D W setup memo served forge log) =
      SubInstrument.pure
        (decide (FreshCoveredDigest setup (rawBase D H) memo served forge log)) := by
  cases hf : forge.message.frame <;> cases hs : Signature.fromBytes? forge.signature <;>
    simp [terminalCoverageCall, hf, hs, run₂_coverageRead, FreshCoveredDigest]

end SLHDSA.SHAKE128s.CanonicalOverlay
