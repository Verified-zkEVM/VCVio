/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Adversary
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Hybrid
public import VCVio.Quantum.Comp.HistoryInvariant
import HashSig.SLHDSA.SHAKE128s.Proof.SignatureCanonical
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Adversary
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.RankPrefix
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Terminal
import VCVio.Quantum.Comp.Simulation

/-!
# The wire signing log and its digest ledger

In the publicly separated reference game, each valid signing call draws its
memoized randomizer and reads its digest from the base table. The ordered wire
log records every reply, including invalid and repeated requests. The digest
ledger records the draws of valid requests in the same order.
-/

public section

open Quantum OracleComp OracleSpec

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumGame

/-- The digest ledger records valid signing requests in wire log order. Every entry
remembers the memoized response, including an absent response for an invalid request. -/
def SigningLogTracks (setup : Setup) (table : Bytes → HashOutput) (memo : Bytes → Digest)
    (log : Game.SigningLog) (served : List HashOutput) : Prop :=
  served =
    log.filterMap (fun entry => (drawSigningDigest table setup.pk memo entry.1).map Prod.snd) ∧
    ∀ entry ∈ log, entry.2 = (signingResult memo setup table entry.1).2

/-- Empty signing histories agree. -/
theorem signingLogTracks_empty (setup : Setup) (table : Bytes → HashOutput)
    (memo : Bytes → Digest) : SigningLogTracks setup table memo [] [] := by
  simp [SigningLogTracks]

/-- Append the actual reply to the wire log and any digest drawn by the signer to the
ledger. Invalid requests return no signature and record no digest. -/
theorem SigningLogTracks.sign {setup : Setup} {table : Bytes → HashOutput}
    {memo : Bytes → Digest} {log : Game.SigningLog} {served : List HashOutput}
    (h : SigningLogTracks setup table memo log served) (request : Message) :
    let r := signingResult memo setup table request
    SigningLogTracks setup table memo (log ++ [⟨request, r.2⟩])
      (serveSigningDigest served r.1) := by
  intro r
  constructor
  · rw [List.filterMap_append, ← h.1]
    change serveSigningDigest served (drawSigningDigest table setup.pk memo request) = _
    cases hd : drawSigningDigest table setup.pk memo request <;>
      simp [serveSigningDigest, hd]
  · intro entry he
    rcases List.mem_append.mp he with hl | hs
    · exact h.2 entry hl
    · obtain rfl := List.mem_singleton.mp hs
      rfl

/-- With public prefix separation, the digest read by the signer is always in the base table. -/
theorem signingResult_reference_eq_base (setup : Setup)
    (separate : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (served : List HashOutput) (base : Bytes → HashOutput) (memo : Bytes → Digest)
    (request : Message) :
    signingResult memo setup (reference setup served base) request =
      signingResult memo setup base request := by
  unfold signingResult drawSigningDigest
  cases h : request.frame with
  | none => rfl
  | some frame =>
    simp only [Option.map_some]
    let input := Hashing.messageInput (memo frame) setup.pk frame
    have htable : reference setup served base input = base input := by
      have hwarm : setup.warm input = none := setup.warm_messageInput separate (memo frame) frame
      unfold reference
      cases hopen : openAt setup served input with
      | none => rfl
      | some answer =>
        have h := openAt_le_warm setup served input answer hopen
        rw [hwarm] at h
        contradiction
    rw [htable]

/-- The raw message-digest addresses the signing log has actually disclosed. -/
def LoggedDigestAddress (pk : PublicKey) (memo : Bytes → Digest) (log : Game.SigningLog)
    (input : Bytes) : Prop :=
  ∃ entry ∈ log, ∃ frame, entry.1.frame = some frame ∧
    input = Hashing.messageInput (memo frame) pk frame

/-- An accepted forgery matching the canonical signature uses a fresh digest address.
Equality of the raw digest input pins both the frame and randomizer. -/
theorem not_loggedDigestAddress_of_canonical {setup : Setup}
    {base : Bytes → HashOutput} {memo : Bytes → Digest} {log : Game.SigningLog}
    {served : List HashOutput} (tracks : SigningLogTracks setup base memo log served)
    {g : Game.Forgery} (fresh : Game.Fresh log g) {frame : Bytes} {sig : Signature}
    (framed : g.message.frame = some frame) (parsed : Signature.fromBytes? g.signature = some sig)
    (canonical : sig = cellSig setup.warm setup.sk sig.randomizer
      (base (Hashing.messageInput sig.randomizer setup.pk frame))) :
    ¬ LoggedDigestAddress setup.pk memo log
      (Hashing.messageInput sig.randomizer setup.pk frame) := by
  rintro ⟨entry, mem, oldFrame, oldFramed, addressEq⟩
  obtain ⟨randomizerEq, _, frameEq⟩ := Hashing.messageInput_injective addressEq
  subst oldFrame
  have messageEq : entry.1 = g.message := Message.frame_injective oldFramed framed
  have reply := tracks.2 entry mem
  rw [signingResult, drawSigningDigest, oldFramed, assembleSignature] at reply
  simp only [Option.map_some, ← randomizerEq] at reply
  have bytesEq := congrArg Signature.toBytes canonical
  rw [Signature.toBytes_fromBytes parsed] at bytesEq
  exact fresh ⟨entry, mem, messageEq, reply.trans (congrArg some bytesEq.symm)⟩

/-! ## Terminal provenance -/

variable {B : ℕ} {E : QReg}
private abbrev Spec (B : ℕ) := referenceSpec (QuantumGame.Address B)

/-- The responses of the reference ports consistent with the raw table `base`: every direct
response, and at a signing request only its signing result at `base`. -/
@[expose]
def signingAllowed (B : ℕ) (setup : Setup)
    (base : Bytes → HashOutput) (memo : Bytes → Digest) :
    (i : (referenceSpec (QuantumGame.Address B)).Port) →
      (referenceSpec (QuantumGame.Address B)).Result i → List HashOutput → Prop
  | .inl _, _, _ => True
  | .inr request, r, _ => r = signingResult memo setup base request

/-- The outcomes of a local instrument with a nonzero branch. -/
@[expose]
def instrumentsAllowed {A : QReg} (o : (LocalSig.instruments.{0}).Op A)
    (r : LocalSig.instruments.Outcome o) (_ : List HashOutput) : Prop :=
  (((LocalSig.Interp.instruments.{0}) o).frame Unit).branch r ≠ 0

private abbrev Valid (setup : Setup) (base : Bytes → HashOutput) (memo : Bytes → Digest)
    {A C : QReg} {α : Type} (P : List HashOutput → α → Prop) (x : QComp (Spec B) A C α)
    (h : List HashOutput) : Prop :=
  QuantumComp.HistoryValid (fun _ _ h => h) (referenceLedger (QuantumGame.Address B))
    instrumentsAllowed (signingAllowed B setup base memo) (fun h _ y => P h y.2) x h

variable {setup : Setup} {base : Bytes → HashOutput} {memo : Bytes → Digest}
variable {A C F : QReg} {α β : Type}

private theorem valid_bind {served : List HashOutput}
    {P : List HashOutput → α → Prop} {Q : List HashOutput → β → Prop}
    (x : QComp (Spec B) A C α) (k : α → QComp (Spec B) C F β)
    (hx : Valid setup base memo P x served)
    (hk : ∀ g a, P g a → Valid setup base memo Q (k a) g) :
    Valid setup base memo Q (x.bind k) served := by
  refine QuantumComp.historyValid_bind (fun _ _ h => h) _ _ _ (fun h _ y => P h y.2)
    (fun h reg (y : QuantumComp₂.Leaf F β reg) => Q h y.2) x _ served hx ?_
  rintro g _ ⟨rfl, a⟩ ha
  exact hk g a ha

private theorem valid_act {served : List HashOutput} (P : List HashOutput → α → Prop)
    (op : SubInstrument A C α)
    (hp : ∀ a, (op.frame Unit).branch a ≠ 0 → P served a) :
    Valid setup base memo P (QComp.act (spec := Spec B) op) served :=
  hp

private theorem valid_query {served : List HashOutput} (i : (Spec B).Port) (D : QReg)
    (e : A ≃ (Spec B).In i × D)
    (P : List HashOutput → (Spec B).Result i → Prop)
    (hp : ∀ r, signingAllowed B setup base memo i r served → P (referenceLedger _ i r served) r) :
    Valid setup base memo P (QuantumComp₂.query (L := LocalSig.instruments.{0}) i D e) served :=
  hp

/-- The basis read-out of a classical call gives zero weight to a value that no port reading
produces from the call's result. -/
theorem callBasisMeasure_branch_eq_zero_of_notMem_range {spec : QuantumOracleSpec}
    (i : spec.Port) (W : QReg) (read : spec.Out i → spec.Result i → α)
    (r : spec.Result i) (a : α) (ha : ∀ output, read output r ≠ a) :
    (QComp.callBasisMeasure i W read r).branch a = 0 := by
  classical
  unfold QComp.callBasisMeasure
  rw [DSubInstrument.branch_bind_bind_unit_ret, DSubInstrument.branch_frame_apply,
    DSubInstrument.classical, DSubInstrument.branch_map_apply_univ]
  simp [ha, MatrixMap.amplify_zero]

private theorem valid_callBasis {served : List HashOutput} (i : (Spec B).Port) (W : QReg)
    (a : (Spec B).In i) (read : (Spec B).Out i → (Spec B).Result i → α)
    (P : List HashOutput → α → Prop)
    (hp : ∀ r, signingAllowed B setup base memo i r served →
      ∀ out, P (referenceLedger _ i r served) (read out r)) :
    Valid setup base memo P (QComp.callBasis i W a read) served := by
  unfold QComp.callBasis
  refine valid_bind (P := fun g _ => g = served) _ _ (valid_act _ _ fun _ _ => rfl) ?_
  intro g _ hg
  subst g
  refine valid_bind (P := fun g r =>
    signingAllowed B setup base memo i r served ∧ g = referenceLedger _ i r served) _ _
    (valid_query (B := B) (A := QReg.of ((Spec B).In i × W)) i W
      (Equiv.refl _) _ fun r hr => ⟨hr, rfl⟩) ?_
  rintro _ r ⟨hr, rfl⟩
  apply valid_act
  intro b hb
  by_contra no
  apply hb
  have off (out : (Spec B).Out i) : read out r ≠ b := by
    intro eq
    exact no (eq ▸ hp r hr out)
  rw [DSubInstrument.branch_frame_apply,
    callBasisMeasure_branch_eq_zero_of_notMem_range i W read r b off, MatrixMap.amplify_zero]

private abbrev tracksPost (setup : Setup) (base : Bytes → HashOutput) (memo : Bytes → Digest)
    (h : List HashOutput) (a : α × Game.SigningLog) : Prop :=
  SigningLogTracks setup base memo a.2 h

private theorem block_valid {served : List HashOutput}
    (p : OracleComp (Game.World FIPS205.Answer + Game.SigningSpec) α)
    (fits : Fits B p) (log : Game.SigningLog)
    (track : SigningLogTracks setup base memo log served) :
    Valid setup base memo (tracksPost setup base memo) (block E p fits log) served := by
  induction p using OracleComp.inductionOn generalizing served log with
  | pure a => exact track
  | query_bind t k ih =>
    rw [block, OracleComp.construct_query_bind]
    let W := QReg.of (Workspace B E)
    rcases t with (n | raw) | msg
    · refine valid_bind (P := fun g _ => g = served) _ _ (valid_act _ _ fun _ _ => rfl) ?_
      rintro _ a rfl
      exact ih a _ _ track
    · refine valid_bind (P := fun g _ => g = served) _ _
        (valid_callBasis (.inl ()) W _ _ _ fun _ _ _ => rfl) ?_
      rintro _ a rfl
      exact ih a _ _ track
    · let r := signingResult memo setup base msg
      refine valid_bind (P := fun g sig => g = serveSigningDigest served r.1 ∧ sig = r.2)
        _ _ (valid_callBasis (.inr msg) W () _ _ fun t ht _ => by
          change t = r at ht
          subst t
          exact ⟨rfl, rfl⟩) ?_
      rintro _ _ ⟨rfl, rfl⟩
      exact ih _ _ _ (track.sign msg)

private theorem wireProgram_valid {served : List HashOutput} (p : Program B E)
    (log : Game.SigningLog)
    (track : SigningLogTracks setup base memo log served) :
    Valid setup base memo (tracksPost setup base memo) (wireProgram p log) served := by
  induction p generalizing served log with
  | finish g => exact track
  | block p fits k ih =>
    rw [wireProgram]
    exact valid_bind _ _ (block_valid p fits log track) (fun _ a ha => ih a.1 a.2 ha)
  | hash k ih =>
    rw [wireProgram]
    refine valid_bind (P := fun g _ => g = served) _ _
      (valid_query (B := B) (A := QReg.of (Workspace B E)) (.inl ()) E
        (exposeWire B E) _ fun _ _ => rfl) ?_
    intro g _ hg
    subst g
    refine valid_bind (P := fun g _ => g = served) _ _ (valid_act _ _ fun _ _ => rfl) ?_
    rintro _ _ rfl
    exact ih log track
  | act o k ih =>
    rw [wireProgram]
    refine valid_bind (P := fun g _ => g = served) _ _ (valid_act _ _ fun _ _ => rfl) ?_
    rintro _ a rfl
    exact ih a log track

/-- **The wire program tracks its signing log.** Along every path whose signing responses are the
signing results at the raw table `base`, and whose local outcomes have nonzero branches, the wire
program of `p` from a tracked log ends with a signing log that the final digest ledger tracks. -/
theorem historyValid_wireProgram {served : List HashOutput} (p : Program B E)
    (log : Game.SigningLog) (track : SigningLogTracks setup base memo log served) :
    QuantumComp.HistoryValid (fun _ _ h => h) (referenceLedger (QuantumGame.Address B))
      instrumentsAllowed (signingAllowed B setup base memo)
      (fun h _ y => SigningLogTracks setup base memo y.2.2 h) (wireProgram p log) served :=
  wireProgram_valid p log track

/-- The reference instrument gives zero weight to any terminal outcome whose exact
wire log disagrees with the served-digest ledger or its memoized signing replies. -/
theorem referenceTerminal_wireProgram_branch_eq_zero_of_not_tracks {served : List HashOutput}
    (separate : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (p : Program B E) (log : Game.SigningLog)
    (track : SigningLogTracks setup base memo log served)
    (b : List HashOutput × (Σ u, QuantumComp₂.Leaf (QReg.of (Workspace B E))
      (Game.Forgery × Game.SigningLog) u))
    (bad : ¬ SigningLogTracks setup base memo b.2.2.2.2 b.1) :
    (referenceTerminal QuantumGame.Address.bytes base memo .instruments setup
      (wireProgram p log) served).branch b = 0 := by
  classical
  apply QuantumComp.runWithHistory_branch_eq_zero_of_historyValid
    (localHistory := fun _ _ h => h) (localAllowed := instrumentsAllowed)
    (queryAllowed := signingAllowed B setup base memo)
    (P := fun g _ a => tracksPost setup base memo g a.2) _ _ _
  · exact wireProgram_valid p log track
  · exact bad
  · intro S o a g hbad
    simpa only [instrumentsAllowed, not_not] using hbad
  · intro S i D e r g hbad
    cases i with
    | inl u => exact False.elim (hbad trivial)
    | inr req =>
      have hb : r ≠ signingResult memo setup base req := hbad
      let R := referenceRuntime (QuantumGame.Address.bytes (B := B)) base memo setup g
      change (R.queryStep (.inr req) D e).branch r = 0
      have hstep : (R.step (.inr req)).branch r = 0 := by
        change (SubInstrument.pure (signingResult memo setup (reference setup g base) req) :
          SubInstrument (Unit × Unit) (Unit × Unit) SigningResult).branch r = 0
        rw [signingResult_reference_eq_base setup separate]
        exact SubInstrument.branch_pure_of_ne hb
      apply LinearMap.ext
      intro M
      rw [QuantumRuntime.queryStep_branch_apply, DSubInstrument.branch_frame_apply, hstep,
        MatrixMap.amplify_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

/-- Assume public-prefix separation. Every terminal outcome of the reference run from the
empty history that has nonzero weight carries a wire log tracking its served-digest ledger. -/
theorem signingLogTracks_of_branch_ne_zero
    (separate : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (p : Program B E)
    (b : List HashOutput × (Σ u, QuantumComp₂.Leaf (QReg.of (Workspace B E))
      (Game.Forgery × Game.SigningLog) u))
    (nonzero : (referenceTerminal QuantumGame.Address.bytes base memo .instruments setup
      (wireProgram p []) []).branch b ≠ 0) :
    SigningLogTracks setup base memo b.2.2.2.2 b.1 := by
  by_contra bad
  exact nonzero (referenceTerminal_wireProgram_branch_eq_zero_of_not_tracks
    separate p [] (signingLogTracks_empty setup base memo) b bad)

end SLHDSA.SHAKE128s.CanonicalOverlay
