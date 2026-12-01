/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.HiddenVerifier
public import HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalHybrid
public import VCVio.Quantum.Comp.StopBeforeQuery
import all HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalRankPrefix
import HashSig.SLHDSA.SHAKE128s.Proof.RandomizerGate
import HashSig.SLHDSA.SHAKE128s.Quantum.VerifierClaims
import all HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalOverlay
import all HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalTerminal

/-!
# Honest operations away from a randomizer slice

The verifier first reads the parsed randomizer's message digest. Its remaining hash inputs
are tweakable inputs under the public seed. Thus changing a `PRF_msg` slice can affect the
decision only if its key matches the public seed or the parsed randomizer. A signing
request likewise preserves its digest and reply whenever its memo randomizer avoids the
slice key. These laws apply to the open overlay at each served ledger.
-/

public section

open OracleComp OracleSpec Quantum

namespace SLHDSA.SHAKE128s.HiddenVerifier

open HonestProbes CacheReplay

private def TweakableAt (seed : Digest) (input : Bytes) : Prop :=
  ∃ address payload, input = Hashing.tweakableInput seed address payload

private theorem probes_chain_tweakable (cache : QueryCache HashSpec) (seed : Digest)
    (address : Address) (start steps : ℕ) (value : Digest) :
    Probes cache (Wots.chain seed address start steps value) (TweakableAt seed) := by
  induction steps generalizing start value with
  | zero => exact probes_pure _ _ _
  | succ steps ih =>
    rw [Wots.chain]
    exact probes_tweakable _ _ _ _ _ _ ⟨_, _, rfl⟩ (ih _ _)

private theorem probes_wots_tweakable (cache : QueryCache HashSpec) (seed message : Digest)
    (signature : WotsSignature) (address : Address) :
    Probes cache (Wots.publicKeyFromSignature signature message seed address)
      (TweakableAt seed) := by
  unfold Wots.publicKeyFromSignature
  refine probes_bind_replay _ _ _ _ (probes_sequenceFin _ _ _ _ fun _ => ?_) ?_
  · exact probes_chain_tweakable cache seed _ _ _ _
  · exact probes_tweakable_self _ _ _ _ _ ⟨_, _, rfl⟩

private theorem probes_climb_tweakable (cache : QueryCache HashSpec) (seed : Digest)
    (nodeHash : ℕ → ℕ → Digest → Digest → OracleComp HashSpec Digest)
    (hashes : ∀ height index left right,
      Probes cache (nodeHash height index left right) (TweakableAt seed))
    (index : ℕ) (initial : Digest) (authentication : List Digest) :
    Probes cache (PerfectMerkleTree.climbM nodeHash index initial authentication)
      (TweakableAt seed) := by
  induction authentication generalizing nodeHash index initial with
  | nil =>
    rw [PerfectMerkleTree.climbM_nil]
    exact probes_pure _ _ _
  | cons sibling rest ih =>
    rw [PerfectMerkleTree.climbM_cons]
    refine probes_bind_replay _ _ _ _ ?_ (ih _ (fun _ _ _ _ => hashes _ _ _ _) _ _)
    split <;> exact hashes _ _ _ _

private theorem probes_merkle_tweakable (cache : QueryCache HashSpec) (seed message : Digest)
    (leaf : Fin (2 ^ subtreeHeight)) (signature : XmssSignature) (address : Address) :
    Probes cache (Merkle.publicKeyFromSignature leaf signature message seed address)
      (TweakableAt seed) := by
  unfold Merkle.publicKeyFromSignature
  refine probes_bind_replay _ _ _ _ (probes_wots_tweakable cache _ _ _ _) ?_
  unfold Merkle.climb
  exact probes_climb_tweakable cache seed _
    (fun _ _ _ _ => probes_tweakable_self _ _ _ _ _ ⟨_, _, rfl⟩) _ _ _

private theorem probes_hypertree_tweakable (cache : QueryCache HashSpec) (seed : Digest)
    (remaining : ℕ) (signatures : Fin remaining → XmssSignature) (layer tree : ℕ)
    (leaf : Hypertree.LeafIndex) (message : Digest) :
    Probes cache (Hypertree.rootFromSignature seed remaining signatures layer tree leaf message)
      (TweakableAt seed) := by
  induction remaining generalizing layer tree leaf message with
  | zero =>
    rw [Hypertree.rootFromSignature_zero]
    exact probes_pure _ _ _
  | succ remaining ih =>
    rw [Hypertree.rootFromSignature_succ]
    exact probes_bind_replay _ _ _ _ (probes_merkle_tweakable cache _ _ _ _ _)
      (ih _ _ _ _ _)

private theorem probes_fors_tweakable (cache : QueryCache HashSpec) (seed : Digest)
    (signature : ForsSignature) (indices : Fors.Indices) (address : Address) :
    Probes cache (Fors.publicKeyFromSignature signature indices seed address)
      (TweakableAt seed) := by
  unfold Fors.publicKeyFromSignature
  refine probes_bind_replay _ _ _ _ (probes_sequenceFin _ _ _ _ fun _ => ?_) ?_
  · refine probes_tweakable _ _ _ _ _ _ ⟨_, _, rfl⟩ ?_
    unfold Fors.climb
    exact probes_climb_tweakable cache seed _
      (fun _ _ _ _ => probes_tweakable_self _ _ _ _ _ ⟨_, _, rfl⟩) _ _ _
  · exact probes_tweakable_self _ _ _ _ _ ⟨_, _, rfl⟩

private def AvoidsSlice (key seed : Digest) (input : Bytes) : Prop :=
  ¬ ∃ suffix, input = Hashing.randomizerInput key seed suffix

private theorem avoidsSlice_tweakable {key seed suffixSeed : Digest} {input : Bytes}
    (different : key ≠ seed) (tweakable : TweakableAt seed input) :
    AvoidsSlice key suffixSeed input := by
  obtain ⟨address, payload, rfl⟩ := tweakable
  rintro ⟨suffix, overlap⟩
  exact HashSeparation.randomizer_tweakable_ne different overlap.symm

private theorem probes_verify_avoidsSlice (cache : QueryCache HashSpec) (pk : PublicKey)
    (request : Message) (wire : Bytes) (key suffixSeed : Digest) (different : key ≠ pk.seed)
    (nonce : ∀ parsed, Signature.fromBytes? wire = some parsed → parsed.randomizer ≠ key) :
    Probes cache (Scheme.verify pk request wire) (AvoidsSlice key suffixSeed) := by
  cases frame : request.frame with
  | none =>
    simpa only [Scheme.verify, SignatureAlg.SigningView.Encoding.verify, frame] using
      probes_pure cache false (AvoidsSlice key suffixSeed)
  | some message =>
    cases parse : Signature.fromBytes? wire with
    | none =>
      simpa only [Scheme.verify, SignatureAlg.SigningView.Encoding.verify, frame, parse] using
        probes_pure cache false (AvoidsSlice key suffixSeed)
    | some parsed =>
      rw [VerifierProbes.verify_of_frame pk request wire message parsed frame parse]
      unfold Hashing.messageDigest
      refine probes_hash cache _ _ _ ?_ ?_
      · rintro ⟨suffix, overlap⟩
        exact nonce parsed parse (RandomizerGate.messageInput_eq_randomizerInput_iff
          parsed.randomizer key suffixSeed pk message suffix overlap)
      · refine probes_bind_replay _ _ _ _
          ((probes_fors_tweakable cache _ _ _ _).mono fun _ =>
            avoidsSlice_tweakable different) ?_
        unfold Hypertree.verify
        exact probes_bind_replay _ _ _ _
          ((probes_hypertree_tweakable cache _ _ _ _ _ _ _).mono fun _ =>
            avoidsSlice_tweakable different) (probes_pure _ _ _)

/-- A verifier with both its public seed and parsed forgery randomizer off the replaced key
reads equal responses from the two tables and gives the same stock wire decision. -/
theorem wire_verify_eq_of_no_prf_alias (left right : QueryCache HashSpec) (pk : PublicKey)
    (request : Message) (wire : Bytes) (key suffixSeed : Digest) (different : key ≠ pk.seed)
    (nonce : ∀ parsed, Signature.fromBytes? wire = some parsed → parsed.randomizer ≠ key)
    (agree : ∀ input, (¬ ∃ suffix, input = Hashing.randomizerInput key suffixSeed suffix) →
      replay left input = replay right input) :
    wireVerifyResult left pk request wire = wireVerifyResult right pk request wire := by
  refine wire_verify_eq_of_no_hit left right pk request wire
    (fun input => ∃ suffix, input = Hashing.randomizerInput key suffixSeed suffix) agree ?_
  rintro ⟨input, hlog, hslice⟩
  exact probes_verify_avoidsSlice left pk request wire key suffixSeed different nonce input
    ((mem_wire_verify_log_iff left pk request wire input).mp hlog) hslice

end SLHDSA.SHAKE128s.HiddenVerifier

namespace SLHDSA.SHAKE128s.CanonicalOverlay

/-- Replacing answers on one `PRF_msg` slice preserves the signing digest when a valid
request's memo randomizer differs from that slice's key. -/
theorem drawSigningDigest_eq_of_no_prf_alias (left right : Bytes → HashOutput)
    (prf publicSeed : Digest) (pk : PublicKey) (memo : Bytes → Digest) (request : Message)
    (agree : ∀ input, (¬ ∃ suffix, input = Hashing.randomizerInput prf publicSeed suffix) →
      left input = right input)
    (safe : ∀ frame, request.frame = some frame → memo frame ≠ prf) :
    drawSigningDigest left pk memo request = drawSigningDigest right pk memo request := by
  unfold drawSigningDigest
  cases h : request.frame with
  | none => rfl
  | some frame =>
    simp only [Option.map_some]
    rw [agree]
    rintro ⟨suffix, overlap⟩
    exact safe frame h (RandomizerGate.messageInput_eq_randomizerInput_iff
      (memo frame) prf publicSeed pk frame suffix overlap)

/-- The open overlays may differ only where their base tables differ. -/
theorem reference_eq_of_base_eq (setup : Setup) (served : List HashOutput)
    (left right : Bytes → HashOutput) (input : Bytes) (agree : left input = right input) :
    reference setup served left input = reference setup served right input := by
  simp only [reference, agree]

/-- Signing at the current disclosure ledger has the same digest and byte reply when
the valid frame's memo randomizer avoids the replaced key. -/
theorem referenceSigningResult_eq_of_no_prf_alias (setup : Setup) (served : List HashOutput)
    (left right : Bytes → HashOutput) (memo : Bytes → Digest) (request : Message)
    (agree : ∀ input,
      (¬ ∃ suffix, input = Hashing.randomizerInput setup.prf setup.publicSeed suffix) →
      left input = right input)
    (safe : ∀ frame, request.frame = some frame → memo frame ≠ setup.prf) :
    signingResult memo setup (reference setup served left) request =
      signingResult memo setup (reference setup served right) request := by
  have h := drawSigningDigest_eq_of_no_prf_alias
    (reference setup served left) (reference setup served right) setup.prf setup.publicSeed
    setup.pk memo request
    (fun input out => reference_eq_of_base_eq setup served left right input (agree input out))
    safe
  unfold signingResult
  rw [h]

/-- The two open tables give the same strong acceptance decision when the public seed
and any parsed forgery randomizer avoid the replaced key. Both decisions use the same
forgery, signing history and freshness test. -/
theorem mem_wireAcceptanceEvent_iff_of_no_prf_alias {Z : QReg → Type}
    (setup : Setup) (forge : (Σ u, Z u) → Game.Forgery) (fresh : (Σ u, Z u) → Prop)
    (left right : Bytes → HashOutput) (terminal : List HashOutput × (Σ u, Z u))
    (different : setup.prf ≠ setup.publicSeed)
    (safe : ∀ parsed, Signature.fromBytes? (forge terminal.2).signature = some parsed →
      parsed.randomizer ≠ setup.prf)
    (agree : ∀ input,
      (¬ ∃ suffix, input = Hashing.randomizerInput setup.prf setup.publicSeed suffix) →
      left input = right input) :
    terminal ∈ wireAcceptanceEvent forge setup fresh
      (fun served => reference setup served left) ↔
      terminal ∈ wireAcceptanceEvent forge setup fresh
        (fun served => reference setup served right) := by
  have h := HiddenVerifier.wire_verify_eq_of_no_prf_alias
    (QueryCache.ofFn fun input => some (reference setup terminal.1 left input))
    (QueryCache.ofFn fun input => some (reference setup terminal.1 right input))
    setup.pk (forge terminal.2).message (forge terminal.2).signature
    setup.prf setup.publicSeed different safe
    (fun input out => by
      change reference setup terminal.1 left input = reference setup terminal.1 right input
      exact reference_eq_of_base_eq setup terminal.1 left right input (agree input out))
  simp only [wireAcceptanceEvent, Set.mem_ofPred_eq, h]

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Stop before a valid signing request whose memoized randomizer equals the slice key. -/
def signingAlias (memo : Bytes → Digest) (key : Digest) (i : (referenceSpec X).Port) : Bool :=
  match i with
  | .inl _ => false
  | .inr request => decide (request.frame.map memo = some key)

/-- With both direct ports reading the patched table, the stopped reference instrument is
unchanged when signing reads the baseline table. The first potentially different signing
call returns the incoming state before either signing step executes. -/
theorem referenceTerminal_stopBeforeSigningAlias_eq
    {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (address : X → Bytes) (base patch : Bytes → HashOutput) (memo : Bytes → Digest)
    (setup : Setup) (x : QuantumComp L (referenceSpec X) Z A) (served : List HashOutput)
    (agree : ∀ input,
      (¬ ∃ suffix, input = Hashing.randomizerInput setup.prf setup.publicSeed suffix) →
      patch input = base input) :
    let keepHistory := fun {U : QReg} (o : L.Op U) (_ : L.Outcome o) (h : List HashOutput) => h
    let cut := x.stopBeforeQuery keepHistory (referenceLedger X)
      (fun i _ => signingAlias memo setup.prf i) served
    referenceTerminal address patch memo I setup cut served =
      QuantumComp.runWithHistory (QReg.of Unit) keepHistory (referenceLedger X)
        (fun o _ => (I o).frame Unit)
        (fun i E e h =>
          (tableRuntime address (reference setup h patch)
            (signingResult memo setup (reference setup h base))).queryStep i E e) cut served := by
  dsimp only
  rw [referenceTerminal]
  apply QuantumComp.runWithHistory_stopBeforeQuery_eq_of_agree
  intro A i E e h hn
  cases i with
  | inl _ => rfl
  | inr request =>
    have hsafe (frame : Bytes) (hf : request.frame = some frame) : memo frame ≠ setup.prf := by
      simpa [signingAlias, hf] using hn
    have hsign := referenceSigningResult_eq_of_no_prf_alias setup h patch base memo request
      agree hsafe
    have hstep : (referenceRuntime address patch memo setup h).step (.inr request) =
        (tableRuntime address (reference setup h patch)
          (signingResult memo setup (reference setup h base))).step (.inr request) := by
      change SubInstrument.pure (signingResult memo setup (reference setup h patch) request) =
        SubInstrument.pure (signingResult memo setup (reference setup h base) request)
      rw [hsign]
    unfold QuantumRuntime.queryStep
    rw [hstep]

end SLHDSA.SHAKE128s.CanonicalOverlay
