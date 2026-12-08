/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Terminal
public import HashSig.SLHDSA.SHAKE128s.Quantum.Classification.TargetTable
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Signer
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.AvailableTarget
import HashSig.SLHDSA.SHAKE128s.Quantum.Classification.Acceptance
import HashSig.SLHDSA.SHAKE128s.Quantum.Classification.WotsResidueReduction
import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Replay.VerifierTraceCache
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Terminal

/-!
# Classifying verification under the open table

The open table `reference` serves canonical answers when the canonical input
uses only available child values. Availability depends on the canonical graph
and signing history. The table uses a fixed base table for other queries.
The full table serves all canonical inputs and uses the same base table elsewhere.

`cases_of_openVerifierAccept` classifies acceptance when the public seed and root
cannot encode a bounded structural address. The proof replays the FIPS 205
verifier's queries from a cache of honest node values. This replay locates a
structural collision or a query that matches an unopened value in the full-table
verifier log. If neither event occurs, the accepted signature is the canonical
signature at a digest whose selected FORS leaves appear in the signing history.

`cases_of_openVerifierAccept_firstDeviation` sharpens the structural match to the first
deviation of the verifier's computation from the honest graph. That deviation sits at a
parent available at the ledger, so the verifier reads a target of the open reference
(`GoodTargetReadAtAvailable`). A deviation below a WOTS release threshold is followed by a read
of an undisclosed honest chain value, which is a verifier hit.
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open CacheReplay HiddenVerifier VerifierProbes CanonicalAvailability CanonicalTarget
open SLHDSA.SHAKE128s.CanonicalGraph

private theorem replay_full (setup : Setup) (base : Bytes → HashOutput) (input : Bytes) :
    replay (QueryCache.ofFn (some ∘ full setup base)) input = full setup base input := rfl

private theorem warm_agreesWithFn (setup : Setup) (base : Bytes → HashOutput) :
    setup.warm.AgreesWithFn (replay (QueryCache.ofFn (some ∘ full setup base))) := by
  intro input answer h
  rw [replay_full, full, h]
  rfl

private noncomputable def fullVerifierCache (setup : Setup) (base : Bytes → HashOutput)
    (request : Message) (wire : Bytes) : QueryCache HashSpec :=
  verifierTraceCache (QueryCache.ofFn (some ∘ full setup base)) setup.warm setup.pk request wire

/-- The stock decision and sparse trace cache form a lazy verifier outcome. -/
private theorem fullVerifierCache_mem_support (setup : Setup) (base : Bytes → HashOutput)
    (request : Message) (wire : Bytes) :
    (wireVerifyResult (QueryCache.ofFn (some ∘ full setup base)) setup.pk request wire,
      fullVerifierCache setup base request wire) ∈
        support ((simulateQ randomOracle
          (Scheme.verify (m := OracleComp HashSpec) setup.pk request wire)).run setup.warm) :=
  wireVerifyResult_mem_support_verifierTraceCache _ _ _ _ _ (warm_agreesWithFn setup base)

/-- The warm entries reconstruct the original graph under sparse verifier replay. -/
private theorem value_fullVerifierCache (setup : Setup) (base : Bytes → HashOutput)
    (request : Message) (wire : Bytes) :
    value (replayQuery (fullVerifierCache setup base request wire))
      setup.secretSeed setup.publicSeed = setup.table.1 := by
  refine value_unique _ _ _ rfl (fun node => ?_)
  change Hashing.truncate
    (replay (fullVerifierCache setup base request wire)
      (canonicalInput setup.publicSeed setup.table.1 node)) =
      setup.table.1 (.structural node)
  have hw : setup.warm (canonicalInput setup.publicSeed setup.table.1 node) =
      some (fullOutput setup.table.1 setup.table.2 node) := by
    exact setup.warm_lookup node
  have hc := verifierTraceCache_preserves (QueryCache.ofFn (some ∘ full setup base))
    setup.warm setup.pk request wire _ _ (warm_agreesWithFn setup base) hw
  change fullVerifierCache setup base request wire _ = _ at hc
  rw [CacheReplay.replay_apply, hc]
  exact truncate_fullOutput _ _ _

/-- A deviating collision in sparse replay must occur in the actual stock verifier log.
The raw response at its input is the matching base-table answer. -/
private theorem exists_verifierLog_match_of_deviatingCollision (setup : Setup)
    (base : Bytes → HashOutput) (request : Message) (wire : Bytes)
    (collision : StructuralTerm.DeviatingCollision setup.publicSeed setup.table.1
      ((), fullVerifierCache setup base request wire)) :
    ∃ e ∈ wireVerifyLog (QueryCache.ofFn (some ∘ full setup base)) setup.pk request wire,
      ∃ input, e.1 = .inr input ∧
        canonicalTarget setup.publicSeed setup.table.1 input =
          some (Hashing.truncate (base input)) := by
  obtain ⟨candidates, parent, output, hdev, hentry, hcollision⟩ := collision
  let input := canonicalInput setup.publicSeed candidates parent
  have htarget : canonicalTarget setup.publicSeed setup.table.1 input =
      some (setup.table.1 (.structural parent)) := canonicalTarget_deviating _ _ _ _ hdev
  rcases verifierTraceCache_entry _ setup.warm setup.pk request wire input output hentry with
    hwarm | ⟨⟨e, he, hin⟩, hanswer⟩
  · obtain ⟨honest, heq⟩ := Programming.cacheFrom_empty_canonical
      setup.publicSeed setup.table.1 (fullOutput setup.table.1 setup.table.2) Programming.order
      input (by change setup.warm input ≠ none; simp [hwarm])
    rw [heq, canonicalTarget_canonical] at htarget
    contradiction
  · rw [replay_full, full_eq_base_of_canonicalTarget_some setup base htarget] at hanswer
    exact ⟨e, he, input, hin, hanswer.symm ▸ hcollision ▸ htarget⟩

/-- Every raw address in the verifier run is preserved by sparse replay. -/
private theorem wireVerifyLog_fullVerifierCache (setup : Setup) (base : Bytes → HashOutput)
    (request : Message) (wire : Bytes) :
    wireVerifyLog (fullVerifierCache setup base request wire) setup.pk request wire =
      wireVerifyLog (QueryCache.ofFn (some ∘ full setup base)) setup.pk request wire :=
  wireVerifyLog_verifierTraceCache _ _ _ _ _

/-- A query identified by the deterministic parser occurs on the stock full-table trace. -/
private theorem mem_fullVerifierLog_of_queriesUnder (setup : Setup) (base : Bytes → HashOutput)
    (request : Message) (wire input : Bytes)
    (queried : QueriesUnder (fullVerifierCache setup base request wire)
      (Scheme.verify (m := OracleComp HashSpec) setup.pk request wire) input) :
    ∃ entry ∈ wireVerifyLog (QueryCache.ofFn (some ∘ full setup base)) setup.pk request wire,
      entry.1 = .inr input := by
  rw [← wireVerifyLog_fullVerifierCache]
  exact (mem_wire_verify_log_iff _ _ _ _ _).mpr queried

/-- Sparse replay gives the honest public root from the canonical cells. -/
private theorem root_fullVerifierCache (setup : Setup) (base : Bytes → HashOutput)
    (request : Message) (wire : Bytes) :
    setup.pk.root = Extraction.HypertreeChain.honestNode
      (replayQuery (fullVerifierCache setup base request wire))
      setup.secretSeed setup.pk.seed (layers - 1) 0 := by
  have h := @keygen_root_cell (replayQuery (fullVerifierCache setup base request wire))
    setup.secretSeed setup.prf setup.publicSeed
  rw [value_fullVerifierCache] at h
  exact h.symm

/-- Sparse replay gives the same message digest as the full verifier. -/
private theorem digestOf_fullVerifierCache (setup : Setup) (base : Bytes → HashOutput)
    (request : Message) (wire frame : Bytes) (signature : Signature)
    (hframe : request.frame = some frame) (hsig : Signature.fromBytes? wire = some signature) :
    digestOf (fullVerifierCache setup base request wire) setup.pk frame signature =
      full setup base (Hashing.messageInput signature.randomizer setup.pk frame) := by
  let input := Hashing.messageInput signature.randomizer setup.pk frame
  have hq : QueriesUnder (fullVerifierCache setup base request wire)
      (Scheme.verify (m := OracleComp HashSpec) setup.pk request wire) input := by
    apply queriesUnder_verify_digest _ _ _ _ _ _ hframe hsig
    exact .head input _
  have hlog := mem_fullVerifierLog_of_queriesUnder setup base request wire input hq
  have hentry := verifierTraceCache_apply_of_log
    (QueryCache.ofFn (some ∘ full setup base)) setup.warm setup.pk request wire input hlog
  change ((fullVerifierCache setup base request wire input).getD default) = full setup base input
  change fullVerifierCache setup base request wire input = some (full setup base input) at hentry
  rw [hentry]
  rfl

open WotsResidueReduction ClaimedProbes in
private theorem revealedOf_eq_revealedAt (setup : Setup) (base : Bytes → HashOutput)
    (request : Message) (wire : Bytes) (tree : Fin (2 ^ (totalHeight - subtreeHeight)))
    (leaf : Hypertree.LeafIndex) (layer : Fin layers) (chain : Fin chains) :
    let hash := replayQuery (fullVerifierCache setup base request wire)
    revealedOf setup.table.1 (forgedKey tree leaf layer) chain =
      (Checksum.encode
        (revealedAt hash setup.secretSeed setup.publicSeed
          (value hash setup.secretSeed setup.publicSeed (.structural (.forsRoots ⟨tree, leaf⟩)))
          0 tree.val layer.val) chain).val := by
  dsimp only
  let cache := fullVerifierCache setup base request wire
  let key := forgedKey tree leaf layer
  obtain ⟨hlayer, htree, hleaf⟩ := forgedKey_coords tree leaf layer
  change key.tree.layer.val = layer.val at hlayer
  change key.tree.tree.val = treeAt tree.val layer.val at htree
  change key.leaf = leafAt leaf tree.val layer.val at hleaf
  change revealedOf setup.table.1 key chain = _
  unfold revealedOf messageNode
  rw [hlayer]
  cases hstep : layer.val with
  | zero =>
    have hkey : (⟨key.tree.tree, key.leaf⟩ : ForsKey) = ⟨tree, leaf⟩ := by
      have ht : key.tree.tree = tree := Fin.ext (by rw [htree, hstep, treeAt])
      have hl : key.leaf = leaf := by rw [hleaf, hstep, leafAt]
      rw [ht, hl]
    simp only [hkey, revealedAt, value_fullVerifierCache]
  | succ j =>
    have hj : j < layers := by have := layer.isLt; omega
    have hloc : key.tree.tree.val * 2 ^ subtreeHeight + key.leaf.val = treeAt tree.val j := by
      rw [htree, hleaf, hstep]
      exact treeAt_succ_add_leafAt tree.val j leaf
    have hbound : key.tree.tree.val * 2 ^ subtreeHeight + key.leaf.val <
        2 ^ (totalHeight - subtreeHeight) :=
      hloc ▸ (treeAt_le tree.val j).trans_lt tree.isLt
    simp only [dite_eq_left hj, dite_eq_left hbound, revealedAt_succ, layerAt_eq, Nat.zero_add]
    let location : Tree := ⟨⟨j, hj⟩, ⟨_, hbound⟩⟩
    have hroot := HonestProbes.subtree_root_cell cache setup.secretSeed setup.publicSeed location
    change _ = value (replayQuery cache) setup.secretSeed setup.publicSeed
      (.structural (HonestProbes.subtreeRootNode location)) at hroot
    rw [value_fullVerifierCache setup base request wire] at hroot
    change _ = (Checksum.encode (Extraction.HypertreeChain.honestNode
      (replayQuery cache) setup.secretSeed setup.publicSeed j (treeAt tree.val j)) chain).val
    rw [← hroot]
    simp only [Extraction.HypertreeChain.honestNode, location, Tree.address, hloc]

private theorem verifierHit_of_unavailableQuery (setup : Setup) (base : Bytes → HashOutput)
    (served : List HashOutput) (forge : Game.Forgery) (node : SensitiveNode) (answer : Digest)
    (hq : QueriesUnder (fullVerifierCache setup base forge.message forge.signature)
      (Scheme.verify (m := OracleComp HashSpec) setup.pk forge.message forge.signature)
      (inputOf setup.publicSeed node answer))
    (hunavailable : ¬ available setup served node.child)
    (hanswer : answer = setup.table.1 node.child) : VerifierHit base setup served forge := by
  refine ⟨_, mem_fullVerifierLog_of_queriesUnder _ _ _ _ _ hq, node.child, answer, ?_, ?_, ?_⟩
  · exact locateGuess_inputOf _ _ _
  · exact fun hmem => hunavailable ((mem_opened _ _ _).mp hmem)
  · exact hanswer.symm

open WotsResidueReduction ClaimedProbes in
/-- A WOTS residue makes the stock verifier read an honest chain value below the revealed digit. -/
private theorem verifierHit_of_wotsResidue (setup : Setup) (base : Bytes → HashOutput)
    (served : List HashOutput) (forge : Game.Forgery) (frame : Bytes) (sig : Signature)
    (hframe : forge.message.frame = some frame)
    (hsig : Signature.fromBytes? forge.signature = some sig)
    (residue :
      let cache := fullVerifierCache setup base forge.message forge.signature
      let digest := digestOf cache setup.pk frame sig
      let H := replayQuery cache
      FaultCharge.WotsResidue H setup.secretSeed setup.publicSeed layers sig.hypertree 0
        (MessageDigest.treeIndex digest).toNat (MessageDigest.leafIndex digest).toFin
        (forsKeyOf cache setup.pk frame sig)
        (value H setup.secretSeed setup.publicSeed
          (.structural (.forsRoots (HonestProbes.forsKeyOf digest))))) :
    VerifierHit base setup served forge := by
  let cache := fullVerifierCache setup base forge.message forge.signature
  let H := replayQuery cache
  let digest := digestOf cache setup.pk frame sig
  let tree := (MessageDigest.treeIndex digest).toFin
  let leaf := (MessageDigest.leafIndex digest).toFin
  let recovered := forsKeyOf cache setup.pk frame sig
  obtain ⟨layer, chain, hheld, hdigit⟩ :=
    exists_held_value_of_residue setup.secretSeed setup.publicSeed layers sig.hypertree 0
      tree.val leaf recovered _ (holds_early_chain_value_of_residue setup.secretSeed
        setup.publicSeed layers sig.hypertree 0 tree.val leaf recovered _ residue)
  let key := forgedKey tree leaf layer
  let step := forgedSteps H setup.publicSeed sig tree.val leaf recovered layer chain
  let query := inputOf setup.publicSeed (wotsHashNode key chain step)
    ((sig.hypertree layer).wots chain)
  have hbelow : (Checksum.encode (forgedAt H setup.publicSeed layers sig.hypertree 0
      tree.val leaf recovered layer.val) chain).val < w - 1 := by
    exact hdigit.trans_le (Nat.le_pred_of_lt (Checksum.encode
      (revealedAt H setup.secretSeed setup.publicSeed
        (value H setup.secretSeed setup.publicSeed
          (.structural (.forsRoots (HonestProbes.forsKeyOf digest)))) 0 tree.val layer.val)
      chain).isLt)
  have hq : QueriesUnder cache
      (Scheme.verify (m := OracleComp HashSpec) setup.pk forge.message forge.signature) query :=
    ClaimsQueried.queriesUnder_verify_wotsClaim cache setup.pk forge.message forge.signature
      frame sig hframe hsig layer chain hbelow
  refine verifierHit_of_unavailableQuery setup base served forge
    (wotsHashNode key chain step) ((sig.hypertree layer).wots chain) hq ?_ ?_
  · apply not_available_wotsHashNode
    calc
      step.val = (Checksum.encode (forgedAt H setup.publicSeed layers sig.hypertree 0
          tree.val leaf recovered layer.val) chain).val := clampStep_val hbelow
      _ < revealedOf setup.table.1 key chain := by
        rw [revealedOf_eq_revealedAt setup base forge.message forge.signature tree leaf layer chain]
        exact hdigit
  · let msg := forgedAt H setup.publicSeed layers sig.hypertree 0
      tree.val leaf recovered layer.val
    have hstep : (⟨step.val, by have := step.isLt; omega⟩ : Fin w) =
        Checksum.encode msg chain :=
      Fin.ext (clampStep_val hbelow)
    change (sig.hypertree layer).wots chain = setup.table.1
      (.structural (wotsPosition key chain ⟨step.val, by have := step.isLt; omega⟩))
    rw [hstep, hheld, ← value_fullVerifierCache setup base forge.message forge.signature]
    obtain ⟨hlayer, htree, hleaf⟩ := forgedKey_coords tree leaf layer
    change heldValue H setup.secretSeed setup.publicSeed (layerAt 0 layer.val)
      (treeAt tree.val layer.val) (leafAt leaf tree.val layer.val) msg chain = _
    calc
      _ = heldValue H setup.secretSeed setup.publicSeed key.tree.layer.val key.tree.tree.val
          key.leaf msg chain := by
        rw [show key = forgedKey tree leaf layer from rfl, hlayer, htree, hleaf, layerAt_eq,
          Nat.zero_add]
      _ = _ := @heldValue_eq_cell H setup.secretSeed setup.publicSeed key.tree key.leaf msg chain


/-- A canonical FORS signature without an unopened verifier hit uses only disclosed secrets. -/
private theorem covered_of_canonical_fors_of_noHit (setup : Setup) (base : Bytes → HashOutput)
    (served : List HashOutput) (forge : Game.Forgery) (frame : Bytes) (sig : Signature)
    (hframe : forge.message.frame = some frame)
    (hsig : Signature.fromBytes? forge.signature = some sig)
    (noHit : ¬ VerifierHit base setup served forge)
    (canonical :
      let cache := fullVerifierCache setup base forge.message forge.signature
      let digest := digestOf cache setup.pk frame sig
      sig.fors = @Fors.sign Id Id.instMonad (replayQuery cache) (MessageDigest.forsIndices digest)
        setup.secretSeed setup.publicSeed (Scheme.forsAddress digest)) :
    let cache := fullVerifierCache setup base forge.message forge.signature
    let digest := digestOf cache setup.pk frame sig
    ∀ tree : Fin forsTrees,
      CanonicalAvailability.forsIndex (MessageDigest.forsIndices digest) tree ∈
        disclosed served (HonestProbes.forsKeyOf digest) := by
  intro cache digest tree
  let key := HonestProbes.forsKeyOf digest
  let indices := MessageDigest.forsIndices digest
  let index := CanonicalAvailability.forsIndex indices tree
  let input := inputOf setup.publicSeed (forsLeafNode key index) (sig.fors tree).secret
  by_contra excluded
  have hq : QueriesUnder cache
      (Scheme.verify (m := OracleComp HashSpec) setup.pk forge.message forge.signature) input :=
    ClaimsQueried.queriesUnder_verify_forsClaim cache setup.pk forge.message forge.signature
      frame sig hframe hsig tree
  refine noHit (verifierHit_of_unavailableQuery setup base served forge
    (forsLeafNode key index) (sig.fors tree).secret hq excluded ?_)
  have hcorrect :=
    HonestProbes.fors_sign_secret_cell cache indices setup.secretSeed setup.publicSeed key tree
  change (@Fors.sign Id Id.instMonad (replayQuery cache) indices setup.secretSeed
    setup.publicSeed (Scheme.forsAddress digest) tree).secret =
    value (replayQuery cache) setup.secretSeed setup.publicSeed (.structural (.forsPrf key index))
    at hcorrect
  calc
    (sig.fors tree).secret = _ := congrArg (fun f : ForsSignature => (f tree).secret) canonical
    _ = value (replayQuery cache) setup.secretSeed setup.publicSeed
      (.structural (.forsPrf key index)) := hcorrect
    _ = _ := congrFun (value_fullVerifierCache setup base forge.message forge.signature) _

private theorem full_messageInput_eq_base (setup : Setup) (base : Bytes → HashOutput)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (nonce : Digest) (frame : Bytes) :
    full setup base (Hashing.messageInput nonce setup.pk frame) =
      base (Hashing.messageInput nonce setup.pk frame) := by
  simp [full, setup.warm_messageInput separated nonce frame]

private theorem cellSig_fullVerifierCache (setup : Setup) (base : Bytes → HashOutput)
    (request : Message) (wire : Bytes) (randomizer : Digest) (digest : HashOutput) :
    cellSig (fullVerifierCache setup base request wire) setup.sk randomizer digest =
      cellSig setup.warm setup.sk randomizer digest := by
  apply cellSig_eq_of_warm_le
  intro input answer h
  exact verifierTraceCache_preserves _ _ _ _ _ _ _ (warm_agreesWithFn setup base) h

/-- A deviating collision at an available parent in sparse replay occurs in the stock verifier
log, at a deviating input whose canonical and open-reference targets are both the truncated base
answer. -/
private theorem exists_verifierLog_availableTarget_of_collision (setup : Setup)
    (base : Bytes → HashOutput) (served : List HashOutput) (request : Message) (wire : Bytes)
    (collision : CollisionToDeviating.AvailableDeviatingCollision setup.publicSeed
      setup.table.1 ((), fullVerifierCache setup base request wire)) :
    ∃ input, (∃ e ∈ wireVerifyLog (QueryCache.ofFn (some ∘ full setup base)) setup.pk request wire,
      e.1 = .inr input) ∧
        canonicalTarget setup.publicSeed setup.table.1 input =
          some (Hashing.truncate (base input)) ∧
        availableParentTarget setup served input = some (Hashing.truncate (base input)) := by
  obtain ⟨candidates, parent, output, havailable, hdev, hentry, hcollision⟩ := collision
  let input := canonicalInput setup.publicSeed candidates parent
  have htarget : canonicalTarget setup.publicSeed setup.table.1 input =
      some (setup.table.1 (.structural parent)) := canonicalTarget_deviating _ _ _ _ hdev
  rcases verifierTraceCache_entry _ setup.warm setup.pk request wire input output hentry with
    hwarm | ⟨⟨e, he, hin⟩, hanswer⟩
  · obtain ⟨honest, heq⟩ := Programming.cacheFrom_empty_canonical
      setup.publicSeed setup.table.1 (fullOutput setup.table.1 setup.table.2) Programming.order
      input (by change setup.warm input ≠ none; simp [hwarm])
    rw [heq, canonicalTarget_canonical] at htarget
    contradiction
  · rw [replay_full, full_eq_base_of_canonicalTarget_some setup base htarget] at hanswer
    have hmatch : canonicalTarget setup.publicSeed setup.table.1 input =
        some (Hashing.truncate (base input)) := hanswer.symm ▸ hcollision ▸ htarget
    refine ⟨input, ⟨e, he, hin⟩, hmatch, ?_⟩
    cases hparse : parseInput setup.publicSeed input with
    | none => exact absurd ⟨⟨parent, candidates⟩, rfl⟩ ((parseInput_none_iff _ _).mp hparse)
    | some parsed =>
      have hparent : parsed.parent = parent :=
        (canonicalInput_eq_iff.mp (parseInput_sound hparse)).2.1
      refine availableParentTarget_eq_of_canonicalTarget_some setup served hparse hmatch ?_
      rw [hparent]
      exact CanonicalAvailability.available_mono _ (fun _ h => by simp at h) _ havailable

/-- The FIPS 205 verifier queried a structural input with child values that
differ from the honest values. The truncated answer matches the honest value
at its parent node. -/
@[expose] def VerifierTargetHit (setup : Setup) (base : Bytes → HashOutput)
    (forge : Game.Forgery) : Prop :=
  ∃ input, (∃ entry ∈ wireVerifyLog (QueryCache.ofFn (some ∘ full setup base))
    setup.pk forge.message forge.signature, entry.1 = .inr input) ∧
    canonicalTarget setup.publicSeed setup.table.1 input = some (Hashing.truncate (base input))

/-- The verifier read a deviating structural input parsed at a parent available at the ledger,
and the base answer there truncates to the parent's cell. A deviating input has a canonical
target (`canonicalTarget`), so the full table answers it from the base table; the open reference
projects its row onto the good subspace of the same target (`availableParentTarget`). -/
@[expose] def GoodTargetReadAtAvailable (setup : Setup) (base : Bytes → HashOutput)
    (served : List HashOutput) (forge : Game.Forgery) : Prop :=
  ∃ input, (∃ entry ∈ wireVerifyLog (QueryCache.ofFn (some ∘ full setup base))
    setup.pk forge.message forge.signature, entry.1 = .inr input) ∧
    canonicalTarget setup.publicSeed setup.table.1 input = some (Hashing.truncate (base input)) ∧
    availableParentTarget setup served input = some (Hashing.truncate (base input))

/-- The common core of the open-acceptance classifications: a verifier hit, a deviating collision
at an available parent in sparse replay, or the canonical signature at a covered digest. -/
private theorem cases_of_openVerifierAccept_core (setup : Setup) (base : Bytes → HashOutput)
    (served : List HashOutput) (forge : Game.Forgery)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (accept : wireVerifyResult (QueryCache.ofFn (some ∘ reference setup served base))
      setup.pk forge.message forge.signature = true) :
    VerifierHit base setup served forge ∨
      CollisionToDeviating.AvailableDeviatingCollision setup.publicSeed setup.table.1
        ((), fullVerifierCache setup base forge.message forge.signature) ∨
      ∃ (frame : Bytes) (sig : Signature),
        forge.message.frame = some frame ∧ Signature.fromBytes? forge.signature = some sig ∧
        let digest := base (Hashing.messageInput sig.randomizer setup.pk frame)
        sig = cellSig setup.warm setup.sk sig.randomizer digest ∧
          ∀ tree : Fin forsTrees,
            CanonicalAvailability.forsIndex (MessageDigest.forsIndices digest) tree ∈
              disclosed served (HonestProbes.forsKeyOf digest) := by
  classical
  by_cases hit : VerifierHit base setup served forge
  · exact Or.inl hit
  let cache := fullVerifierCache setup base forge.message forge.signature
  have hmem := fullVerifierCache_mem_support setup base forge.message forge.signature
  have ha := (wire_verify_eq_of_not_verifierHit base setup served forge hit).trans accept
  change wireVerifyResult (QueryCache.ofFn (some ∘ full setup base))
    setup.pk forge.message forge.signature = true at ha
  rw [ha] at hmem
  obtain ⟨frame, sig, hframe, hsig, cases⟩ := CanonicalSplit.cases_of_accepted
    setup.secretSeed cache setup.warm setup.pk forge.message forge.signature
    (root_fullVerifierCache _ _ _ _) hmem ((), cache) rfl
  rcases cases with hcollision | ⟨key, chainIndex, step, hbelow, hq⟩ | hresidue |
      ⟨hkey, hfors, htree⟩
  · change CollisionToDeviating.AvailableDeviatingCollision setup.publicSeed
      (value (replayQuery cache) setup.secretSeed setup.publicSeed) ((), cache) at hcollision
    rw [value_fullVerifierCache] at hcollision
    exact Or.inr (Or.inl hcollision)
  · -- The verifier read an honest chain value below the released digit.
    change step.val < revealedOf (value (replayQuery cache) setup.secretSeed setup.publicSeed)
      key chainIndex at hbelow
    change QueriesUnder cache _ (inputOf setup.publicSeed (wotsHashNode key chainIndex step)
      (value (replayQuery cache) setup.secretSeed setup.publicSeed
        (wotsHashNode key chainIndex step).child)) at hq
    rw [value_fullVerifierCache] at hbelow hq
    exact Or.inl (verifierHit_of_unavailableQuery setup base served forge _ _ hq
      (not_available_wotsHashNode setup.table.1 served key chainIndex step hbelow) rfl)
  · let digest := digestOf cache setup.pk frame sig
    have honestKey := CanonicalSplit.honestForsKey_eq_cell setup.secretSeed setup.publicSeed cache
      (HonestProbes.forsKeyOf digest)
    change CanonicalSplit.honestForsKey setup.secretSeed setup.pk.seed cache
      (Scheme.forsAddress digest) = _ at honestKey
    rw [honestKey] at hresidue
    exact Or.inl (verifierHit_of_wotsResidue setup base served forge frame sig
      hframe hsig hresidue)
  · let digest := digestOf cache setup.pk frame sig
    have coverage := covered_of_canonical_fors_of_noHit setup base served forge frame sig
      hframe hsig hit hfors
    have hdigest := (digestOf_fullVerifierCache setup base forge.message forge.signature
      frame sig hframe hsig).trans (full_messageInput_eq_base setup base separated _ _)
    rw [← hkey] at htree
    have hsigEq : sig = cellSig cache setup.sk sig.randomizer digest :=
      cellSig_eq_of_parts _ _ _ _ hfors htree
    rw [cellSig_fullVerifierCache] at hsigEq
    change digest = base (Hashing.messageInput sig.randomizer setup.pk frame) at hdigest
    change (∀ tree : Fin forsTrees,
      CanonicalAvailability.forsIndex (MessageDigest.forsIndices digest) tree ∈
        disclosed served (HonestProbes.forsKeyOf digest)) at coverage
    rw [hdigest] at hsigEq coverage
    exact Or.inr (Or.inr ⟨frame, sig, hframe, hsig, hsigEq, coverage⟩)

/-- Assume that the public seed and root together cannot encode a bounded structural address.
If the verifier accepts under the open table, at least one of the following holds.

- The full-table verifier queries an input that matches an unopened value (`VerifierHit`).
- Its query log contains a structural target match (`VerifierTargetHit`).
- The forgery is the canonical signature at a digest whose selected FORS leaves are all
  disclosed in the signing history. -/
theorem cases_of_openVerifierAccept (setup : Setup) (base : Bytes → HashOutput)
    (served : List HashOutput) (forge : Game.Forgery)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (accept : wireVerifyResult (QueryCache.ofFn (some ∘ reference setup served base))
      setup.pk forge.message forge.signature = true) :
    VerifierHit base setup served forge ∨ VerifierTargetHit setup base forge ∨
      ∃ (frame : Bytes) (sig : Signature),
        forge.message.frame = some frame ∧ Signature.fromBytes? forge.signature = some sig ∧
        let digest := base (Hashing.messageInput sig.randomizer setup.pk frame)
        sig = cellSig setup.warm setup.sk sig.randomizer digest ∧
          ∀ tree : Fin forsTrees,
            CanonicalAvailability.forsIndex (MessageDigest.forsIndices digest) tree ∈
              disclosed served (HonestProbes.forsKeyOf digest) := by
  rcases cases_of_openVerifierAccept_core setup base served forge separated accept with
    hit | hcollision | canonical
  · exact Or.inl hit
  · obtain ⟨entry, hentry, input, hin, htarget⟩ := exists_verifierLog_match_of_deviatingCollision
      _ _ _ _ hcollision.deviatingCollision
    exact Or.inr (Or.inl ⟨input, ⟨entry, hentry, hin⟩, htarget⟩)
  · exact Or.inr (Or.inr canonical)

/-- **First-deviation classification of open acceptance.** Assume that the public seed and root
together cannot encode a bounded structural address. If the verifier accepts under the open
table, at least one of the following holds.

- The full-table verifier queries an input that matches an unopened value (`VerifierHit`).
- It reads a target of the open reference at an available parent, and the base answer lands in
  the target (`GoodTargetReadAtAvailable`).
- The forgery is the canonical signature at a digest whose selected FORS leaves are all
  disclosed in the signing history. -/
theorem cases_of_openVerifierAccept_firstDeviation (setup : Setup) (base : Bytes → HashOutput)
    (served : List HashOutput) (forge : Game.Forgery)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (accept : wireVerifyResult (QueryCache.ofFn (some ∘ reference setup served base))
      setup.pk forge.message forge.signature = true) :
    VerifierHit base setup served forge ∨ GoodTargetReadAtAvailable setup base served forge ∨
      ∃ (frame : Bytes) (sig : Signature),
        forge.message.frame = some frame ∧ Signature.fromBytes? forge.signature = some sig ∧
        let digest := base (Hashing.messageInput sig.randomizer setup.pk frame)
        sig = cellSig setup.warm setup.sk sig.randomizer digest ∧
          ∀ tree : Fin forsTrees,
            CanonicalAvailability.forsIndex (MessageDigest.forsIndices digest) tree ∈
              disclosed served (HonestProbes.forsKeyOf digest) := by
  rcases cases_of_openVerifierAccept_core setup base served forge separated accept with
    hit | hcollision | canonical
  · exact Or.inl hit
  · exact Or.inr (Or.inl (exists_verifierLog_availableTarget_of_collision setup base served
      _ _ hcollision))
  · exact Or.inr (Or.inr canonical)

end SLHDSA.SHAKE128s.CanonicalOverlay
