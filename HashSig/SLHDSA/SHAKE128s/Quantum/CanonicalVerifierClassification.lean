/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalTerminal
public import HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalTargetTable
public import HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalSigner
import HashSig.SLHDSA.SHAKE128s.Proof.CanonicalSplit
import HashSig.SLHDSA.SHAKE128s.Proof.ShareEvent
import HashSig.SLHDSA.SHAKE128s.Quantum.VerifierTraceCache
import all HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalOverlay
import all HashSig.SLHDSA.SHAKE128s.Quantum.CanonicalTerminal

/-!
# Classifying an accepted canonical wire forgery

A sparse replay starts with the canonical graph and records only the stock
verifier's actual queries. A structural collision is therefore a target match
in that query log. A WOTS residue or an undisclosed canonical FORS secret
makes the verifier query an unopened value. Outside those two events, the
accepted signature is the canonical signature at a covered digest.
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open ShareGame ShareSigner CacheReplay HiddenVerifier VerifierProbes SplitCharged CanonicalTarget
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
    unfold Setup.warm
    rw [Programming.cacheFrom_lookup, ite_eq_left (Programming.mem_order node)]
  have hc := verifierTraceCache_preserves (QueryCache.ofFn (some ∘ full setup base))
    setup.warm setup.pk request wire _ _ (warm_agreesWithFn setup base) hw
  change fullVerifierCache setup base request wire _ = _ at hc
  rw [replay, hc]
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
    unfold Scheme.verify
    rw [hframe, hsig]
    exact .head input _
  have hlog := mem_fullVerifierLog_of_queriesUnder setup base request wire input hq
  have hentry := verifierTraceCache_apply_of_log
    (QueryCache.ofFn (some ∘ full setup base)) setup.warm setup.pk request wire input hlog
  change ((fullVerifierCache setup base request wire input).getD default) = full setup base input
  change fullVerifierCache setup base request wire input = some (full setup base input) at hentry
  rw [hentry]
  rfl

private theorem unionCache_fullVerifierCache (setup : Setup) (base : Bytes → HashOutput)
    (request : Message) (wire : Bytes) :
    RedrawCell.unionCache setup.publicSeed setup.table (fullVerifierCache setup base request wire) =
      fullVerifierCache setup base request wire := by
  apply QueryCache.ext
  intro input
  rw [RedrawCell.unionCache, QueryCache.ofFn_apply, RedrawCell.openCache_total]
  change (match setup.warm input with
    | some output => some output
    | none => fullVerifierCache setup base request wire input) = _
  split
  · rename_i answer eq
    exact (verifierTraceCache_preserves _ _ _ _ _ _ _ (warm_agreesWithFn setup base) eq).symm
  · rfl

private theorem honestRevealed_fullVerifierCache_le (setup : Setup) (base : Bytes → HashOutput)
    (request : Message) (wire : Bytes) (key : WotsKey) (chain : Fin chains) :
    GraphStakes.honestRevealed (replayQuery (fullVerifierCache setup base request wire))
        setup.secretSeed setup.publicSeed key chain ≤
      ShareCells.revealedOf setup.table.1 key chain := by
  have h := ShareEvent.honestRevealed_le_revealedOf setup.publicSeed setup.table
    (fullVerifierCache setup base request wire) key chain
  rwa [unionCache_fullVerifierCache] at h

private theorem unopenedMatch_of_sens (setup : Setup) (served : List HashOutput)
    (input : Bytes) (h : Sens setup served input) :
    HiddenRelease.UnopenedMatch (opened setup served) setup.table.1
      (locateGuess setup.publicSeed input) := by
  rcases h with ⟨node, hunopened, hinput⟩
  refine ⟨node.child, setup.table.1 node.child, ?_, ?_, rfl⟩
  · change GraphStakes.inputOf setup.publicSeed node (setup.table.1 node.child) = input at hinput
    rw [← hinput, locateGuess_inputOf]
  · exact fun hmem => hunopened ((mem_opened _ _ _).mp hmem)

private theorem verifierHit_of_sens (setup : Setup) (base : Bytes → HashOutput)
    (served : List HashOutput) (forge : Game.Forgery) (input : Bytes)
    (hq : QueriesUnder (fullVerifierCache setup base forge.message forge.signature)
      (Scheme.verify (m := OracleComp HashSpec) setup.pk forge.message forge.signature) input)
    (hsens : Sens setup served input) : VerifierHit base setup served forge :=
  ⟨input, mem_fullVerifierLog_of_queriesUnder _ _ _ _ _ hq, unopenedMatch_of_sens _ _ _ hsens⟩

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
          (.structural (.forsRoots (forsKeyOfDigest digest))))) :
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
  let query := GraphStakes.inputOf setup.publicSeed (GraphStakes.wotsHashNode key chain step)
    ((sig.hypertree layer).wots chain)
  have hbelow : (Checksum.encode (forgedAt H setup.publicSeed layers sig.hypertree 0
      tree.val leaf recovered layer.val) chain).val < w - 1 := by
    exact hdigit.trans_le (Nat.le_pred_of_lt (Checksum.encode
      (revealedAt H setup.secretSeed setup.publicSeed (value H setup.secretSeed setup.publicSeed
        (.structural (.forsRoots (forsKeyOfDigest digest)))) 0 tree.val layer.val) chain).isLt)
  have hq : QueriesUnder cache
      (Scheme.verify (m := OracleComp HashSpec) setup.pk forge.message forge.signature) query :=
    ClaimsQueried.queriesUnder_verify_wotsClaim cache setup.pk forge.message forge.signature
      frame sig hframe hsig layer chain hbelow
  refine verifierHit_of_sens setup base served forge query hq ?_
  apply GraphStakes.sensitive_wotsClaim
  · calc
      step.val = (Checksum.encode (forgedAt H setup.publicSeed layers sig.hypertree 0
          tree.val leaf recovered layer.val) chain).val := clampStep_val hbelow
      _ < GraphStakes.honestRevealed H setup.secretSeed setup.publicSeed key chain := by
        rw [SplitRouted.honestRevealed_eq_revealedAt setup.secretSeed setup.publicSeed
          tree leaf layer chain]
        exact hdigit
      _ ≤ ShareCells.revealedOf setup.table.1 key chain := honestRevealed_fullVerifierCache_le
        setup base forge.message forge.signature key chain
  · let msg := forgedAt H setup.publicSeed layers sig.hypertree 0
      tree.val leaf recovered layer.val
    have hstep : (⟨step.val, by have := step.isLt; omega⟩ : Fin w) =
        Checksum.encode msg chain :=
      Fin.ext (clampStep_val hbelow)
    rw [hstep, hheld, ← value_fullVerifierCache setup base forge.message forge.signature]
    obtain ⟨hlayer, htree, hleaf⟩ := SplitRouted.forgedKey_coords tree leaf layer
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
      GraphStakes.forsIndex (MessageDigest.forsIndices digest) tree ∈
        disclosed served (forsKeyOfDigest digest) := by
  intro cache digest tree
  let key := forsKeyOfDigest digest
  let indices := MessageDigest.forsIndices digest
  let index := GraphStakes.forsIndex indices tree
  let input := GraphStakes.inputOf setup.publicSeed (GraphStakes.forsLeafNode key index)
    ((sig.fors tree).secret)
  by_contra excluded
  have hq : QueriesUnder cache
      (Scheme.verify (m := OracleComp HashSpec) setup.pk forge.message forge.signature) input :=
    ClaimsQueried.queriesUnder_verify_forsClaim cache setup.pk forge.message forge.signature
      frame sig hframe hsig tree
  refine noHit (verifierHit_of_sens setup base served forge input hq ?_)
  apply GraphStakes.sensitive_forsClaim (revealed := ShareCells.revealedOf setup.table.1)
    (signedAt := disclosed)
  · exact excluded
  · have hcorrect := HonestProbes.fors_sign_secret_cell cache indices setup.secretSeed
      setup.publicSeed key tree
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
  have h := ServedAgreement.openCache_messageInput_eq_none setup.publicSeed nonce setup.pk
    frame separated (fun _ => True) setup.table
  rw [RedrawCell.openCache_total] at h
  change setup.warm (Hashing.messageInput nonce setup.pk frame) = none at h
  rw [full, h]
  rfl

private theorem cellSig_fullVerifierCache (setup : Setup) (base : Bytes → HashOutput)
    (request : Message) (wire : Bytes) (randomizer : Digest) (digest : HashOutput) :
    cellSig (fullVerifierCache setup base request wire) setup.sk randomizer digest =
      cellSig setup.warm setup.sk randomizer digest := by
  let cache := fullVerifierCache setup base request wire
  let sign := signAfter (m := OracleComp HashSpec) randomizer setup.sk digest
  have hcache (input : Bytes) (queried : QueriesUnder setup.warm sign input) :
      setup.warm input = cache input := by
    have hp := probes_signAfter setup.warm randomizer setup.sk digest input queried
    rw [ShareCouple.warm_eq_warmCache] at hp
    have hw : setup.warm input ≠ none := by
      rw [ShareCouple.warm_eq_warmCache]
      exact HonestProbes.warmCache_ne_none _ _ _ _ hp
    obtain ⟨output, hout⟩ := Option.ne_none_iff_exists'.mp hw
    exact hout.trans (verifierTraceCache_preserves (QueryCache.ofFn (some ∘ full setup base))
      setup.warm setup.pk request wire _ _ (warm_agreesWithFn setup base) hout).symm
  have h := simulateQ_replay_congr sign setup.warm cache hcache
  rw [@signAfter_simulate Id Id.instMonad _ (replay setup.warm) (replayQuery setup.warm)
    (fun _ => rfl), @signAfter_simulate Id Id.instMonad _ (replay cache) (replayQuery cache)
    (fun _ => rfl)] at h
  exact h.symm

/-- The stock verifier queried a deviating payload that reproduced its canonical target. -/
@[expose] def VerifierTargetHit (setup : Setup) (base : Bytes → HashOutput)
    (forge : Game.Forgery) : Prop :=
  ∃ input, (∃ entry ∈ wireVerifyLog (QueryCache.ofFn (some ∘ full setup base))
    setup.pk forge.message forge.signature, entry.1 = .inr input) ∧
    canonicalTarget setup.publicSeed setup.table.1 input = some (Hashing.truncate (base input))

/-- An open-table acceptance uses an unopened value, makes a structural target match,
or returns the canonical signature at a digest covered by the signing ledger. -/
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
            GraphStakes.forsIndex (MessageDigest.forsIndices digest) tree ∈
              disclosed served (forsKeyOfDigest digest) := by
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
  rcases cases with hcollision | hresidue | ⟨hkey, hfors, htree⟩
  · change StructuralTerm.DeviatingCollision setup.publicSeed
      (value (replayQuery cache) setup.secretSeed setup.publicSeed) ((), cache) at hcollision
    rw [value_fullVerifierCache] at hcollision
    obtain ⟨entry, hentry, input, hin, htarget⟩ :=
      exists_verifierLog_match_of_deviatingCollision _ _ _ _ hcollision
    exact Or.inr (Or.inl ⟨input, ⟨entry, hentry, hin⟩, htarget⟩)
  · exact Or.inl (verifierHit_of_wotsResidue setup base served forge frame sig
      hframe hsig hresidue)
  · let digest := digestOf cache setup.pk frame sig
    have coverage := covered_of_canonical_fors_of_noHit setup base served forge frame sig
      hframe hsig hit hfors
    have hdigest := (digestOf_fullVerifierCache setup base forge.message forge.signature
      frame sig hframe hsig).trans (full_messageInput_eq_base setup base separated _ _)
    rw [← hkey] at htree
    have hsigEq := @CanonicalSignature.eq_signInternalAt (replayQuery cache) setup.sk frame sig
      hfors htree
    change sig = cellSig cache setup.sk sig.randomizer digest at hsigEq
    rw [cellSig_fullVerifierCache] at hsigEq
    change digest = base (Hashing.messageInput sig.randomizer setup.pk frame) at hdigest
    change (∀ tree : Fin forsTrees,
      GraphStakes.forsIndex (MessageDigest.forsIndices digest) tree ∈
        disclosed served (forsKeyOfDigest digest)) at coverage
    rw [hdigest] at hsigEq coverage
    exact Or.inr (Or.inr ⟨frame, sig, hframe, hsig, hsigEq, coverage⟩)

end SLHDSA.SHAKE128s.CanonicalOverlay
