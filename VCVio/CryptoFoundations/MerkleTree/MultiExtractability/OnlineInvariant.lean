/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.CryptoFoundations.MerkleTree.ExtractionKernel
public import VCVio.CryptoFoundations.MerkleTree.MultiExtractability.Evolution
public import VCVio.CryptoFoundations.MerkleTree.MultiExtractability.Targets

/-!
# Online Stability Invariant for Stateful Merkle Extraction

The predictable-target stopping theorem needs a semantic good-state invariant. `StableAt` says
that every immutable checkpoint still extracts the same partial tree at the current cumulative
log. It is true initially, is preserved by re-querying a cached entry, and is preserved by a fresh
response outside the live target union computed before that response was sampled. At a phase
boundary, recording the newly emitted root establishes stability for the new checkpoint as well.
-/

@[expose] public section

namespace MerkleTreeMultiExtractability

open BinaryTree

variable {Cfg Query Address Y : Type}

/-- Every recorded checkpoint extraction agrees with re-extraction at `log`. -/
def ExtractorState.StableAt [DecidableEq Address] [DecidableEq Y]
    (view : MerkleTreeExtractor.QueryView Query Address Y)
    {config : Configuration Cfg Address}
    (state : ExtractorState Cfg Query Address Y config)
    (log : MerkleTreeExtractor.QueryLog Query Y) : Prop :=
  ∀ tag checkpoint, ⟨tag, checkpoint⟩ ∈ state.checkpoints →
    checkpoint.extractedTree view =
      MerkleTreeExtractor.tree view (config.skeleton tag) (config.addressKey tag)
        log checkpoint.root

/-- The empty checkpoint history is stable at every log. -/
theorem ExtractorState.stableAt_empty [DecidableEq Address] [DecidableEq Y]
    (view : MerkleTreeExtractor.QueryView Query Address Y)
    (config : Configuration Cfg Address)
    (log : MerkleTreeExtractor.QueryLog Query Y) :
    (ExtractorState.empty : ExtractorState Cfg Query Address Y config).StableAt view log := by
  intro tag checkpoint hcheckpoint
  simp at hcheckpoint

/-- A cached log append preserves stability because the exact entry already appeared in the log. -/
theorem ExtractorState.StableAt.append_cached
    [DecidableEq Address] [DecidableEq Y]
    (view : MerkleTreeExtractor.QueryView Query Address Y)
    {config : Configuration Cfg Address}
    {state : ExtractorState Cfg Query Address Y config}
    {log : MerkleTreeExtractor.QueryLog Query Y}
    (hstable : state.StableAt view log)
    (query : Query) (response : Y)
    (hmem : (⟨query, response⟩ : (_query : Query) × Y) ∈ log) :
    state.StableAt view (log ++ [⟨query, response⟩]) := by
  intro tag checkpoint hcheckpoint
  rw [hstable tag checkpoint hcheckpoint]
  exact (tree_append_singleton_eq_of_mem view (config.skeleton tag)
    (config.addressKey tag) log checkpoint.root ⟨query, response⟩ hmem).symm

/-- A fresh response outside the pre-sample live target union cannot change any recorded
checkpoint extraction. -/
theorem ExtractorState.StableAt.append_of_not_mem_liveTargetSet
    [DecidableEq Address] [DecidableEq Y]
    (view : MerkleTreeExtractor.QueryView Query Address Y)
    {config : Configuration Cfg Address}
    {state : ExtractorState Cfg Query Address Y config}
    {log : MerkleTreeExtractor.QueryLog Query Y}
    (hstable : state.StableAt view log)
    (query : Query) (response : Y)
    (hresponse : response ∉ state.liveTargetSet view log) :
    state.StableAt view (log ++ [⟨query, response⟩]) := by
  intro tag checkpoint hcheckpoint
  rw [hstable tag checkpoint hcheckpoint]
  by_contra hchanged
  exact hresponse (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨⟨tag, checkpoint⟩, hcheckpoint,
    tree_ne_append_singleton_implies_response_mem_targets view _ _ log checkpoint.root
      query response hchanged⟩))

/-- At a stable log, the dynamically re-extracted live target union is exactly the immutable
checkpoint target union.  Thus harmless log growth cannot silently enlarge the set against which
the next response is tested. -/
theorem ExtractorState.StableAt.liveTargetSet_eq_targetSet
    [DecidableEq Address] [DecidableEq Y]
    (view : MerkleTreeExtractor.QueryView Query Address Y)
    {config : Configuration Cfg Address}
    {state : ExtractorState Cfg Query Address Y config}
    {log : MerkleTreeExtractor.QueryLog Query Y}
    (hstable : state.StableAt view log) :
    state.liveTargetSet view log = state.targetSet view :=
  congrArg List.toFinset (List.flatMap_congr fun ⟨tag, checkpoint⟩ hcheckpoint =>
    (MerkleTreeExtractor.targets_eq_of_tree_eq view _ _ _ _ _ _
      (hstable tag checkpoint hcheckpoint)).symm)

/-- Fixed-set form of the one-entry stability rule. -/
theorem ExtractorState.StableAt.append_of_not_mem_targetSet
    [DecidableEq Address] [DecidableEq Y]
    (view : MerkleTreeExtractor.QueryView Query Address Y)
    {config : Configuration Cfg Address}
    {state : ExtractorState Cfg Query Address Y config}
    {log : MerkleTreeExtractor.QueryLog Query Y}
    (hstable : state.StableAt view log)
    (query : Query) (response : Y)
    (hresponse : response ∉ state.targetSet view) :
    state.StableAt view (log ++ [⟨query, response⟩]) := by
  apply hstable.append_of_not_mem_liveTargetSet view query response
  rwa [hstable.liveTargetSet_eq_targetSet view]

/-- Appending a whole suffix preserves stability when every response avoids the immutable target
set of the recorded checkpoints. -/
theorem ExtractorState.StableAt.append_of_forall_not_mem_targetSet
    [DecidableEq Address] [DecidableEq Y]
    (view : MerkleTreeExtractor.QueryView Query Address Y)
    {config : Configuration Cfg Address}
    {state : ExtractorState Cfg Query Address Y config}
    {log : MerkleTreeExtractor.QueryLog Query Y}
    (hstable : state.StableAt view log)
    (suffix : MerkleTreeExtractor.QueryLog Query Y)
    (havoid : ∀ entry ∈ suffix, entry.2 ∉ state.targetSet view) :
    state.StableAt view (log ++ suffix) := by
  induction suffix generalizing log with
  | nil => simpa using hstable
  | cons entry suffix ih =>
      rw [List.forall_mem_cons] at havoid
      simpa using ih (hstable.append_of_not_mem_targetSet view entry.1 entry.2 havoid.1) havoid.2

/-- If a suffix destroys checkpoint stability, some response in that suffix belongs to the
target set fixed at the beginning of the suffix. -/
theorem ExtractorState.StableAt.exists_target_of_not_stable_append
    [DecidableEq Address] [DecidableEq Y]
    (view : MerkleTreeExtractor.QueryView Query Address Y)
    {config : Configuration Cfg Address}
    {state : ExtractorState Cfg Query Address Y config}
    {log : MerkleTreeExtractor.QueryLog Query Y}
    (hstable : state.StableAt view log)
    (suffix : MerkleTreeExtractor.QueryLog Query Y)
    (hnotStable : ¬ state.StableAt view (log ++ suffix)) :
    ∃ entry ∈ suffix, entry.2 ∈ state.targetSet view := by
  by_contra hnone
  push Not at hnone
  exact hnotStable (hstable.append_of_forall_not_mem_targetSet view suffix hnone)

/-- If a suffix adds no fresh value from the fixed target set, it preserves stability.  Target-
valued cache hits are harmless because the exact query/response entry was already present in the
initial log; non-target misses use the causal one-entry rule. -/
theorem ExtractorState.StableAt.append_of_no_freshTarget
    [DecidableEq Address] [DecidableEq Y]
    (view : MerkleTreeExtractor.QueryView Query Address Y)
    {config : Configuration Cfg Address}
    {state : ExtractorState Cfg Query Address Y config}
    {log : MerkleTreeExtractor.QueryLog Query Y}
    (hstable : state.StableAt view log)
    (suffix : MerkleTreeExtractor.QueryLog Query Y)
    (initialCache finalCache : (Query →ₒ Y).QueryCache)
    (hcacheLog : ∀ input value, initialCache input = some value →
      ∃ entry ∈ log, entry.1 = input ∧ entry.2 = value)
    (hmono : initialCache ≤ finalCache)
    (hsuffixFinal : ∀ entry ∈ suffix, finalCache entry.1 = some entry.2)
    (hnoFresh : ∀ target ∈ state.targetSet view,
      ¬ MerkleTreeExtractability.CacheAddsValue initialCache finalCache target) :
    state.StableAt view (log ++ suffix) := by
  induction suffix generalizing log with
  | nil => simpa using hstable
  | cons entry suffix ih =>
      rw [List.forall_mem_cons] at hsuffixFinal
      have hstable' : state.StableAt view (log ++ [entry]) := by
        cases hinitial : initialCache entry.1 with
        | none =>
            exact hstable.append_of_not_mem_targetSet view entry.1 entry.2 fun htarget =>
              hnoFresh entry.2 htarget ⟨entry.1, hsuffixFinal.1, hinitial⟩
        | some value =>
            obtain rfl : entry.2 = value :=
              Option.some.inj (hsuffixFinal.1.symm.trans (hmono hinitial))
            obtain ⟨cachedEntry, hmem, hquery, hvalue⟩ := hcacheLog _ _ hinitial
            obtain rfl : cachedEntry = entry := Sigma.ext hquery (heq_of_eq hvalue)
            exact hstable.append_cached view _ _ hmem
      simpa using ih hstable' (by grind) hsuffixFinal.2

/-- Terminal destabilization yields a target value added under a key absent from the initial
cache.  This is the deterministic fixed-target form consumed by the terminal ROM theorem. -/
theorem ExtractorState.StableAt.exists_freshTarget_of_not_stable_append
    [DecidableEq Address] [DecidableEq Y]
    (view : MerkleTreeExtractor.QueryView Query Address Y)
    {config : Configuration Cfg Address}
    {state : ExtractorState Cfg Query Address Y config}
    {log : MerkleTreeExtractor.QueryLog Query Y}
    (hstable : state.StableAt view log)
    (suffix : MerkleTreeExtractor.QueryLog Query Y)
    (initialCache finalCache : (Query →ₒ Y).QueryCache)
    (hcacheLog : ∀ input value, initialCache input = some value →
      ∃ entry ∈ log, entry.1 = input ∧ entry.2 = value)
    (hmono : initialCache ≤ finalCache)
    (hsuffixFinal : ∀ entry ∈ suffix, finalCache entry.1 = some entry.2)
    (hnotStable : ¬ state.StableAt view (log ++ suffix)) :
    ∃ target ∈ state.targetSet view,
      MerkleTreeExtractability.CacheAddsValue initialCache finalCache target := by
  by_contra hnone
  push Not at hnone
  exact hnotStable
    (hstable.append_of_no_freshTarget view suffix initialCache finalCache
      hcacheLog hmono hsuffixFinal hnone)

/-- Recording a root at a stable phase boundary preserves all old equalities and makes the new
checkpoint stable by construction. -/
theorem ExtractorState.StableAt.record
    [DecidableEq Address] [DecidableEq Y]
    (view : MerkleTreeExtractor.QueryView Query Address Y)
    {config : Configuration Cfg Address}
    {state : ExtractorState Cfg Query Address Y config}
    (tag : Cfg) (phaseLog : MerkleTreeExtractor.QueryLog Query Y) (root : Y)
    (hstable : state.StableAt view (state.cumulativeLog ++ phaseLog)) :
    (state.record tag phaseLog root).StableAt view
      (state.cumulativeLog ++ phaseLog) := by
  intro recordedTag checkpoint hcheckpoint
  rw [ExtractorState.record_checkpoints, List.mem_append, List.mem_singleton] at hcheckpoint
  rcases hcheckpoint with hold | hnew
  · exact hstable recordedTag checkpoint hold
  · cases hnew
    rfl

/-- Proof-facing cumulative-log form of `StableAt.record`. -/
theorem ExtractorState.StableAt.recordCumulative
    [DecidableEq Address] [DecidableEq Y]
    (view : MerkleTreeExtractor.QueryView Query Address Y)
    {config : Configuration Cfg Address}
    {state : ExtractorState Cfg Query Address Y config}
    (tag : Cfg) (cumulativeLog : MerkleTreeExtractor.QueryLog Query Y) (root : Y)
    (hstable : state.StableAt view cumulativeLog) :
    (state.recordCumulative tag cumulativeLog root).StableAt view cumulativeLog := by
  intro recordedTag checkpoint hcheckpoint
  rw [ExtractorState.recordCumulative_checkpoints, List.mem_append,
    List.mem_singleton] at hcheckpoint
  rcases hcheckpoint with hold | hnew
  · exact hstable recordedTag checkpoint hold
  · cases hnew
    rfl

/-- Stability rules out the checkpoint-versus-terminal branch at the same log. -/
theorem ExtractorState.StableAt.not_hasCheckpointTerminalExtractionDisagreement
    [DecidableEq Address] [DecidableEq Y]
    (view : MerkleTreeExtractor.QueryView Query Address Y)
    {config : Configuration Cfg Address}
    {state : ExtractorState Cfg Query Address Y config}
    (terminalSuffix : MerkleTreeExtractor.QueryLog Query Y)
    (hstable : state.StableAt view (state.terminalLog terminalSuffix)) :
    ¬ HasCheckpointTerminalExtractionDisagreement view state terminalSuffix := by
  rintro ⟨tag, checkpoint, hcheckpoint, hdisagreement⟩
  exact hdisagreement (hstable tag checkpoint hcheckpoint)

/-- At a common stable log, two checkpoints with the same configuration and root necessarily
extract the same tree. -/
theorem ExtractorState.StableAt.not_hasEqualRootExtractionDisagreement
    [DecidableEq Address] [DecidableEq Y]
    (view : MerkleTreeExtractor.QueryView Query Address Y)
    {config : Configuration Cfg Address}
    {state : ExtractorState Cfg Query Address Y config}
    {log : MerkleTreeExtractor.QueryLog Query Y}
    (hstable : state.StableAt view log) :
    ¬ HasEqualRootExtractionDisagreement view state := by
  rintro ⟨tag, left, right, hleft, hright, hroot, hne⟩
  apply hne
  rw [hstable tag left hleft, hstable tag right hright, hroot]

/-- Under terminal stability, the strongest three-branch event reduces exactly to accepted-opening
disagreement. This is stronger than the public two-branch reduction: equal-root inconsistency is
also impossible at one common stable log. -/
theorem failure_iff_hasAcceptedOpeningDisagreement_of_stableAt
    [DecidableEq Address] [DecidableEq Y]
    (view : MerkleTreeExtractor.QueryView Query Address Y)
    {config : Configuration Cfg Address}
    (state : ExtractorState Cfg Query Address Y config)
    (attempts : List (AnyEvaluatedOpeningClaim Cfg Query Address Y config))
    (terminalSuffix : MerkleTreeExtractor.QueryLog Query Y)
    (hstable : state.StableAt view (state.terminalLog terminalSuffix)) :
    AnyCheckpointExtractionDisagreement view state attempts terminalSuffix ↔
      HasAcceptedOpeningDisagreement view state attempts := by
  simp [AnyCheckpointExtractionDisagreement, hstable.not_hasEqualRootExtractionDisagreement view,
    hstable.not_hasCheckpointTerminalExtractionDisagreement view terminalSuffix]

/-- The textbook two-branch event has the same accepted-opening normal form under stability. -/
theorem textbookFailure_iff_hasAcceptedOpeningDisagreement_of_stableAt
    [DecidableEq Address] [DecidableEq Y]
    (view : MerkleTreeExtractor.QueryView Query Address Y)
    {config : Configuration Cfg Address}
    (state : ExtractorState Cfg Query Address Y config)
    (attempts : List (AnyEvaluatedOpeningClaim Cfg Query Address Y config))
    (terminalLog : MerkleTreeExtractor.QueryLog Query Y)
    (hstable : state.StableAt view terminalLog) :
    OpeningOrEqualRootDisagreement view state attempts ↔
      HasAcceptedOpeningDisagreement view state attempts :=
  or_iff_left (hstable.not_hasEqualRootExtractionDisagreement view)

end MerkleTreeMultiExtractability
