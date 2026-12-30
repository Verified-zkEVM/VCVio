/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Bolton Bailey
-/

module

public import VCVio.CryptoFoundations.MerkleTree.Extractability
public import VCVio.CryptoFoundations.MerkleTree.Inductive.QueryBound
public import VCVio.CryptoFoundations.MerkleTree.Inductive.Extractor

/-!
# Unaddressed Merkle extractability specialization

This file exposes the ordinary unaddressed `InductiveMerkleTree` extractability API as a thin
unit-address specialization of `MerkleTreeExtractability`. The canonical stopping-time proof,
source comparison, extractor accounting, and probability numerator live in the generic module.

`unitAddressQueryModel` interprets an ordinary `(left, right)` hash input as a complete query with
address `()`. `extractabilityInner_eq_unaddressed` exposes the concrete unaddressed program for API
inspection. `Adversary` packages its committing and opening phases together with their shared
auxiliary state.

The latter half provides deterministic log-chain collision and extractor-recovery lemmas.
-/

@[expose] public section

namespace InductiveMerkleTree

open List OracleSpec OracleComp BinaryTree

variable {α : Type}

/-! ## Constant-address specialization -/

/-- Complete-query model witnessing the unaddressed tree as the unit-address specialization. -/
def unitAddressQueryModel :
    MerkleTreeExtractability.NodeQueryModel (α × α) Unit α where
  view := Extractor.queryView
  mkQuery _ input := input
  address_mkQuery _ _ := rfl
  input_mkQuery _ _ := rfl

/-- A two-phase adversary for the ordinary unaddressed Merkle extractability game. -/
structure Adversary (α : Type) (s : Skeleton) where
  /-- Auxiliary state carried from the committing phase to the opening phase. -/
  AuxState : Type
  /-- Committing phase: produce a claimed root and auxiliary state. -/
  commit : OracleComp (spec α) (α × AuxState)
  /-- Opening phase: given the auxiliary state, produce a leaf index, claimed leaf value, and
  authentication path. -/
  opening : AuxState → OracleComp (spec α)
    ((idx : SkeletonLeafIndex s) × α × List.Vector α idx.depth)

/-- Forget only the concrete API wrapper, preserving both phases definitionally. -/
abbrev Adversary.toGeneric {s : Skeleton} (𝒜 : Adversary α s) :
    MerkleTreeExtractability.Adversary (α × α) α s where
  AuxState := 𝒜.AuxState
  commit := 𝒜.commit
  opening := 𝒜.opening

/-- The combined committing and opening phases have total query bound `qb`. -/
def Adversary.IsTwoPhaseTotalQueryBound {s : Skeleton}
    (𝒜 : Adversary α s) (qb : ℕ) : Prop :=
  MerkleTreeExtractability.Adversary.IsTwoPhaseTotalQueryBound 𝒜.toGeneric qb

/-- Canonical unaddressed extractability syntax, obtained by unit-address specialization. -/
def extractabilityInner [DecidableEq α] {s : Skeleton} (𝒜 : Adversary α s) :
    OracleComp (spec α) (α × 𝒜.AuxState ×
      ((idx : SkeletonLeafIndex s) × α × List.Vector α idx.depth ×
       FullData (Option α) s × List.Vector (Option α) idx.depth × Bool)) :=
  MerkleTreeExtractability.extractabilityInner unitAddressQueryModel (fun _ => ()) 𝒜.toGeneric

private lemma getPutativeRoot_unitAddress_eq {s : Skeleton}
    (idx : SkeletonLeafIndex s) (leaf : α) (proof : List.Vector α idx.depth) :
    AddressedMerkleTree.getPutativeRootAddressedM
      (fun _ left right => liftM ((spec α).query (left, right))) idx leaf proof =
      getPutativeRoot (m := OracleComp (spec α)) idx leaf proof := by
  induction idx with
  | ofLeaf => rfl
  | ofLeft idx ih | ofRight idx ih =>
      simp only [AddressedMerkleTree.getPutativeRootAddressedM, getPutativeRoot, ih]
      rfl

/-- Concrete expansion of the canonical specialization in the established unaddressed API. -/
theorem extractabilityInner_eq_unaddressed [DecidableEq α] {s : Skeleton}
    (𝒜 : Adversary α s) :
    extractabilityInner 𝒜 =
      𝒜.commit.withQueryLog >>= fun ((root, aux), queryLog) => do
        let extractedTree := extractor s queryLog root
        let ⟨idx, leaf, proof⟩ ← 𝒜.opening aux
        let extractedProof := generateProof extractedTree idx
        let verified ← verifyProof idx leaf root proof
        return (root, aux,
          ⟨idx, leaf, proof, extractedTree, extractedProof, verified⟩) := by
  simp [extractabilityInner, MerkleTreeExtractability.extractabilityInner,
    MerkleTreeExtractability.extractabilityInnerWith,
    MerkleTreeExtractability.verifyOpening, unitAddressQueryModel,
    getPutativeRoot_unitAddress_eq, Extractor.tree]

/-- Extraction failure means successful verification with a mismatching extracted opening. -/
def OpeningExtractionFailure {s : Skeleton} {AuxState : Type} :
    α × AuxState ×
      ((idx : SkeletonLeafIndex s) × α × List.Vector α idx.depth ×
       FullData (Option α) s × List.Vector (Option α) idx.depth × Bool) → Prop :=
  fun (_, _, ⟨idx, leaf, proof, extractedTree, extractedProof, verified⟩) =>
    verified = true ∧
      (some leaf ≠ extractedTree.get idx.toNodeIndex ∨
        proof.toList.map some ≠ extractedProof.toList)

/-- Shared-random-oracle extractability game for the ordinary unaddressed tree. -/
def extractabilityExperiment [DecidableEq α] {s : Skeleton} (𝒜 : Adversary α s) :
    OracleComp (spec α) (α × 𝒜.AuxState ×
      ((idx : SkeletonLeafIndex s) × α × List.Vector α idx.depth ×
       FullData (Option α) s × List.Vector (Option α) idx.depth × Bool)) :=
  (spec α).withCacheOverlay ∅ (extractabilityInner 𝒜)

private theorem openingExtractionFailure_eq_generic
    {s : Skeleton} {AuxState : Type} :
    (OpeningExtractionFailure :
      α × AuxState ×
        ((idx : SkeletonLeafIndex s) × α × List.Vector α idx.depth ×
         FullData (Option α) s × List.Vector (Option α) idx.depth × Bool) → Prop) =
      MerkleTreeExtractability.OpeningExtractionFailure := by
  funext ⟨_, _, _, _, _, _, _, _⟩
  rfl

theorem extractabilityInner_isTotalQueryBound [DecidableEq α] {s : Skeleton}
    (𝒜 : Adversary α s) (qb : ℕ) (h : 𝒜.IsTwoPhaseTotalQueryBound qb) :
    IsTotalQueryBound (extractabilityInner 𝒜) (qb + s.depth) :=
  MerkleTreeExtractability.extractabilityInner_isTotalQueryBound _ _ 𝒜.toGeneric qb h

theorem extractabilityExperiment_isTotalQueryBound [DecidableEq α]
    {s : Skeleton} (𝒜 : Adversary α s) (qb : ℕ) (h : 𝒜.IsTwoPhaseTotalQueryBound qb) :
    IsTotalQueryBound (extractabilityExperiment 𝒜) (qb + s.depth) :=
  MerkleTreeExtractability.extractabilityExperiment_isTotalQueryBound _ _ 𝒜.toGeneric qb h

/-- Exact stopping-time numerator inherited from the query-parametric theorem. -/
def extractabilityROMErrorNumerator (s : Skeleton) (qb : ℕ) : ℕ :=
  MerkleTreeExtractability.extractabilityROMErrorNumerator s qb

/-- The cache-sensitive bound for this commitment strategy. -/
theorem extractability_rom_bound_of_commitCost [DecidableEq α] [Finite α]
    [UniformAnswerMeasure (spec α)]
    {s : Skeleton} (𝒜 : Adversary α s) (qb : ℕ)
    (h : 𝒜.IsTwoPhaseTotalQueryBound qb) :
    Pr{let z ← extractabilityExperiment 𝒜}[OpeningExtractionFailure z] ≤
      (MerkleTreeExtractability.commitCost 𝒜.toGeneric qb : ENNReal) *
    (Nat.card α : ENNReal)⁻¹ := by
  rw [openingExtractionFailure_eq_generic]
  exact MerkleTreeExtractability.extractability_rom_bound_of_commitCost _ _ 𝒜.toGeneric qb h

theorem extractability_rom_bound [DecidableEq α] [Fintype α]
    [UniformAnswerMeasure (spec α)]
    {s : Skeleton} (𝒜 : Adversary α s) (qb : ℕ)
    (h : 𝒜.IsTwoPhaseTotalQueryBound qb) :
    Pr{let z ← extractabilityExperiment 𝒜}[OpeningExtractionFailure z] ≤
      (extractabilityROMErrorNumerator s qb : ENNReal) *
    (Fintype.card α : ENNReal)⁻¹ := by
  rw [openingExtractionFailure_eq_generic]
  exact MerkleTreeExtractability.extractability_rom_bound _ _ 𝒜.toGeneric qb h

theorem extractability_rom_bound_coarse [DecidableEq α] [Fintype α]
    [UniformAnswerMeasure (spec α)]
    {s : Skeleton} (𝒜 : Adversary α s) (qb : ℕ)
    (h : 𝒜.IsTwoPhaseTotalQueryBound qb) :
    Pr{let z ← extractabilityExperiment 𝒜}[OpeningExtractionFailure z] ≤
      ((max ((2 * s.leafCount - 1) * qb) (qb.choose 2) +
        (2 * s.leafCount - 1) * s.depth : ℕ) : ENNReal) *
        (Fintype.card α : ENNReal)⁻¹ := by
  rw [openingExtractionFailure_eq_generic]
  exact MerkleTreeExtractability.extractability_rom_bound_coarse _ _ 𝒜.toGeneric qb h

theorem extractability_rom_bound_birthday_dominates
    [DecidableEq α] [Fintype α]
    [UniformAnswerMeasure (spec α)]
    {s : Skeleton} (𝒜 : Adversary α s) (qb : ℕ)
    (h : 𝒜.IsTwoPhaseTotalQueryBound qb)
    (hqb : 2 * (2 * s.leafCount - 1) + 1 ≤ qb) :
    Pr{let z ← extractabilityExperiment 𝒜}[OpeningExtractionFailure z] ≤
      ((qb.choose 2 + (2 * s.leafCount - 1) * s.depth : ℕ) : ENNReal) *
        (Fintype.card α : ENNReal)⁻¹ := by
  rw [openingExtractionFailure_eq_generic]
  exact MerkleTreeExtractability.extractability_rom_bound_birthday_dominates _ _ 𝒜.toGeneric qb h
    hqb

theorem extractability_rom_bound_quadratic
    [DecidableEq α] [Fintype α]
    [UniformAnswerMeasure (spec α)]
    {s : Skeleton} (𝒜 : Adversary α s) (qb : ℕ)
    (h : 𝒜.IsTwoPhaseTotalQueryBound qb)
    (hdominance : 2 * (2 * s.leafCount - 1) + 1 ≤ qb)
    (hdepth : 2 * (2 * s.leafCount - 1) * s.depth ≤ qb) :
    Pr{let z ← extractabilityExperiment 𝒜}[OpeningExtractionFailure z] ≤
      (qb : ENNReal) ^ 2 / (2 * Fintype.card α) := by
  rw [openingExtractionFailure_eq_generic]
  exact MerkleTreeExtractability.extractability_rom_bound_quadratic _ _ 𝒜.toGeneric qb h
    hdominance hdepth

private lemma singleHash_withQueryLog (a b : α) :
    (singleHash (m := OracleComp (spec α)) a b).withQueryLog =
      (liftM ((spec α).query (a, b)) : OracleComp (spec α) α) >>=
        fun u => pure (u, ([⟨(a, b), u⟩] : (spec α).QueryLog)) := by
  simp [singleHash, OracleComp.withQueryLog_query]

private lemma getPutativeRoot_step_withQueryLog_decompose
    (prog : OracleComp (spec α) α) (mkPair : α → α × α)
    (r : α) (log_v : (spec α).QueryLog)
    (hmem : (r, log_v) ∈ support
      (prog >>= fun a => let (l, r') := mkPair a; singleHash l r').withQueryLog) :
    ∃ a log_a, (a, log_a) ∈ support prog.withQueryLog ∧
      log_v = log_a ++ [⟨mkPair a, r⟩] := by
  simp only [OracleComp.withQueryLog_bind, singleHash_withQueryLog] at hmem
  grind

/-- A structural hash chain in the unaddressed query log. -/
def ChainInLog {s : Skeleton} (log : (spec α).QueryLog) (leaf root : α) :
    (idx : SkeletonLeafIndex s) → List.Vector α idx.depth → Prop
  | .ofLeaf, _ => leaf = root
  | .ofLeft idxLeft, proof =>
      ∃ ancestor : α,
        (⟨(ancestor, proof.head), root⟩ : (_ : α × α) × α) ∈ log ∧
        ChainInLog log leaf ancestor idxLeft proof.tail
  | .ofRight idxRight, proof =>
      ∃ ancestor : α,
        (⟨(proof.head, ancestor), root⟩ : (_ : α × α) × α) ∈ log ∧
        ChainInLog log leaf ancestor idxRight proof.tail

private lemma chainInLog_mono {s : Skeleton} (idx : SkeletonLeafIndex s)
    {log1 log2 : (spec α).QueryLog} {root leaf : α}
    {proof : List.Vector α idx.depth}
    (h_sub : ∀ q, q ∈ log1 → q ∈ log2)
    (h_chain : ChainInLog log1 leaf root idx proof) :
    ChainInLog log2 leaf root idx proof := by
  induction idx generalizing root with
  | ofLeaf => exact h_chain
  | @ofLeft sl sr idxLeft ih | @ofRight sl sr idxRight ih =>
    obtain ⟨ancestor, h_mem, h_rec⟩ := h_chain
    exact ⟨ancestor, h_sub _ h_mem, ih h_rec⟩

private lemma chainInLog_of_mem_support_getPutativeRoot
    {s : Skeleton} (idx : SkeletonLeafIndex s)
    (leaf : α) (proof : List.Vector α idx.depth) (r : α)
    (log_v : (spec α).QueryLog)
    (hmem : (r, log_v) ∈ support
        (getPutativeRoot (m := OracleComp (spec α)) idx leaf proof).withQueryLog) :
    ChainInLog log_v leaf r idx proof := by
  induction idx generalizing r log_v with
  | ofLeaf =>
    rw [show (getPutativeRoot (m := OracleComp (spec α))
        SkeletonLeafIndex.ofLeaf leaf proof) = pure leaf from rfl,
      OracleComp.withQueryLog_pure, mem_support_pure_iff] at hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmem
    rfl
  | @ofLeft sl sr idxLeft ih =>
    obtain ⟨a, log_a, h_rec, rfl⟩ :=
      getPutativeRoot_step_withQueryLog_decompose
        (getPutativeRoot (m := OracleComp (spec α)) idxLeft leaf proof.tail)
        (fun a => (a, proof.head)) r log_v hmem
    exact ⟨a, by simp, chainInLog_mono _ (fun _ => List.mem_append_left _)
      (ih proof.tail a log_a h_rec)⟩
  | @ofRight sl sr idxRight ih =>
    obtain ⟨a, log_a, h_rec, rfl⟩ :=
      getPutativeRoot_step_withQueryLog_decompose
        (getPutativeRoot (m := OracleComp (spec α)) idxRight leaf proof.tail)
        (fun a => (proof.head, a)) r log_v hmem
    exact ⟨a, by simp, chainInLog_mono _ (fun _ => List.mem_append_left _)
      (ih proof.tail a log_a h_rec)⟩

/--
If a particular transcript is in the support of a successful `verifyProof` computation
with the query log,
then that log contains a hash chain from `root` down to `leaf`.
-/
private lemma chainInLog_of_mem_support_verifyProof
    [DecidableEq α]
    {s : Skeleton} (idx : SkeletonLeafIndex s)
    (leaf root : α) (proof : List.Vector α idx.depth)
    (log_v : (spec α).QueryLog)
    (hmem : (true, log_v) ∈ support
        (verifyProof (m := OracleComp (spec α)) idx leaf root proof).withQueryLog) :
    ChainInLog log_v leaf root idx proof := by
  grind [ChainInLog, OracleComp.withQueryLog_bind, chainInLog_of_mem_support_getPutativeRoot]

/-- **Log-level binding (Collision Lemma at the log level).** Log-formalized
analog of `getPutativeRootWithHash_binding_collision`: two distinct openings
`(x, proof₁) ≠ (y, proof₂)` of the same `root` at the same index, both
witnessed by hash chains `ChainInLog` in the same `log`, force `log` to
contain a hash collision (two log entries with equal responses but distinct
inputs). -/
theorem logHasCollision_of_chainInLog_of_ne
    {s : Skeleton} (idx : SkeletonLeafIndex s)
    (log : (spec α).QueryLog) (root x y : α)
    (proof₁ proof₂ : List.Vector α idx.depth)
    (hne : (x, proof₁) ≠ (y, proof₂))
    (hc₁ : ChainInLog log x root idx proof₁)
    (hc₂ : ChainInLog log y root idx proof₂) :
    LogHasCollision log := by
  induction idx generalizing root x y with
  | ofLeaf =>
    exact absurd (Prod.ext (hc₁.trans hc₂.symm) (List.Vector.ext (fun i => i.elim0))) hne
  | ofLeft idx ih | ofRight idx ih =>
    obtain ⟨a₁, h₁_mem, hc₁⟩ := hc₁
    obtain ⟨a₂, h₂_mem, hc₂⟩ := hc₂
    by_contra hno
    have hpair := by_contra fun h => hno (.of_mem h h₁_mem h₂_mem HEq.rfl)
    simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq, and_true] at hpair
    refine hno (ih a₁ x y proof₁.tail proof₂.tail (fun heq => hne ?_) hc₁ (by grind))
    obtain ⟨rfl, htail⟩ := Prod.mk.inj heq
    rw [← proof₁.cons_head_tail, ← proof₂.cons_head_tail, htail]
    simp [hpair]

/-- **Extractor recovery to a log chain.** When the extractor's path at `idx`
is intact (the value there is `≠ none`), the extracted leaf value and proof
form a hash chain `ChainInLog` in the log. The conclusion bundles three
facts: the extracted leaf (`extLeaf`), the recovered authentication path
(`extProof`), and a chain witness in `log` connecting them to `root`. -/
theorem chainInLog_of_extractor_get_ne_none
    [DecidableEq α]
    {s : Skeleton} (idx : SkeletonLeafIndex s)
    (log : (spec α).QueryLog) (root : α)
    (h_ne_none : (extractor s log root).get idx.toNodeIndex ≠ none) :
    ∃ extLeaf : α, ∃ extProof : List.Vector α idx.depth,
      (extractor s log root).get idx.toNodeIndex = some extLeaf ∧
      (generateProof (extractor s log root) idx).toList = extProof.toList.map some ∧
      ChainInLog log extLeaf root idx extProof := by
  induction idx generalizing root with
  | ofLeaf => exact ⟨root, ⟨[], rfl⟩, rfl, rfl, rfl⟩
  | @ofLeft sl sr idx ih | @ofRight sl sr idx ih =>
    rcases hfind : log.find? (fun ⟨_, r⟩ => r == root) with _ | ⟨⟨x, y⟩, r⟩
    · rw [extractor, Extractor.tree_internal_of_children_eq_none sl sr log root
        (Extractor.children_eq_none_of_find?_eq_none log root hfind)] at h_ne_none
      exact (h_ne_none (populateDown_none_get_eq_none _ (Option.bindPair_none _) _)).elim
    · obtain rfl : r = root := by simpa using List.find?_some hfind
      rw [extractor, Extractor.tree_internal_eq_of_find?_eq sl sr log r x y hfind]
        at h_ne_none ⊢
      obtain ⟨extLeaf, extProof, h_leaf, h_proof, h_chain⟩ := ih _ h_ne_none
      exact ⟨extLeaf, _ ::ᵥ extProof, h_leaf, by simp [generateProof, h_proof], _,
        List.mem_of_find?_eq_some hfind, h_chain⟩

end InductiveMerkleTree
