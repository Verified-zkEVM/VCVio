/-
Copyright (c) 2026 IAOM / Equation Capital dba Apoth3osis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abraxas1010 (IAOM / Apoth3osis)
-/

module

public import VCVio.CryptoFoundations.MerkleTree.Inductive.Batch.ToSingle
public import VCVio.CryptoFoundations.MerkleTree.Inductive.Uniqueness

/-!
# Batch Opening Uniqueness

The batch analogue of `VCVio.CryptoFoundations.MerkleTree.Inductive.Uniqueness`: any two batch
openings for the *same* selector that produce the same putative root must agree on the claimed
values of every selected leaf and on the entire (pruned) authentication data, provided the hash is
injective on the node-hash inputs the two openings induce. The Merkle root uniquely determines the
committed values at all opened positions simultaneously.

`batchOpeningHashQueries` lists the ordered child pairs hashed while recomputing the root of one
batch opening. As a set, it is the union over the selected leaves of the single-opening
transcripts `openingHashQueries` of the extracted single openings `batchToSingleProof`
(`mem_batchOpeningHashQueries_iff`): pruning removes duplicated and derivable authentication
data, not hash evaluations. `getPutativeBatchRootWithHash_unique_of_queryInjectiveOn` assumes
injectivity only on a finite log covering both transcripts (`HashInjectiveOnQueries`), which a
compressing hash can satisfy and which a random-oracle or collision-resistance argument can
discharge. The statements under global `Function.Injective2` are the special case where the log
is the union of both transcripts. For binding with no assumption on the hash, see the constructive
collision results in `Binding.lean` and the cross-selector `getPutativeBatchRootWithHash_binding`
in `ToSingle.lean`, which return a collision as data.

Two points specific to the batch setting:

* Cross-shape disagreements are impossible by typing plus inhabitation: a `pruneRight`
  opening cannot be confused with an `internalBoth` opening of the same selector, because
  the latter carries a `BatchProof` for a subtree that the former's hypothesis says has no
  selected leaves, and `BatchProof` is uninhabited on such selectors
  (`BatchProof.anySelected_of_batchProof`).
* The claimed-value tuples also agree on their (vacuous) components at pruned subtrees,
  since `SelectedValues` degenerates to a subsingleton there
  (`selectedValues_eq_of_not_anySelected`).

## Main results

- `batchOpeningHashQueries`, `BatchOpeningHashCovered` — the node-hash inputs of one batch
  opening and their coverage by a query log
- `mem_batchOpeningHashQueries_iff` — the batch transcript is the union of the transcripts of the
  single openings extracted at the selected leaves
- `getPutativeBatchRootWithHash_unique_of_queryInjectiveOn` — batch opening uniqueness under
  injectivity on a covering query log
- `getPutativeBatchRootWithHash_unique` — batch opening uniqueness under a globally injective hash
- `getPutativeBatchRootWithHash_batch_roots_ne_of_ne` — contrapositive: distinct claimed
  values at the same selector produce distinct roots
-/

@[expose] public section

namespace InductiveMerkleTree

open BinaryTree

variable {α : Type _}

/-- Over a selector with no selected leaves, the type of claimed values is degenerate: any
two values tuples are equal (every component is a `PUnit`). -/
theorem selectedValues_eq_of_not_anySelected {s : Skeleton} {sel : LeafData Bool s}
    (h : sel.anySelected = false) (v₁ v₂ : SelectedValues α sel) : v₁ = v₂ := by
  induction sel with
  | leaf b => cases b <;> [rfl; cases h]
  | internal l r ihl ihr =>
    obtain ⟨hl, hr⟩ := Bool.or_eq_false_iff.mp h
    exact Prod.ext (ihl hl ..) (ihr hr ..)

/-! ## Queried node-hash inputs -/

/-- The ordered child pairs hashed while recomputing the putative root of one batch opening,
listed in pre-order: the pair hashed at a node precedes the pairs hashed in its left subtree,
which precede those in its right subtree. -/
def batchOpeningHashQueries (hashFn : α → α → α) :
    {s : Skeleton} → {sel : LeafData Bool s} → SelectedValues α sel → BatchProof α sel →
      List (α × α)
  | _, _, _, .leaf => []
  | _, _, v, .internalBoth pl pr =>
    (getPutativeBatchRootWithHash hashFn v.1 pl, getPutativeBatchRootWithHash hashFn v.2 pr) ::
      (batchOpeningHashQueries hashFn v.1 pl ++ batchOpeningHashQueries hashFn v.2 pr)
  | _, _, v, .pruneRight _ rightRoot pl =>
    (getPutativeBatchRootWithHash hashFn v.1 pl, rightRoot) ::
      batchOpeningHashQueries hashFn v.1 pl
  | _, _, v, .pruneLeft _ leftRoot pr =>
    (leftRoot, getPutativeBatchRootWithHash hashFn v.2 pr) ::
      batchOpeningHashQueries hashFn v.2 pr

/-- Every node-hash input induced by a batch opening occurs in `log`. -/
def BatchOpeningHashCovered (hashFn : α → α → α) (log : List (α × α)) {s : Skeleton}
    {sel : LeafData Bool s} (v : SelectedValues α sel) (p : BatchProof α sel) : Prop :=
  ∀ q ∈ batchOpeningHashQueries hashFn v p, q ∈ log

/-- Every pair queried by the single opening extracted at a selected leaf is queried by the batch
opening. -/
theorem mem_batchOpeningHashQueries_of_mem_openingHashQueries (hashFn : α → α → α)
    {s : Skeleton} {sel : LeafData Bool s} (v : SelectedValues α sel) (p : BatchProof α sel)
    (idx : SkeletonLeafIndex s) (hidx : sel.get idx = true) {q : α × α}
    (hq : q ∈ openingHashQueries hashFn idx (selectedValueAt v idx hidx)
      (batchToSingleProof hashFn v p idx hidx)) :
    q ∈ batchOpeningHashQueries hashFn v p := by
  fun_induction batchToSingleProof <;>
    simp_all [openingHashQueries, batchOpeningHashQueries, selectedValueAt,
      getPutativeRootWithHash_batchToSingleProof] <;> tauto

/-- Every pair queried by a batch opening is queried by the single opening extracted at some
selected leaf. -/
theorem exists_mem_openingHashQueries_of_mem_batchOpeningHashQueries (hashFn : α → α → α)
    {s : Skeleton} {sel : LeafData Bool s} (v : SelectedValues α sel) (p : BatchProof α sel)
    {q : α × α} (hq : q ∈ batchOpeningHashQueries hashFn v p) :
    ∃ (idx : SkeletonLeafIndex s) (hidx : sel.get idx = true),
      q ∈ openingHashQueries hashFn idx (selectedValueAt v idx hidx)
        (batchToSingleProof hashFn v p idx hidx) := by
  have hroot := @getPutativeRootWithHash_batchToSingleProof _ hashFn
  induction p with
  | leaf => cases hq
  | internalBoth pl pr ihl ihr =>
    rcases List.mem_cons.mp hq with rfl | hq
    · obtain ⟨idx, hidx⟩ := pl.exists_get_eq_true
      exact ⟨.ofLeft idx, hidx, List.mem_cons.mpr (.inl (congrArg (·, _) (hroot ..).symm))⟩
    · rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨idx, hidx, hq⟩ := ihl v.1 hq
        exact ⟨.ofLeft idx, hidx, List.mem_cons_of_mem _ hq⟩
      · obtain ⟨idx, hidx, hq⟩ := ihr v.2 hq
        exact ⟨.ofRight idx, hidx, List.mem_cons_of_mem _ hq⟩
  | pruneRight _ _ pl ih =>
    rcases List.mem_cons.mp hq with rfl | hq
    · obtain ⟨idx, hidx⟩ := pl.exists_get_eq_true
      exact ⟨.ofLeft idx, hidx, List.mem_cons.mpr (.inl (congrArg (·, _) (hroot ..).symm))⟩
    · obtain ⟨idx, hidx, hq⟩ := ih v.1 hq
      exact ⟨.ofLeft idx, hidx, List.mem_cons_of_mem _ hq⟩
  | pruneLeft _ _ pr ih =>
    rcases List.mem_cons.mp hq with rfl | hq
    · obtain ⟨idx, hidx⟩ := pr.exists_get_eq_true
      exact ⟨.ofRight idx, hidx, List.mem_cons.mpr (.inl (congrArg (_, ·) (hroot ..).symm))⟩
    · obtain ⟨idx, hidx, hq⟩ := ih v.2 hq
      exact ⟨.ofRight idx, hidx, List.mem_cons_of_mem _ hq⟩

/-- **The batch transcript is the union of the single-opening transcripts.** A pair is queried by
a batch opening exactly when it is queried by the single opening `batchToSingleProof` extracted at
some selected leaf. -/
theorem mem_batchOpeningHashQueries_iff (hashFn : α → α → α)
    {s : Skeleton} {sel : LeafData Bool s} (v : SelectedValues α sel) (p : BatchProof α sel)
    (q : α × α) :
    q ∈ batchOpeningHashQueries hashFn v p ↔
      ∃ (idx : SkeletonLeafIndex s) (hidx : sel.get idx = true),
        q ∈ openingHashQueries hashFn idx (selectedValueAt v idx hidx)
          (batchToSingleProof hashFn v p idx hidx) :=
  ⟨exists_mem_openingHashQueries_of_mem_batchOpeningHashQueries hashFn v p,
    fun ⟨idx, hidx, hq⟩ => mem_batchOpeningHashQueries_of_mem_openingHashQueries hashFn v p idx
      hidx hq⟩

/-- A batch opening is covered by a log exactly when every single opening extracted at a selected
leaf is covered by it. -/
theorem batchOpeningHashCovered_iff (hashFn : α → α → α) (log : List (α × α))
    {s : Skeleton} {sel : LeafData Bool s} (v : SelectedValues α sel) (p : BatchProof α sel) :
    BatchOpeningHashCovered hashFn log v p ↔
      ∀ (idx : SkeletonLeafIndex s) (hidx : sel.get idx = true),
        OpeningHashCovered hashFn log idx (selectedValueAt v idx hidx)
          (batchToSingleProof hashFn v p idx hidx) := by
  simp only [BatchOpeningHashCovered, OpeningHashCovered, mem_batchOpeningHashQueries_iff]
  grind

/-! ## Uniqueness -/

/-- **Queried-domain batch opening uniqueness.** If two batch openings for the same selector are
covered by one transcript on which `hashFn` is injective, equality of their putative roots forces
equality of both the claimed selected values and the pruned authentication data. -/
theorem getPutativeBatchRootWithHash_unique_of_queryInjectiveOn
    (hashFn : α → α → α) (log : List (α × α)) (hinj : HashInjectiveOnQueries hashFn log)
    {s : Skeleton} {sel : LeafData Bool s}
    (v₁ v₂ : SelectedValues α sel) (p₁ p₂ : BatchProof α sel)
    (hcovered₁ : BatchOpeningHashCovered hashFn log v₁ p₁)
    (hcovered₂ : BatchOpeningHashCovered hashFn log v₂ p₂)
    (heq : getPutativeBatchRootWithHash hashFn v₁ p₁
         = getPutativeBatchRootWithHash hashFn v₂ p₂) :
    v₁ = v₂ ∧ p₁ = p₂ := by
  induction p₁ with
  | leaf => cases p₂; exact ⟨heq, rfl⟩
  | internalBoth pl₁ pr₁ ihl ihr =>
    cases p₂ with
    | internalBoth pl₂ pr₂ =>
      simp only [BatchOpeningHashCovered, batchOpeningHashQueries, List.forall_mem_cons,
        List.forall_mem_append] at hcovered₁ hcovered₂
      obtain ⟨hL, hR⟩ := Prod.mk.inj (hinj _ hcovered₁.1 _ hcovered₂.1 heq)
      obtain ⟨hvl, rfl⟩ := ihl _ _ _ hcovered₁.2.1 hcovered₂.2.1 hL
      obtain ⟨hvr, rfl⟩ := ihr _ _ _ hcovered₁.2.2 hcovered₂.2.2 hR
      exact ⟨Prod.ext hvl hvr, rfl⟩
    | pruneRight hr₂ => cases hr₂.symm.trans pr₁.anySelected_of_batchProof
    | pruneLeft hl₂ => cases hl₂.symm.trans pl₁.anySelected_of_batchProof
  | pruneRight hr₁ _ pl₁ ih =>
    cases p₂ with
    | pruneRight _ _ pl₂ =>
      simp only [BatchOpeningHashCovered, batchOpeningHashQueries, List.forall_mem_cons]
        at hcovered₁ hcovered₂
      obtain ⟨hL, rfl⟩ := Prod.mk.inj (hinj _ hcovered₁.1 _ hcovered₂.1 heq)
      obtain ⟨hvl, rfl⟩ := ih _ _ _ hcovered₁.2 hcovered₂.2 hL
      exact ⟨Prod.ext hvl (selectedValues_eq_of_not_anySelected hr₁ _ _), rfl⟩
    | internalBoth _ p₂ | pruneLeft _ _ p₂ => cases hr₁.symm.trans p₂.anySelected_of_batchProof
  | pruneLeft hl₁ _ pr₁ ih =>
    cases p₂ with
    | pruneLeft _ _ pr₂ =>
      simp only [BatchOpeningHashCovered, batchOpeningHashQueries, List.forall_mem_cons]
        at hcovered₁ hcovered₂
      obtain ⟨rfl, hR⟩ := Prod.mk.inj (hinj _ hcovered₁.1 _ hcovered₂.1 heq)
      obtain ⟨hvr, rfl⟩ := ih _ _ _ hcovered₁.2 hcovered₂.2 hR
      exact ⟨Prod.ext (selectedValues_eq_of_not_anySelected hl₁ _ _) hvr, rfl⟩
    | internalBoth p₂ | pruneRight _ _ p₂ => cases hl₁.symm.trans p₂.anySelected_of_batchProof

/-- **Batch opening uniqueness under a globally injective hash.** When `hashFn` is injective, two
batch openings for the same selector that produce the same putative root must agree on both the
claimed selected values and the entire pruned authentication data.

This is the special case of `getPutativeBatchRootWithHash_unique_of_queryInjectiveOn` whose log is
the union of the two openings' transcripts. -/
theorem getPutativeBatchRootWithHash_unique
    (hashFn : α → α → α) (hinj : Function.Injective2 hashFn)
    {s : Skeleton} {sel : LeafData Bool s}
    (v₁ v₂ : SelectedValues α sel) (p₁ p₂ : BatchProof α sel)
    (heq : getPutativeBatchRootWithHash hashFn v₁ p₁
         = getPutativeBatchRootWithHash hashFn v₂ p₂) :
    v₁ = v₂ ∧ p₁ = p₂ :=
  getPutativeBatchRootWithHash_unique_of_queryInjectiveOn hashFn
    (batchOpeningHashQueries hashFn v₁ p₁ ++ batchOpeningHashQueries hashFn v₂ p₂)
    (HashInjectiveOnQueries.of_injective2 hinj _) v₁ v₂ p₁ p₂
    (fun _ hq => List.mem_append_left _ hq) (fun _ hq => List.mem_append_right _ hq) heq

/-- Contrapositive of batch uniqueness: with an injective hash, distinct claimed value
tuples for the same selector always produce distinct putative roots, regardless of the
authentication data used. -/
theorem getPutativeBatchRootWithHash_batch_roots_ne_of_ne
    (hashFn : α → α → α) (hinj : Function.Injective2 hashFn)
    {s : Skeleton} {sel : LeafData Bool s}
    (v₁ v₂ : SelectedValues α sel) (p₁ p₂ : BatchProof α sel) (hne : v₁ ≠ v₂) :
    getPutativeBatchRootWithHash hashFn v₁ p₁
      ≠ getPutativeBatchRootWithHash hashFn v₂ p₂ :=
  fun heq => hne (getPutativeBatchRootWithHash_unique hashFn hinj v₁ v₂ p₁ p₂ heq).1

end InductiveMerkleTree
