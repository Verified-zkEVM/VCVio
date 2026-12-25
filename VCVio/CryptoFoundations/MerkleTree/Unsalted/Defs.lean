/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import VCVio.CryptoFoundations.MerkleTree.LabelledPath
public import VCVio.CryptoFoundations.MerkleTree.Recovery
public import VCVio.CryptoFoundations.MerkleTree.Salted.Defs
public import VCVio.CryptoFoundations.VectorCommitment.Completeness
public import VCVio.CryptoFoundations.VectorCommitment.NonadaptiveCheck

/-!
# Unsalted Merkle commitments over a shared oracle

This module defines unsalted perfect-binary Merkle tree vector commitments over an arbitrary
shared oracle `X →ₒ Y`, parameterized by a `MerkleTreeHashing.QueryEncoding X LeafRole Unit Msg Y`
whose internal-node encoder `enc.node () : Y × Y → X` is common across all trees while leaf
encoders `enc.leaf role : Msg → X` may vary by leaf role `role : LeafRole`.

Unlike `SaltedMerkle`, leaves carry no salts and `Commit` uses no uniform coins from `unifSpec`.
This matches deterministic shared-oracle Merkle commitments such as leanVM's Keccak-256 trees
without domain separation by tree index, described in Aria Naraghi's post-quantum soundness
analysis (https://ethresear.ch/t/26382, §5; https://github.com/aryaethn/leanvm-pq-soundness,
Lemma O4).

## Main definitions

* `UnsaltedMerkle.scheme`: deterministic unsalted Merkle `DetVectorCommitment` at role `role`
  and depth `d`.
* `UnsaltedMerkle.nonadaptiveCheck`: nonadaptive check with query budget `q * (d + 1)`.
* `UnsaltedMerkle.extract`: deterministic tree/leaf extractor over one partial table `D`.
* `UnsaltedMerkle.halfPreimages`: child labels appearing in supported internal-node entries of `D`.
-/

public section

open OracleComp OracleSpec BinaryTree MerkleTreeHashing MerkleTreeExtractor

universe uX uY uR uM

namespace UnsaltedMerkle

/-- Typed partial tree of digest labels for an unsalted Merkle commitment of depth `d`. -/
abbrev Td (Y : Type uY) (d : ℕ) :=
  FullData (Option Y) (Skeleton.perfect d)

/-- The entirely unknown partial tree trapdoor. -/
@[expose]
def tdBot {Y : Type uY} {d : ℕ} : Td Y d :=
  populateDown (Skeleton.perfect d) (fun _ ↦ (none, none)) none

/-- Partial trees of a fixed depth over a finite digest type form a finite type. -/
noncomputable instance instFintypeTd {Y : Type uY} [Fintype Y] (d : ℕ) : Fintype (Td Y d) :=
  Fintype.ofFinite _

/-- The path-label and sibling pairs along a root-to-leaf path, without leaf salts. -/
structure PathProof (Y : Type uY) (d : ℕ) where
  /-- At each edge in root-to-leaf order, the child digest on the path and its sibling digest. -/
  path : List.Vector (Y × Y) d
  deriving DecidableEq

/-- An unsalted opening carries a `PathProof` at every answered position. -/
abbrev Pf (Y : Type uY) (d : ℕ) :=
  Fin (2 ^ d) → Option (PathProof Y d)

variable {X : Type uX} {Y : Type uY} {LeafRole : Type uR} {Msg : Type uM} {d : ℕ}

/-- Regard the path vector at a typed leaf index of the perfect tree. -/
@[expose]
def PathProof.at (pp : PathProof Y d) (i : SkeletonLeafIndex (Skeleton.perfect d)) :
    List.Vector (Y × Y) i.depth :=
  ⟨pp.path.toList, by simp⟩

/-- Read the requested labelled authentication paths from a partial trapdoor tree. -/
@[expose]
def opening (d : ℕ) (Q : Finset (Fin (2 ^ d))) (td : Td Y d) : Pf Y d :=
  fun i ↦ if i ∈ Q then
    (readPath td (SkeletonLeafIndex.perfectEquiv d i)).map fun p ↦ ⟨⟨p.toList, by simp⟩⟩
  else none

/-- The query log of an opened leaf: the leaf check followed by the prescribed node checks in
root-to-leaf order. -/
@[expose]
def leafLog (enc : QueryEncoding X LeafRole Unit Msg Y) (role : LeafRole) (rt : Y)
    (i : Fin (2 ^ d)) (a : Msg) (pp : PathProof Y d) : QueryLog (X →ₒ Y) :=
  (pathLog (enc.node ()) (enc.leaf role a) (SkeletonLeafIndex.perfectEquiv d i)
    rt (pp.at _)).rotate d

/-- The query log of the prescribed checks at an answered and opened position. -/
@[expose]
def entryLog (enc : QueryEncoding X LeafRole Unit Msg Y) (role : LeafRole) (rt : Y)
    (i : Fin (2 ^ d)) : Option Msg → Option (PathProof Y d) → QueryLog (X →ₒ Y)
  | some a, some pp => leafLog enc role rt i a pp
  | _, _ => []

/-- Reject mismatched domains; otherwise log each prescribed check once. -/
@[expose]
def pairs [DecidableEq X] [DecidableEq Y]
    (enc : QueryEncoding X LeafRole Unit Msg Y) (role : LeafRole) (d : ℕ) (rt : Y)
    (ans : PartialVec (2 ^ d) Msg) (pf : Pf Y d) : Option (QueryLog (X →ₒ Y)) :=
  if ∀ i, (pf i).isSome = (ans i).isSome then
    some ((List.finRange (2 ^ d)).flatMap fun i ↦ entryLog enc role rt i (ans i) (pf i)).dedup
  else none

/-- Check the prescribed log against a partial oracle table `D`. -/
@[expose]
def checkOn [DecidableEq X] [DecidableEq Y]
    (enc : QueryEncoding X LeafRole Unit Msg Y) (role : LeafRole) (d : ℕ)
    (D : X → Option Y) (rt : Y) (ans : PartialVec (2 ^ d) Msg) (pf : Pf Y d) : Bool :=
  (pairs enc role d rt ans pf).elim false (QueryLog.agreesWith (.ofFn D))

variable (enc : QueryEncoding X LeafRole Unit Msg Y) (role : LeafRole)

/-- One opening prescribes exactly one check per edge and one leaf check. -/
theorem length_leafLog (rt : Y) (i : Fin (2 ^ d)) (a : Msg) (pp : PathProof Y d) :
    (leafLog enc role rt i a pp).length = d + 1 := by
  simp [leafLog, length_pathLog]

/-- An unanswered position contributes no checks. -/
theorem length_entryLog_le (rt : Y) (i : Fin (2 ^ d)) (a : Option Msg)
    (pp : Option (PathProof Y d)) :
    (entryLog enc role rt i a pp).length ≤ if a.isSome then d + 1 else 0 := by
  cases a <;> cases pp <;> simp [entryLog, length_leafLog]

/-- A generated opening records the tree's typed labelled path. -/
theorem path_of_opening_eq_some {Q : Finset (Fin (2 ^ d))} {td : Td Y d}
    {i : Fin (2 ^ d)} {pp : PathProof Y d} (h : opening d Q td i = some pp) :
    readPath td (SkeletonLeafIndex.perfectEquiv d i) = some (pp.at _) := by
  simp only [opening] at h
  split_ifs at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  exact hp

section Check

variable [DecidableEq X] [DecidableEq Y]

/-- The log has at most `d + 1` entries per opened position. -/
theorem length_pairs_le (rt : Y) (ans : PartialVec (2 ^ d) Msg) (pf : Pf Y d)
    (log : QueryLog (X →ₒ Y)) (h : pairs enc role d rt ans pf = some log) :
    log.length ≤ ans.dom.card * (d + 1) := by
  unfold pairs at h
  split_ifs at h with hpf
  obtain rfl := Option.some.inj h.symm
  refine (List.dedup_sublist _).length_le.trans ?_
  rw [List.length_flatMap]
  calc ((List.finRange (2 ^ d)).map fun ι ↦ (entryLog enc role rt ι (ans ι) (pf ι)).length).sum
      ≤ ((List.finRange (2 ^ d)).map fun ι ↦ if (ans ι).isSome then d + 1 else 0).sum :=
        List.sum_le_sum fun ι _ ↦ length_entryLog_le enc role rt ι _ _
    _ = ∑ ι, if (ans ι).isSome then d + 1 else 0 := by
        rw [← List.sum_ofFn, List.ofFn_eq_map]
    _ = ans.dom.card * (d + 1) := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        rfl

end Check

/-- Root, node, and answered-leaf equations of an unsalted partial trapdoor. -/
structure Consistent (G : X → Y → Prop) (enc : QueryEncoding X LeafRole Unit Msg Y)
    (role : LeafRole) (rt : Y) (ans : PartialVec (2 ^ d) Msg) (td : Td Y d) : Prop where
  /-- The trapdoor carries the claimed root. -/
  root : td.getRootValue = some rt
  /-- Present children have their siblings and satisfy the parent hash relation. -/
  closed : PartialTreeConsistent G (enc.node ()) td
  /-- Answered leaves satisfy the prescribed leaf hash relation. -/
  leaf : ∀ i a, ans i = some a → ∃ label,
    td.get (SkeletonLeafIndex.perfectEquiv d i).toNodeIndex = some label ∧
    G (enc.leaf role a) label

namespace Consistent

variable {G : X → Y → Prop} {enc : QueryEncoding X LeafRole Unit Msg Y} {role : LeafRole}
  {rt : Y} {ans : PartialVec (2 ^ d) Msg} {td : Td Y d}

/-- Every answered leaf has a complete labelled opening whose prescribed checks hold. -/
theorem opening_eq_some (hc : Consistent G enc role rt ans td) {i : Fin (2 ^ d)} {a : Msg}
    (ha : ans i = some a) : ∃ pp, opening d ans.dom td i = some pp ∧
      ∀ q ∈ leafLog enc role rt i a pp, G q.1 q.2 := by
  obtain ⟨label, hl, hg⟩ := hc.leaf i a ha
  obtain ⟨root, p, hr, hp, hg⟩ := hc.closed.readPath _ hl hg
  rw [hc.root] at hr
  cases hr
  refine ⟨⟨⟨p.toList, by simp⟩⟩, ?_, ?_⟩
  · simp [opening, PartialVec.mem_dom, ha, hp]
  · intro q hq
    exact hg q (List.mem_rotate.mp hq)

/-- Openings of a consistent trapdoor parse, and all their prescribed relations hold. -/
theorem pairs_opening [DecidableEq X] [DecidableEq Y]
    (hc : Consistent G enc role rt ans td) :
    ∃ log, pairs enc role d rt ans (opening d ans.dom td) = some log ∧
      ∀ q ∈ log, G q.1 q.2 := by
  have hpf : ∀ i, (opening d ans.dom td i).isSome = (ans i).isSome := by
    intro i
    cases ha : ans i with
    | none => simp [opening, PartialVec.mem_dom, ha]
    | some a => obtain ⟨pp, hp, _⟩ := hc.opening_eq_some ha; simp [hp]
  refine ⟨_, ite_eq_left hpf, fun q hq ↦ ?_⟩
  rw [List.mem_dedup, List.mem_flatMap] at hq
  obtain ⟨i, _, hq⟩ := hq
  cases ha : ans i with
  | none => simp [ha, entryLog] at hq
  | some a =>
      obtain ⟨pp, hp, hg⟩ := hc.opening_eq_some ha
      rw [ha, hp] at hq
      exact hg q hq

end Consistent

/-- The honest tree for fixed messages and a fixed hash function. -/
@[expose]
def honestTree (enc : QueryEncoding X LeafRole Unit Msg Y) (role : LeafRole) (d : ℕ)
    (H : X → Y) (msg : Fin (2 ^ d) → Msg) : Y × Td Y d :=
  let leaves := LeafData.ofFun (Skeleton.perfect d) fun i ↦
    H (enc.leaf role (msg ((SkeletonLeafIndex.perfectEquiv d).symm i)))
  let t := populateUp leaves fun a b ↦ H (enc.node () (a, b))
  (t.getRootValue, t.map some)

/-- Honest trapdoors satisfy the fixed hash equations for every restriction of the message. -/
theorem consistent_honestTree (enc : QueryEncoding X LeafRole Unit Msg Y) (role : LeafRole)
    (d : ℕ) (H : X → Y) (msg : Fin (2 ^ d) → Msg) (Q : Finset (Fin (2 ^ d))) :
    Consistent (fun x y ↦ H x = y) enc role (honestTree enc role d H msg).1
      (PartialVec.restrict msg Q) (honestTree enc role d H msg).2 := by
  refine ⟨FullData.map_getRootValue _ _, partialTreeConsistent_populateUp _ _ _, ?_⟩
  intro i a ha
  have hmsg : a = msg i := by
    by_cases hi : i ∈ Q <;> simp [hi] at ha
    exact ha.symm
  subst a
  refine ⟨H (enc.leaf role (msg i)), ?_, rfl⟩
  simp [honestTree]

/-- Build the unsalted Merkle commitment through the shared addressed Merkle builder. -/
@[expose]
def commitTree (enc : QueryEncoding X LeafRole Unit Msg Y) (role : LeafRole) (d : ℕ)
    (msg : Fin (2 ^ d) → Msg) : OracleComp (X →ₒ Y) (Y × Td Y d) := do
  let t ← AddressedMerkleTree.buildMerkleTreeAddressedM (s := Skeleton.perfect d)
    (fun i ↦ (X →ₒ Y).query (enc.leaf role (msg ((SkeletonLeafIndex.perfectEquiv d).symm i))))
    (fun _ a b ↦ (X →ₒ Y).query (enc.node () (a, b)))
  pure (t.getRootValue, t.map some)

/-- Fixed-function simulation gives equality of the root and every label of the honest tree. -/
theorem simulateQ_commitTree {m : Type uY → Type*} [Monad m] [LawfulMonad m]
    (enc : QueryEncoding X LeafRole Unit Msg Y) (role : LeafRole) (d : ℕ) (H : X → Y)
    (msg : Fin (2 ^ d) → Msg) :
    simulateQ ⟨fun x ↦ (pure (H x) : m Y)⟩ (commitTree enc role d msg) =
      pure (honestTree enc role d H msg) := by
  simp only [commitTree, simulateQ_bind, simulateQ_pure]
  rw [AddressedMerkleTree.simulateQ_buildMerkleTreeAddressedM_with]
  simp only [simulateQ_spec_query]
  rw [AddressedMerkleTree.buildMerkleTreeAddressedM_pure, pure_bind,
    AddressedMerkleTree.buildMerkleTreeAddressed_const]
  rfl

section Scheme

variable {Y : Type}

/-- The deterministic unsalted Merkle commitment at leaf role `role` and depth `d`.
`Commit` hashes bottom-up with no salts or uniform-sampling queries, `Open` extracts
authentication paths from the partial tree, and `Check` rechecks the prescribed query log. -/
@[expose]
def scheme [DecidableEq X] [DecidableEq Y]
    (enc : QueryEncoding X LeafRole Unit Msg Y) (role : LeafRole) (d : ℕ) :
    DetVectorCommitment X Y Msg Y (Td Y d) (Pf Y d) (2 ^ d) where
  commit msg := OracleComp.liftComp (commitTree enc role d msg) (unifSpec + (X →ₒ Y))
  opening := opening d
  check rt ans pf := (pairs enc role d rt ans pf).elim (pure false) QueryLog.recheck

/-- The nonadaptive check of `UnsaltedMerkle.scheme`, with at most `d + 1` checks per opened
position. -/
@[expose]
def nonadaptiveCheck [DecidableEq X] [DecidableEq Y]
    (enc : QueryEncoding X LeafRole Unit Msg Y) (role : LeafRole) (d : ℕ) :
    (scheme (Msg := Msg) enc role d).toVectorCommitment.NonadaptiveCheck where
  log := pairs enc role d
  check_eq _ _ _ := rfl
  qVC q := q * (d + 1)
  qVC_mono _ _ h := Nat.mul_le_mul_right _ h
  length_le rt ans pf L h := length_pairs_le enc role rt ans pf L h

/-- **Perfect completeness** of the unsalted Merkle commitment against every fixed oracle
function (`DetVectorCommitment.PerfectlyComplete`). -/
theorem perfectlyComplete [DecidableEq X] [DecidableEq Y]
    (enc : QueryEncoding X LeafRole Unit Msg Y) (role : LeafRole) (d : ℕ) :
    (scheme (Msg := Msg) enc role d).PerfectlyComplete := by
  intro H msg Q z hz
  simp only [scheme, VectorCommitment.fixedOracleImpl] at hz
  rw [QueryImpl.simulateQ_add_liftComp_right (QueryImpl.id' unifSpec)
    ⟨fun x ↦ (pure (H x) : ProbComp Y)⟩ (commitTree enc role d msg),
    simulateQ_commitTree, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  obtain ⟨log, hlog, hG⟩ := (consistent_honestTree enc role d H msg Q).pairs_opening
  rw [PartialVec.dom_restrict] at hlog
  change evalWithAnswerFn _
    ((pairs enc role d _ _ (opening d Q _)).elim (pure false) QueryLog.recheck) = true
  rw [hlog, Option.elim_some, QueryLog.evalWithAnswerFn_recheck, List.all_eq_true]
  intro p hp
  simp [hG p hp]

/-- **Perfect completeness relative to every oracle distribution** for the unsalted Merkle
commitment. -/
theorem perfectlyComplete_toVectorCommitment [DecidableEq X] [DecidableEq Y]
    [MeasurableSpace (X → Y)] (enc : QueryEncoding X LeafRole Unit Msg Y) (role : LeafRole)
    (d : ℕ) (D : MeasureTheory.Measure (X → Y)) [MeasureTheory.IsProbabilityMeasure D] :
    (scheme (Msg := Msg) enc role d).toVectorCommitment.PerfectlyComplete D :=
  (perfectlyComplete enc role d).toVectorCommitment D

end Scheme

/-! ## Shared-table extraction and half-preimages -/

section Extract

/-- Collision-free partial oracle tables: every output has at most one preimage across all roles
and tree depths. -/
@[expose]
def collisionFree : Set (X → Option Y) :=
  {D | ∀ ⦃x₀ x₁ : X⦄ ⦃y : Y⦄, D x₀ = some y → D x₁ = some y → x₀ = x₁}

/-- The empty table is collision-free. -/
theorem empty_mem_collisionFree : (fun _ : X ↦ (none : Option Y)) ∈ collisionFree := by
  intro _ _ _ h
  cases h

/-- If a table passes `(rt, ans, pf)`, every entry of the log of an opened position is in `D`. -/
theorem leafLog_sub_of_checkOn [DecidableEq X] [DecidableEq Y]
    (enc : QueryEncoding X LeafRole Unit Msg Y) (role : LeafRole) {d : ℕ} {rt : Y}
    {ans : PartialVec (2 ^ d) Msg} {pf : Pf Y d} {D : X → Option Y}
    (h : checkOn enc role d D rt ans pf = true) :
    (∀ ι, (pf ι).isSome = (ans ι).isSome) ∧ ∀ ι a pp, ans ι = some a → pf ι = some pp →
      ∀ p ∈ leafLog enc role rt ι a pp, D p.1 = some p.2 := by
  change (pairs enc role d rt ans pf).elim false (QueryLog.agreesWith (.ofFn D)) = true at h
  unfold pairs at h
  split_ifs at h with hpf
  · rw [Option.elim_some, QueryLog.agreesWith_eq_true_iff] at h
    refine ⟨hpf, fun ι a pp ha hpp p hp ↦ h p ?_⟩
    rw [List.mem_dedup, List.mem_flatMap]
    exact ⟨ι, List.mem_finRange _, by rw [ha, hpp]; exact hp⟩
  · simp at h

/-- Child components of decoded supported internal-node entries. Because `enc.node ()` is shared
across all roles, `halfPreimages enc D` has cardinality at most `2 * |supp D|`, independent of the
number of leaf roles or trees. -/
@[expose]
noncomputable def halfPreimages (enc : QueryEncoding X LeafRole Unit Msg Y)
    (D : X → Option Y) : Set Y :=
  MerkleTreeExtractor.halfPreimages
    (RoleDecoder.ofInjective (enc.node ()) (enc.node_injective ())).decode D

/-- At most two half-preimages occur per supported oracle input. -/
theorem ncard_halfPreimages_le_of_finite [Finite X]
    (enc : QueryEncoding X LeafRole Unit Msg Y) (D : X → Option Y) :
    (halfPreimages enc D).ncard ≤ 2 * {x | D x ≠ none}.ncard :=
  MerkleTreeExtractor.ncard_halfPreimages_le _ D (Set.toFinite _)

variable [LinearOrder Y] [Fintype Y] [LinearOrder Msg] [Fintype Msg]

/-- Recover the payload at a reached leaf of an unsalted partial tree. -/
@[expose]
def extLeaf (enc : QueryEncoding X LeafRole Unit Msg Y) (role : LeafRole) (d : ℕ)
    (rt : Y) (D : X → Option Y) (i : Fin (2 ^ d)) : Option Msg :=
  recoverLeaf (leastPre (enc.leaf role) D)
    (treeWith (fun _ : Unit ↦ resolvePair (enc.node ()) D) (Skeleton.perfect d)
      (fun _ ↦ ()) rt) (SkeletonLeafIndex.perfectEquiv d i)

/-- Extract the partial message vector and typed partial tree from a root `rt` and table `D`. -/
@[expose]
def extract (enc : QueryEncoding X LeafRole Unit Msg Y) (role : LeafRole) (d : ℕ)
    (rt : Y) (D : X → Option Y) : PartialVec (2 ^ d) Msg × Td Y d :=
  (fun i ↦ extLeaf enc role d rt D i,
    treeWith (fun _ : Unit ↦ resolvePair (enc.node ()) D) (Skeleton.perfect d) (fun _ ↦ ()) rt)

/-- Extraction produces a consistent trapdoor on every table, including collisionful tables. -/
theorem consistent_extract (d : ℕ) (rt : Y) (D : X → Option Y) :
    Consistent (fun x y ↦ D x = some y) enc role rt
      (extract enc role d rt D).1 (extract enc role d rt D).2 := by
  refine ⟨treeWith_getRootValue _ _ _ _,
    partialTreeConsistent_treeWith _ _ _ (fun _ _ h ↦ resolvePair_spec h) _ _, ?_⟩
  intro i a ha
  obtain ⟨label, hl, hc⟩ := Option.bind_eq_some_iff.mp ha
  exact ⟨label, hl, leastPre_spec hc⟩

/-- Every extracted message verifies on its domain with its generated opening. -/
theorem extract_valid [DecidableEq X] (d : ℕ) (rt : Y) (D : X → Option Y) :
    checkOn enc role d D rt (extract enc role d rt D).1
      (opening d (extract enc role d rt D).1.dom (extract enc role d rt D).2) = true := by
  obtain ⟨log, hlog, hG⟩ := (consistent_extract enc role d rt D).pairs_opening
  change (pairs enc role d rt _ _).elim false (QueryLog.agreesWith (.ofFn D)) = true
  rw [hlog, Option.elim_some, QueryLog.agreesWith_eq_true_iff]
  exact hG

/-- A collision-free accepted check recovers the exact leaf message and labelled path. -/
theorem extract_path_of_checkOn {d : ℕ} {rt : Y} {D : X → Option Y} (hD : D ∈ collisionFree)
    {i : Fin (2 ^ d)} {a : Msg} {pp : PathProof Y d}
    (hchecks : ∀ q ∈ leafLog enc role rt i a pp, D q.1 = some q.2) :
    extLeaf enc role d rt D i = some a ∧
      readPath (extract enc role d rt D).2 (SkeletonLeafIndex.perfectEquiv d i) =
        some (pp.at _) := by
  obtain ⟨hp, label, hl, hleaf⟩ := readPath_treeWith_of_checks (enc.node ()) D
    (fun _ : Unit ↦ resolvePair (enc.node ()) D)
    (fun _ _ h ↦ resolvePair_eq_of_injective (enc.node_injective ()) hD h)
    (SkeletonLeafIndex.perfectEquiv d i) rt (pp.at _) (enc.leaf role a)
    (by simpa only [leafLog, List.mem_rotate] using hchecks)
  refine ⟨?_, hp⟩
  rw [extLeaf, recoverLeaf, hl, Option.bind_some]
  exact leastPre_eq_some hleaf fun b hb ↦ enc.leaf_injective role (hD hb hleaf)

/-- On any collision-free table, accepted checks are uniquely recovered by extraction. -/
theorem extract_binding [DecidableEq X] {d : ℕ} {rt : Y} {ans : PartialVec (2 ^ d) Msg}
    {pf : Pf Y d} {D : X → Option Y} (hD : D ∈ collisionFree)
    (h : checkOn enc role d D rt ans pf = true) :
    (extract enc role d rt D).1.Agrees ans ∧
      opening d ans.dom (extract enc role d rt D).2 = pf := by
  obtain ⟨hpf, hmem⟩ := leafLog_sub_of_checkOn enc role h
  have hpp : ∀ i a, ans i = some a → ∃ pp, pf i = some pp := fun i a ha ↦
    Option.isSome_iff_exists.mp (by rw [hpf, ha]; rfl)
  refine ⟨fun i a ha ↦ ?_, funext fun i ↦ ?_⟩
  · obtain ⟨pp, hp⟩ := hpp i a ha
    have hk := extract_path_of_checkOn enc role hD (hmem i a pp ha hp)
    simp [extract, hk.1]
  · cases ha : ans i with
    | none =>
        have hp : pf i = none := by simpa [ha] using hpf i
        simp [opening, PartialVec.mem_dom, ha, hp]
    | some a =>
        obtain ⟨pp, hp⟩ := hpp i a ha
        obtain ⟨hl, ht⟩ := extract_path_of_checkOn enc role hD (hmem i a pp ha hp)
        rw [hp]
        simp only [opening, PartialVec.mem_dom, ha, Option.isSome_some, ite_true]
        rw [ht]
        rfl

omit [LinearOrder Msg] [Fintype Msg] in
private theorem resolvePair_mem_halfPreimages {D : X → Option Y} {u : Y} {c : Y × Y}
    (h : resolvePair (enc.node ()) D u = some c) :
    c.1 ∈ halfPreimages enc D ∧ c.2 ∈ halfPreimages enc D := by
  have hd : D (enc.node () c) ≠ none := by simp [resolvePair_spec h]
  refine ⟨⟨enc.node () c, c, hd, ?_, Or.inl rfl⟩,
    ⟨enc.node () c, c, hd, ?_, Or.inr rfl⟩⟩ <;>
  exact RoleDecoder.decode_encode _ c

omit [LinearOrder Msg] [Fintype Msg] in
private theorem extractedLabel_mem (D : X → Option Y) (rt : Y) (d : ℕ)
    (i : SkeletonNodeIndex (Skeleton.perfect d)) {u : Y}
    (h : (treeWith (fun _ : Unit ↦ resolvePair (enc.node ()) D) (Skeleton.perfect d)
      (fun _ ↦ ()) rt).get i = some u) : u ∈ insert rt (halfPreimages enc D) :=
  treeWith_get_mem _ _
    (fun _ _ _ _ hc ↦ (resolvePair_mem_halfPreimages enc hc).imp
      (Set.mem_insert_of_mem rt) (Set.mem_insert_of_mem rt)) _ _ _ (Set.mem_insert _ _) i h

/-- Adding `x ↦ y` at an empty cell leaves extraction from `rt` unchanged whenever `y` avoids
`rt` and the half-preimages of `D`. -/
theorem extract_eq_of_not_mem [DecidableEq X] {D : X → Option Y} {x : X} {y : Y}
    {d : ℕ} {rt : Y} (hx : D x = none) (hy : y ∉ insert rt (halfPreimages enc D)) :
    extract enc role d rt (Function.update D x (some y)) = extract enc role d rt D := by
  have ht : treeWith (fun _ : Unit ↦ resolvePair (enc.node ()) (Function.update D x (some y)))
      (Skeleton.perfect d) (fun _ ↦ ()) rt =
      treeWith (fun _ : Unit ↦ resolvePair (enc.node ()) D) (Skeleton.perfect d)
        (fun _ ↦ ()) rt := by
    apply treeWith_eq_of_eqOn _ _ (insert rt (halfPreimages enc D))
    · intro address u hu c hc
      exact (resolvePair_mem_halfPreimages enc hc).imp
        (Set.mem_insert_of_mem rt) (Set.mem_insert_of_mem rt)
    · intro address u hu
      exact resolvePair_update (enc.node ()) hx (fun h ↦ hy (h ▸ hu))
    · exact Set.mem_insert _ _
  have hl : ∀ i, extLeaf enc role d rt (Function.update D x (some y)) i =
      extLeaf enc role d rt D i := by
    intro i
    rw [extLeaf, ht, extLeaf]
    unfold recoverLeaf
    exact Option.bind_congr fun u hu ↦
      leastPre_update hx (fun h ↦ hy (h ▸ extractedLabel_mem enc D rt d _ hu))
  simp only [extract, ht, hl]

end Extract

end UnsaltedMerkle
