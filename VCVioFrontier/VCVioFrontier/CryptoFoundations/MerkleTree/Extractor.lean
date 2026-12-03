/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Inductive

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Inductive
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sigma
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
public import PolyFunFrontier.Realizability.Adequacy.Derivation
public import ToMathlib.Data.IndexedBinaryTree.BinTree
public import VCVio.CryptoFoundations.MerkleTree.Extractor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import PolyFunFrontier.Realizability.Adequacy.Sigma

/-!
# The Merkle transcript extractor as one polynomial-time machine

`MerkleTreeExtractor.treeAt` reconstructs a partial Merkle tree from a claimed root, a log of
random-oracle queries and a skeleton whose internal vertices carry oracle keys. The children of a
vertex come from a logged query at its key that its label answers.
`MerkleTreeExtractor.treeAt_isPPTOn` states that one probabilistic polynomial-time machine computes
`treeAt`. The skeleton, its keys, the log and the root are all part of the input, so one machine
serves every tree shape and every assignment of keys.

The skeleton with its keys is encoded by `BinaryTree.encKeyedSkeleton` as the preorder stream of
its vertices (`BinaryTree.BinTree.preorder`), each vertex one framed token. Its length is the
total length of the tokens, whatever the depth. The output tree is encoded the same way by
`BinaryTree.encLabelledSkeleton`.

The machine scans the input stream once (`treeAtStep`). Its state is a stack of the labels of the
subtrees still to be visited and the output vertices visited so far. A leaf of the skeleton emits
a leaf with the label on top of the stack. An internal vertex emits a vertex with that label and
pushes the labels of its children, which `childLabels` reads from the log. The scan visits the
output tree in preorder (`foldl_treeAtStep`), and `treeAtScan_eq` identifies its result with
`treeAt`.

The certificate is a derivation from the realizability rules, with no machine built by hand.
`IsPolyRealizableWithSilent.foldlM_multiTapePolyTime` covers the scan. Its state stays polynomial
because every label is the root or a child label in the log, and the stack grows by at most one per
step. `IsPolyRealizableWithSilent.mapResult` reads the tree off the visited vertices, and
`IsPolyRealizableWithSilent.isPPTOn` gives the machine. The program makes no calls, so it runs
against the interface with no requests.
-/

public section

namespace BinaryTree

open Turing.MultiTapeTM

/-- A tree with leaf and internal values as the preorder stream of its vertices: each vertex is one
framed token, its tag followed by its value. -/
enc_inductive encBinTree (L : Type) (N : Type) (eL : L ↪ List Bool) (eN : N ↪ List Bool) :
    BinTree L N where
  | leaf : eL
  | node : eN, _, _

/-- The token stream of `encBinTree` is the preorder of the tree. -/
theorem encBinTree_tokens_eq_preorder (L N : Type) (eL : L ↪ List Bool) (eN : N ↪ List Bool) :
    encBinTree_tokens L N eL eN = BinTree.preorder := by
  funext t
  induction t with
  | leaf => rfl
  | node value left right ihl ihr =>
    simp only [encBinTree_tokens, BinTree.preorder_node, ← ihl, ← ihr, List.append_nil]

/-- A skeleton with a value at every internal vertex, as the stream of its vertices in preorder. -/
@[expose] def encKeyedSkeleton {A : Type} (eA : A ↪ List Bool) :
    (Σ s, SkeletonInternalIndex s → A) ↪ List Bool :=
  encOfEquiv (SkeletonInternalIndex.sigmaFunEquivBinTree A) (encBinTree Unit A encUnit eA)

/-- A skeleton with a value at every vertex, as the stream of its vertices in preorder. -/
@[expose] def encLabelledSkeleton {V : Type} (eV : V ↪ List Bool) :
    (Σ s, FullData V s) ↪ List Bool :=
  encOfEquiv (FullData.sigmaEquivBinTree V) (encBinTree V V eV eV)

end BinaryTree

namespace MerkleTreeExtractor

open BinaryTree Turing.MultiTapeTM

variable {Query Address Y : Type}

/-- A query log as the framed list of its entries, each the framed query followed by its answer. -/
@[expose] def encQueryLog (eQ : Query ↪ List Bool) (eY : Y ↪ List Bool) :
    QueryLog Query Y ↪ List Bool :=
  encList (encSigma eQ fun _ => eY)

/-- The input of the extractor: the skeleton with the oracle key of each internal vertex, the query
log and the claimed root. -/
abbrev ExtractorInput (Query Address Y : Type) :=
  (Σ s, SkeletonInternalIndex s → Address) × QueryLog Query Y × Y

/-- The input of the extractor: the keyed skeleton, then the log, then the root. -/
@[expose] def encExtractorInput (eQ : Query ↪ List Bool) (eA : Address ↪ List Bool)
    (eY : Y ↪ List Bool) : ExtractorInput Query Address Y ↪ List Bool :=
  encPair (encKeyedSkeleton eA) (encPair (encQueryLog eQ eY) eY)

/-- The state of the scan: the labels of the subtrees still to be visited, the next one first, and
the output vertices visited so far, the last one first. -/
abbrev ScanState (Y : Type) := List (Option Y) × List (Option Y ⊕ Option Y)

section Scan

variable [DecidableEq Address] [DecidableEq Y]

/-- The labels of the children of a vertex at `address` with label `label`: those of the first
logged query at that address answered by the label, or unknown when the label is unknown or no
such query is logged. -/
@[expose] def childLabels (view : QueryView Query Address Y) (log : QueryLog Query Y)
    (address : Address) (label : Option Y) : Option Y × Option Y :=
  match label.bind (children view log address) with
  | none => (none, none)
  | some (left, right) => (some left, some right)

/-- One vertex of the scan. A leaf of the skeleton emits a leaf with the label on top of the stack.
An internal vertex emits a vertex with that label and replaces it by the labels of its children. -/
@[expose] def treeAtStep (view : QueryView Query Address Y) (log : QueryLog Query Y)
    (state : ScanState Y) : Unit ⊕ Address → ScanState Y
  | .inl () => (state.1.tail, .inl (state.1.headD none) :: state.2)
  | .inr address =>
    let next := childLabels view log address (state.1.headD none)
    (next.1 :: next.2 :: state.1.tail, .inr (state.1.headD none) :: state.2)

/-- The partial tree under a vertex: reconstructed from the log when its label is known, and
unknown everywhere when it is not. -/
@[expose] def subtreeAt (view : QueryView Query Address Y) (log : QueryLog Query Y) (s : Skeleton)
    (addressKey : SkeletonInternalIndex s → Address) : Option Y → FullData (Option Y) s
  | some root => treeAt view s addressKey log root
  | none => populateDown s (fun _ => (none, none)) none

/-- Scanning the vertices of a keyed subtree with its label on top of the stack emits the vertices
of the partial tree under it in preorder and removes the label. -/
theorem foldl_treeAtStep (view : QueryView Query Address Y) (log : QueryLog Query Y)
    (s : Skeleton) (addressKey : SkeletonInternalIndex s → Address) (label : Option Y)
    (stack : List (Option Y)) (out : List (Option Y ⊕ Option Y))
    (rest : List (Unit ⊕ Address)) :
    ((SkeletonInternalIndex.sigmaFunEquivBinTree Address ⟨s, addressKey⟩).preorder ++
        rest).foldl (treeAtStep view log) (label :: stack, out) =
      rest.foldl (treeAtStep view log)
        (stack, (subtreeAt view log s addressKey label).toBinTree.preorder.reverse ++ out) := by
  induction s generalizing label stack out rest with
  | leaf =>
    cases label <;> rfl
  | internal left right ihl ihr =>
    rw [SkeletonInternalIndex.sigmaFunEquivBinTree_internal, BinTree.preorder_node,
      List.cons_append, List.foldl_cons, List.append_assoc]
    simp only [treeAtStep, List.headD_cons, List.tail_cons]
    rw [ihl, ihr]
    congr 2
    rcases label with _ | root
    · simp [childLabels, subtreeAt, populateDown_internal_def]
    · simp only [childLabels, Option.bind_some, subtreeAt, treeAt, treeWith]
      rcases children view log (addressKey .ofInternal) root with _ | ⟨leftRoot, rightRoot⟩
      · simp
      · simp

/-- The scan from the claimed root ends with an empty stack, having emitted the vertices of
`treeAt` in preorder. -/
theorem treeAtScan_eq (view : QueryView Query Address Y) (s : Skeleton)
    (addressKey : SkeletonInternalIndex s → Address) (log : QueryLog Query Y) (root : Y) :
    (SkeletonInternalIndex.sigmaFunEquivBinTree Address ⟨s, addressKey⟩).preorder.foldl
        (treeAtStep view log) ([some root], []) =
      ([], (treeAt view s addressKey log root).toBinTree.preorder.reverse) := by
  simpa [subtreeAt] using foldl_treeAtStep view log s addressKey (some root) [] [] []

end Scan

/-! ## The certificate -/

section Certificate

open PFunctor PFunctor.DynSystem.DynComputation Cslib Cslib.Probability

/-- The scan state: the stack of labels, then the output vertices. -/
private abbrev encScanState (eY : Y ↪ List Bool) : ScanState Y ↪ List Bool :=
  encPair (encList (encOption eY)) (encList (encSum (encOption eY) (encOption eY)))

/-- The tokens of the keyed skeleton: a leaf, or an internal vertex with its key. -/
private abbrev encToken (eA : Address ↪ List Bool) : Unit ⊕ Address ↪ List Bool :=
  encSum encUnit eA

variable {eQ : Query ↪ List Bool} {eA : Address ↪ List Bool} {eY : Y ↪ List Bool}

/-- The vertex stream of the keyed skeleton is read off the input in polynomial time. -/
private theorem computableInPolyTime_preorder :
    ComputableInPolyTime
      (fun x : ExtractorInput Query Address Y =>
        (SkeletonInternalIndex.sigmaFunEquivBinTree Address x.1).preorder)
      (encExtractorInput eQ eA eY) (encList (encToken eA)) := by
  have htokens := (encBinTree_tokens_deg Unit Address encUnit eA).computableInPolyTime
  rw [encBinTree_tokens_eq_preorder] at htokens
  exact (htokens.comp (ComputableInPolyTime.of_eq
    (f := SkeletonInternalIndex.sigmaFunEquivBinTree Address) fun _ => rfl)).comp
      (ComputableInPolyTime.fst _ _)

/-- The output tree, read off the vertices visited by the scan; a stream that is not a tree reads
as an unknown leaf. -/
private def readTree (eY : Y ↪ List Bool) (state : ScanState Y) : Σ s, FullData (Option Y) s :=
  (FullData.sigmaEquivBinTree (Option Y)).symm
    ((encBinTree_decodeTokens (Option Y) (Option Y) (encOption eY) (encOption eY)
      state.2.reverse).getD (.leaf none))

/-- Reading the tree off the visited vertices runs in polynomial time. -/
private theorem computableInPolyTime_readTree :
    ComputableInPolyTime (readTree eY) (encScanState eY) (encLabelledSkeleton (encOption eY)) :=
  (ComputableInPolyTime.of_eq (f := (FullData.sigmaEquivBinTree (Option Y)).symm) fun t => by
    simp [encLabelledSkeleton]).comp
    (ComputableInPolyTime.optionGetDWithInput
      ((encBinTree_decodeTokens_polyTime (Option Y) (Option Y) (encOption eY) (encOption eY)).comp
        ((ComputableInPolyTime.listReverse _).comp (ComputableInPolyTime.snd _ _)))
      (.const _))

/-! ### The size of the scan state -/

/-- A label of the scan is unknown, the claimed root, or a child label of a logged query. -/
private def LabelFrom (view : QueryView Query Address Y) (x : ExtractorInput Query Address Y)
    (label : Option Y) : Prop :=
  ∀ y ∈ label, y = x.2.2 ∨ ∃ e ∈ x.2.1, y = (view.input e.1).1 ∨ y = (view.input e.1).2

/-- The invariant of the scan: its labels come from the input, and the stack and the visited
vertices grow by at most three per vertex scanned. -/
private def ScanInvariant (view : QueryView Query Address Y) (x : ExtractorInput Query Address Y)
    (state : ScanState Y) (rest : List (Unit ⊕ Address)) : Prop :=
  (∀ label ∈ state.1, LabelFrom view x label) ∧
    (∀ vertex ∈ state.2, LabelFrom view x (vertex.elim id id)) ∧
      state.1.length + state.2.length + 3 * rest.length ≤
        3 * (SkeletonInternalIndex.sigmaFunEquivBinTree Address x.1).preorder.length + 1

private theorem labelFrom_headD {view : QueryView Query Address Y}
    {x : ExtractorInput Query Address Y} {stack : List (Option Y)}
    (h : ∀ label ∈ stack, LabelFrom view x label) : LabelFrom view x (stack.headD none) := by
  cases stack with
  | nil => intro y hy; cases hy
  | cons label stack => exact h label (List.mem_cons_self ..)

/-- An entry of the log is at most as long as the input. -/
private theorem length_query_le {x : ExtractorInput Query Address Y} {e : (_ : Query) × Y}
    (he : e ∈ x.2.1) : (eQ e.1).length ≤ (encExtractorInput eQ eA eY x).length :=
  ((length_le_encSigma_fst eQ (fun _ => eY) e).trans
    (SizedListEncoding.length_elem_le (encA := encSigma eQ fun _ => eY) (encL := encList _)
      x.2.1 e he)).trans
    ((length_le_encPair_left (encQueryLog eQ eY) eY x.2).trans
      (length_le_encPair_right (encKeyedSkeleton eA) _ x))

/-- The vertex stream has at most as many vertices as the input has bits. -/
private theorem length_preorder_le (x : ExtractorInput Query Address Y) :
    (SkeletonInternalIndex.sigmaFunEquivBinTree Address x.1).preorder.length ≤
      (encExtractorInput eQ eA eY x).length := by
  refine le_trans ?_ (length_le_encPair_left (encKeyedSkeleton eA) _ x)
  rw [← encBinTree_tokens_eq_preorder Unit Address encUnit eA]
  exact SizedListEncoding.length_le (encA := encToken eA) (encL := encList _) _

/-! ### The derivation -/

/-- The interface with no requests, for a program that makes no calls: the indexed sum over no
kinds. -/
-- Generic: belongs in PolyFunFrontier, beside `SigmaAccess.of_isPPTOn`, as the access of a
-- program with no calls.
private abbrev NoRequest : PFunctor.{0, 0} := PFunctor.sigma fun _ : Empty => monomial Empty Empty

/-- The extractor's input, the scan state, and the requests and answered requests of the interface
with no requests. -/
private noncomputable abbrev scanBoundary (eQ : Query ↪ List Bool) (eA : Address ↪ List Bool)
    (eY : Y ↪ List Bool) :
    Boundary StepClass.multiTapePolyTime NoRequest (ExtractorInput Query Address Y) (ScanState Y) :=
  ⟨encExtractorInput eQ eA eY, encScanState eY, encSigma (encFinite Empty) fun t => t.elim,
    encSigmaIdx (encSigma (encFinite Empty) fun t => t.elim) fun t => t.elim⟩

variable [DecidableEq Address] [DecidableEq Y]

private theorem children_eq_map (view : QueryView Query Address Y) (log : QueryLog Query Y)
    (address : Address) (root : Y) : children view log address root =
      (log.find? fun e => view.address e.1 == address && e.2 == root).map
        fun e => view.input e.1 := by
  unfold children
  cases log.find? fun e => view.address e.1 == address && e.2 == root <;> rfl

private theorem childLabels_eq_elim (view : QueryView Query Address Y) (log : QueryLog Query Y)
    (address : Address) (label : Option Y) : childLabels view log address label =
      (label.bind (children view log address)).elim (none, none)
        fun c => (some c.1, some c.2) := by
  unfold childLabels
  rcases label.bind (children view log address) with _ | ⟨l, r⟩ <;> rfl

private theorem treeAtStep_eq_elim (view : QueryView Query Address Y) (log : QueryLog Query Y)
    (state : ScanState Y) (token : Unit ⊕ Address) : treeAtStep view log state token =
      token.elim (fun _ => (state.1.tail, .inl (state.1.headD none) :: state.2)) fun address =>
        ((childLabels view log address (state.1.headD none)).1 ::
          (childLabels view log address (state.1.headD none)).2 :: state.1.tail,
          .inr (state.1.headD none) :: state.2) := by
  rcases token with ⟨⟩ | _ <;> rfl

/-- The labels of the children are read from the log in polynomial time. -/
private theorem computableInPolyTime_childLabels (view : QueryView Query Address Y)
    (haddress : ComputableInPolyTime view.address eQ eA)
    (hinput : ComputableInPolyTime view.input eQ (encPair eY eY)) :
    ComputableInPolyTime (fun p : (Address × Option Y) × QueryLog Query Y =>
      childLabels view p.2 p.1.1 p.1.2)
      (encPair (encPair eA (encOption eY)) (encQueryLog eQ eY))
      (encPair (encOption eY) (encOption eY)) := by
  -- Generic: cslib-frontier reads the index of a dependent pair (`sigmaFst`) but has no rule for
  -- the second component under a constant family; it belongs beside `sigmaView` there.
  have hsnd : ComputableInPolyTime (fun e : (_ : Query) × Y => e.2)
      (encSigma eQ fun _ => eY) eY :=
    (ComputableInPolyTime.snd eQ eY).comp
      (ComputableInPolyTime.of_eq (f := fun e : (_ : Query) × Y => (e.1, e.2)) fun _ => rfl)
  have hchildren : ComputableInPolyTime
      (fun q : ((Address × Option Y) × QueryLog Query Y) × Y => children view q.1.2 q.1.1.1 q.2)
      (encPair (encPair (encPair eA (encOption eY)) (encQueryLog eQ eY)) eY)
      (encOption (encPair eY eY)) := by
    simp only [children_eq_map]
    unfold encQueryLog
    fun_prop
  have hbind : ComputableInPolyTime (fun p : (Address × Option Y) × QueryLog Query Y =>
      p.1.2.bind (children view p.2 p.1.1))
      (encPair (encPair eA (encOption eY)) (encQueryLog eQ eY)) (encOption (encPair eY eY)) := by
    refine (ComputableInPolyTime.optionElimWithInput (value := fun p => p.1.2)
      (fallback := fun _ => none) (body := fun p r => children view p.2 p.1.1 r) (by fun_prop)
      (.const none) hchildren).of_enc_eq fun p => ?_
    cases p.1.2 <;> rfl
  exact (ComputableInPolyTime.optionElimWithInput
    (value := fun p => p.1.2.bind (children view p.2 p.1.1)) (fallback := fun _ => (none, none))
    (body := fun _ c => (some c.1, some c.2)) hbind (.const _) (by fun_prop)).of_enc_eq
      fun p => by rw [childLabels_eq_elim]

/-- One step of the scan runs in polynomial time, reading the log from the input. -/
private theorem computableInPolyTime_treeAtStep (view : QueryView Query Address Y)
    (haddress : ComputableInPolyTime view.address eQ eA)
    (hinput : ComputableInPolyTime view.input eQ (encPair eY eY)) :
    ComputableInPolyTime
      (fun p : ExtractorInput Query Address Y × ScanState Y × (Unit ⊕ Address) =>
        treeAtStep view p.1.2.1 p.2.1 p.2.2)
      (encPair (encExtractorInput eQ eA eY) (encPair (encScanState eY) (encToken eA)))
      (encScanState eY) := by
  have hlabels := computableInPolyTime_childLabels view haddress hinput
  unfold encExtractorInput
  have harg : ComputableInPolyTime
      (fun r : (ExtractorInput Query Address Y × ScanState Y × (Unit ⊕ Address)) × Address =>
        ((r.2, r.1.2.1.1.headD none), r.1.1.2.1))
      (encPair (encPair (encPair (encKeyedSkeleton eA) (encPair (encQueryLog eQ eY) eY))
        (encPair (encScanState eY) (encToken eA))) eA)
      (encPair (encPair eA (encOption eY)) (encQueryLog eQ eY)) := by
    fun_prop
  have hnext : ComputableInPolyTime
      (fun r : (ExtractorInput Query Address Y × ScanState Y × (Unit ⊕ Address)) × Address =>
        childLabels view r.1.1.2.1 r.2 (r.1.2.1.1.headD none))
      (encPair (encPair (encPair (encKeyedSkeleton eA) (encPair (encQueryLog eQ eY) eY))
        (encPair (encScanState eY) (encToken eA))) eA)
      (encPair (encOption eY) (encOption eY)) :=
    hlabels.comp harg
  simp only [treeAtStep_eq_elim]
  refine ComputableInPolyTime.sumElimWithInput (by fun_prop) ?_ ?_
  · fun_prop
  · have htail : ComputableInPolyTime
        (fun r : (ExtractorInput Query Address Y × ScanState Y × (Unit ⊕ Address)) × Address =>
          r.1.2.1.1.tail)
        (encPair (encPair (encPair (encKeyedSkeleton eA) (encPair (encQueryLog eQ eY) eY))
          (encPair (encScanState eY) (encToken eA))) eA) (encList (encOption eY)) := by
      fun_prop
    exact ((ComputableInPolyTime.cons _).comp (hnext.fst'.prod ((ComputableInPolyTime.cons _).comp
      (hnext.snd'.prod htail)))).prod (by fun_prop)

/-- The scan from the claimed root reads back as `treeAt`. -/
private theorem readTree_foldl_treeAtStep (view : QueryView Query Address Y) (s : Skeleton)
    (addressKey : SkeletonInternalIndex s → Address) (log : QueryLog Query Y) (root : Y) :
    readTree eY
        ((SkeletonInternalIndex.sigmaFunEquivBinTree Address ⟨s, addressKey⟩).preorder.foldl
          (treeAtStep view log) ([some root], [])) =
      ⟨s, treeAt view s addressKey log root⟩ := by
  rw [treeAtScan_eq, readTree, List.reverse_reverse, ← encBinTree_tokens_eq_preorder (Option Y)
    (Option Y) (encOption eY) (encOption eY), encBinTree_decodeTokens_tokens, Option.getD_some]
  exact (FullData.sigmaEquivBinTree (Option Y)).symm_apply_apply ⟨s, _⟩

private theorem labelFrom_childLabels {view : QueryView Query Address Y}
    {x : ExtractorInput Query Address Y} (address : Address) (label : Option Y) :
    LabelFrom view x (childLabels view x.2.1 address label).1 ∧
      LabelFrom view x (childLabels view x.2.1 address label).2 := by
  rw [childLabels_eq_elim]
  rcases hbind : label.bind (children view x.2.1 address) with _ | ⟨l, r⟩
  · exact ⟨fun _ hy => by simp at hy, fun _ hy => by simp at hy⟩
  · obtain ⟨root, -, hroot⟩ := Option.bind_eq_some_iff.mp hbind
    rw [children_eq_map, Option.map_eq_some_iff] at hroot
    obtain ⟨e, he, hinput⟩ := hroot
    have hmem := List.mem_of_find?_eq_some he
    refine ⟨fun y hy => .inr ⟨e, hmem, .inl ?_⟩, fun y hy => .inr ⟨e, hmem, .inr ?_⟩⟩
    · rw [hinput]; exact (Option.mem_some_iff.mp hy).symm
    · rw [hinput]; exact (Option.mem_some_iff.mp hy).symm

private theorem scanInvariant_step (view : QueryView Query Address Y)
    (x : ExtractorInput Query Address Y) (state : ScanState Y) (head : Unit ⊕ Address)
    (tail : List (Unit ⊕ Address)) (h : ScanInvariant view x state (head :: tail)) :
    ScanInvariant view x (treeAtStep view x.2.1 state head) tail := by
  obtain ⟨hstack, hout, hlength⟩ := h
  have hhead := labelFrom_headD hstack
  have htail : ∀ label ∈ state.1.tail, LabelFrom view x label :=
    fun label hl => hstack label (List.mem_of_mem_tail hl)
  have hlen : state.1.tail.length ≤ state.1.length := by rw [List.length_tail]; omega
  simp only [List.length_cons] at hlength
  rcases head with ⟨⟩ | address
  · refine ⟨htail, ?_, ?_⟩
    · simp only [treeAtStep, List.mem_cons, forall_eq_or_imp]
      exact ⟨hhead, hout⟩
    · simp only [treeAtStep, List.length_cons]
      omega
  · obtain ⟨hl, hr⟩ :=
      labelFrom_childLabels (view := view) (x := x) address (state.1.headD none)
    refine ⟨?_, ?_, ?_⟩
    · simp only [treeAtStep, List.mem_cons, forall_eq_or_imp]
      exact ⟨hl, hr, htail⟩
    · simp only [treeAtStep, List.mem_cons, forall_eq_or_imp]
      exact ⟨hhead, hout⟩
    · simp only [treeAtStep, List.length_cons]
      omega

/-- **The transcript extractor is one PPT machine.** When the address and the children of a query
are read in polynomial time, one probabilistic polynomial-time machine maps the encoded skeleton
with the oracle key of each internal vertex, the query log and the claimed root to the encoded
partial tree that `treeAt` reconstructs. The skeleton and its keys are part of the input, so the
same machine serves every tree shape and every assignment of keys. -/
theorem treeAt_isPPTOn (view : QueryView Query Address Y)
    (haddress : ComputableInPolyTime view.address eQ eA)
    (hinput : ComputableInPolyTime view.input eQ (encPair eY eY)) :
    IsPPTOn (encExtractorInput eQ eA eY) (encLabelledSkeleton (encOption eY))
      fun x => pure ⟨x.1.1, treeAt view x.1.1 x.1.2 x.2.1 x.2.2⟩ := by
  have access := SigmaAccess.of_isPPTOn (Kind := Empty) (Payload := fun _ => Empty)
    (Answer := fun _ => Empty) (encFinite Empty) (encPayload := fun t => t.elim)
    (encAnswer := fun t => t.elim) (procedure := fun t => t.elim) fun t => t.elim
  let allows : ∀ position, NoRequest.B position → Prop := fun position answer =>
    answer ∈ (ProbComp.eval ((Handler.sigma fun t : Empty => t.elim) position)).support
  -- The labels of the log are polynomial in the queries that carry them.
  obtain ⟨c, d, hchild⟩ := StepClass.Hom.isPolyBounded_size
    (C := StepClass.multiTapePolyTime) hinput
  let size (x : ExtractorInput Query Address Y) : ℕ := (encExtractorInput eQ eA eY x).length
  let labelBound (x : ExtractorInput Query Address Y) : ℕ := 1 + size x + c * (size x + 1) ^ d
  have hlabel (x : ExtractorInput Query Address Y) (label : Option Y)
      (h : LabelFrom view x label) : (encOption eY label).length ≤ labelBound x := by
    rcases label with _ | y
    · simp [labelBound, encOption]
    · rw [encOption_some, List.length_cons]
      rcases h y rfl with rfl | ⟨e, he, hy | hy⟩
      · have : (eY x.2.2).length ≤ size x := (length_le_encPair_right (encQueryLog eQ eY) eY
          x.2).trans (length_le_encPair_right (encKeyedSkeleton eA) _ x)
        simp only [labelBound]
        omega
      all_goals
        have hpair := hchild e.1
        change (encPair eY eY (view.input e.1)).length ≤ c * ((eQ e.1).length + 1) ^ d at hpair
        have hq := length_query_le (eQ := eQ) (eA := eA) (eY := eY) he
        have hmono : c * ((eQ e.1).length + 1) ^ d ≤ c * (size x + 1) ^ d :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by simp only [size]; omega) d)
      · have := length_le_encPair_left eY eY (view.input e.1)
        rw [← hy] at this
        simp only [labelBound]
        omega
      · have := length_le_encPair_right eY eY (view.input e.1)
        rw [← hy] at this
        simp only [labelBound]
        omega
  have hstep : IsPolyRealizableWithSilent StepClass.multiTapePolyTime
      (((scanBoundary eQ eA eY).withInput (encPair (scanBoundary eQ eA eY).input
        (encPair (scanBoundary eQ eA eY).out (encToken eA)))).withSilent) allows
      fun x => pure (treeAtStep view x.1.2.1 x.2.1 x.2.2) :=
    isPolyRealizableWithSilent_ofFn (computableInPolyTime_treeAtStep view haddress hinput)
  have hinit : ComputableInPolyTime (fun x : ExtractorInput Query Address Y => ([some x.2.2], []))
      (encExtractorInput eQ eA eY) (encScanState eY) := by
    unfold encExtractorInput
    fun_prop
  have hscan : IsPolyRealizableWithSilent StepClass.multiTapePolyTime
      (scanBoundary eQ eA eY).withSilent allows
      fun x => (SkeletonInternalIndex.sigmaFunEquivBinTree Address x.1).preorder.foldlM
        (fun state token => pure (treeAtStep view x.2.1 state token)) ([some x.2.2], []) := by
    refine IsPolyRealizableWithSilent.foldlM_multiTapePolyTime (bd := scanBoundary eQ eA eY)
      access.position (elemEnc := encToken eA)
      (step := fun x state token => pure (treeAtStep view x.2.1 state token))
      hstep hinit computableInPolyTime_preorder (ScanInvariant view)
      (fun x => ⟨fun label hl y hy => by
          obtain rfl := List.mem_singleton.mp hl
          exact .inl (Option.mem_some_iff.mp hy).symm,
        by simp, by simp only [List.length_singleton, List.length_nil]; omega⟩)
      (fun x state head tail _ h => by
        rw [FreeM.wpFold_pure]
        exact scanInvariant_step view x state head tail h) ?_
    refine ⟨fun x => (3 * size x + 6 * labelBound x + 6) ^ 2, ?_, fun x state rest _ h => ?_⟩
    · have hsize : StepClass.IsPolyBounded (scanBoundary eQ eA eY).input size :=
        StepClass.isPolyBounded_size _
      have hbound : StepClass.IsPolyBounded (scanBoundary eQ eA eY).input labelBound :=
        ((StepClass.isPolyBounded_const _ 1).add hsize).add (hsize.mul_succ_pow c d)
      refine (((hsize.mul_succ_pow 3 1).add ((hbound.mul_succ_pow 6 1).add
        (StepClass.isPolyBounded_const _ 6))).mul_succ_pow 1 2).mono fun x => ?_
      simp only [pow_one, one_mul]
      exact Nat.pow_le_pow_left (by omega) 2
    · obtain ⟨hstack, hout, hlength⟩ := h
      have hT := length_preorder_le (eQ := eQ) (eA := eA) (eY := eY) x
      have hs := length_encList_le (encOption eY) state.1 fun label hl =>
        hlabel x label (hstack label hl)
      have ho := length_encList_le (encSum (encOption eY) (encOption eY)) state.2
        (b := labelBound x + 1) fun vertex hv => by
          rw [length_encSum]
          rcases vertex with label | label
          · exact Nat.add_le_add_right (hlabel x label (hout _ hv)) 1
          · exact Nat.add_le_add_right (hlabel x label (hout _ hv)) 1
      change (encScanState eY state).length ≤ _
      rw [length_encPair]
      simp only [size] at hT ⊢
      nlinarith
  refine (IsPolyRealizableWithSilent.isPPTOn
    (bd := (scanBoundary eQ eA eY).withOut (encLabelledSkeleton (encOption eY))) _ access.isPPTOn
    (hscan.mapResult computableInPolyTime_readTree)).congr fun x => ?_
  obtain ⟨⟨s, addressKey⟩, log, root⟩ := x
  simp only [List.foldlM_pure, map_pure, PFunctor.FreeM.liftM_pure]
  exact congrArg _ (congrArg pure (readTree_foldl_treeAtStep view s addressKey log root))

end Certificate

end MerkleTreeExtractor
