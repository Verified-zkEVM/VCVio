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
public import VCVio.CryptoFoundations.MerkleTree.ExtractorCost
public import VCVio.CryptoFoundations.MerkleTree.Extractability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import PolyFunFrontier.Realizability.Adequacy.Sigma
import VCVioFrontier.OracleComp.Realization

/-!
# The Merkle transcript extractor as one polynomial-time machine

`MerkleTreeExtractor.treeAt` reconstructs a partial Merkle tree from a claimed root, a log of
random-oracle queries and a skeleton whose internal vertices carry oracle keys. The children of a
vertex come from a logged query at its key that its label answers. `treeAtProg` is the same
extractor as a program whose requests are its steps: an inspection of one logged entry and the build
of one output vertex.

`MerkleTreeExtractor.treeAtProg_isPPTOn` states that `treeAtProg`, simulated by any implementation
that answers each kind of step in strict PPT, is computed by one probabilistic polynomial-time
machine. It needs the address and the children of a query to be read in polynomial time.
`MerkleTreeExtractor.treeAt_isPPTOn` is its instance at the implementation that answers inspections
by the actual comparisons, under which the program returns `treeAt`; it needs the same condition.
The skeleton, its keys, the log and the root are all part of the input, so one machine serves every
tree shape and every assignment of keys.
`MerkleTreeExtractor.treeAtProg_erasure_runningTime_and_isPPTOn` states the erasure, the charge
bound and the machine for the same program together.

The skeleton with its keys is encoded by `BinaryTree.encKeyedSkeleton` as the preorder stream of
its vertices (`BinaryTree.BinTree.preorder`), each vertex one framed token. Its length is the
total length of the tokens, whatever the depth. The output tree is encoded the same way by
`BinaryTree.encLabelledSkeleton`.

The machine scans the input stream once, one vertex per step (`treeAtStepProg`). Its state is a
stack of the labels of the subtrees still to be visited and the output vertices visited so far.
Each step builds its vertex. A leaf of the skeleton emits a leaf with the label on top of the stack.
An internal vertex emits a vertex with that label and pushes the labels of its children
(`pushChildren`). When its label is known, it searches the log for them, with at most one
inspection per entry, stopping at the first match. The scan makes the requests of `treeAtProg` in
the same order and emits the output tree in preorder (`foldlM_treeAtStepProg_eq`).

The certificate is a derivation from the realizability rules on every input, with no machine
built by hand. A presentation of the interface by its two kinds of request carries the certificates
of the implementation to the calls (`SigmaAccess.of_isPPTOn`, `SigmaAccess.of_equiv`). Each request
is `isPolyRealizableWithSilentOn_handledCall`, the search of the log is
`IsPolyRealizableWithSilentOn.findSomeM?_multiTapePolyTime`, the choice between searching and not
is `IsPolyRealizableWithSilentOn.branch`, and the scan is
`IsPolyRealizableWithSilentOn.foldlM_multiTapePolyTime`. The scan state stays polynomial because
every label is the root or a child label in the log, whatever the inspections answer, and the stack
grows by at most one per step. `IsPolyRealizableWithSilentOn.mapResult` reads the tree off the
visited vertices.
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
  encProd (encKeyedSkeleton eA) (encProd (encQueryLog eQ eY) eY)

/-- The state of the scan: the labels of the subtrees still to be visited, the next one first, and
the output vertices visited so far, the last one first. -/
abbrev ScanState (Y : Type) := List (Option Y) × List (Option Y ⊕ Option Y)

/-! ## The scan -/

section Scan

/-- The state after an internal vertex: its label emitted, and in its place on the stack the labels
of its children, read from the logged query found for it, or unknown when none was found. -/
@[expose] def pushChildren (found : Option (Y × Y)) (state : ScanState Y) : ScanState Y :=
  (found.map Prod.fst :: found.map Prod.snd :: state.1.tail, .inr (state.1.headD none) :: state.2)

/-- One vertex of the scan, as a program over the steps of the extractor. It builds the vertex. A
leaf of the skeleton emits a leaf with the label on top of the stack. An internal vertex emits a
vertex with that label and replaces it by the labels of its children, which it searches the log for
with `childrenProg` when the label is known. -/
@[expose] def treeAtStepProg (view : QueryView Query Address Y) (log : QueryLog Query Y)
    (state : ScanState Y) : Unit ⊕ Address → OracleComp (treeAtSpec Address Y) (ScanState Y)
  | .inl () => do
    let _ ← (treeAtSpec Address Y).query .node
    pure (state.1.tail, .inl (state.1.headD none) :: state.2)
  | .inr address => do
    let _ ← (treeAtSpec Address Y).query .node
    let found ← (state.1.headD none).elim (pure none) (childrenProg view log address)
    pure (pushChildren found state)

/-- The partial tree under a vertex as a program: `treeAtProg` when its label is known, and
`unknownTreeProg` when it is not. -/
private def subtreeProg (view : QueryView Query Address Y) (log : QueryLog Query Y)
    (s : Skeleton) (addressKey : SkeletonInternalIndex s → Address) :
    Option Y → OracleComp (treeAtSpec Address Y) (FullData (Option Y) s)
  | some root => treeAtProg view s addressKey log root
  | none => unknownTreeProg s

/-- Scanning the vertices of a keyed subtree with its label on top of the stack makes the requests
of the partial tree under it in the same order, then emits its vertices in preorder and removes the
label. -/
private theorem foldlM_treeAtStepProg (view : QueryView Query Address Y) (log : QueryLog Query Y)
    (s : Skeleton) (addressKey : SkeletonInternalIndex s → Address) (label : Option Y)
    (stack : List (Option Y)) (out : List (Option Y ⊕ Option Y))
    (rest : List (Unit ⊕ Address)) :
    List.foldlM (treeAtStepProg view log) (label :: stack, out)
        ((SkeletonInternalIndex.sigmaFunEquivBinTree Address ⟨s, addressKey⟩).preorder ++
          rest) =
      subtreeProg view log s addressKey label >>= fun tree =>
        rest.foldlM (treeAtStepProg view log) (stack, tree.toBinTree.preorder.reverse ++ out) := by
  induction s generalizing label stack out rest with
  | leaf =>
    cases label <;>
      simp [subtreeProg, treeAtProg, treeWithProg, unknownTreeProg, treeAtStepProg]
  | internal left right ihl ihr =>
    rw [SkeletonInternalIndex.sigmaFunEquivBinTree_internal, BinTree.preorder_node,
      List.cons_append, List.foldlM_cons, List.append_assoc]
    simp only [treeAtStepProg, List.headD_cons, List.tail_cons, pushChildren, bind_assoc,
      pure_bind, ihl, ihr]
    rcases label with _ | root
    · simp [subtreeProg, unknownTreeProg]
    · simp only [subtreeProg, treeAtProg, treeWithProg, Option.elim_some, bind_assoc]
      refine bind_congr fun _ => bind_congr fun found => ?_
      rcases found with _ | ⟨leftRoot, rightRoot⟩ <;> simp

/-- **The extractor read as a scan.** Scanning the vertex stream of the keyed skeleton from the
claimed root runs `treeAtProg`, with the same requests in the same order, and ends with an empty
stack, having emitted the vertices of its tree in preorder. -/
theorem foldlM_treeAtStepProg_eq (view : QueryView Query Address Y) (s : Skeleton)
    (addressKey : SkeletonInternalIndex s → Address) (log : QueryLog Query Y) (root : Y) :
    (SkeletonInternalIndex.sigmaFunEquivBinTree Address ⟨s, addressKey⟩).preorder.foldlM
        (treeAtStepProg view log) ([some root], []) =
      (fun tree => ([], tree.toBinTree.preorder.reverse)) <$>
        treeAtProg view s addressKey log root := by
  simpa [subtreeProg, map_eq_bind_pure_comp] using
    foldlM_treeAtStepProg view log s addressKey (some root) [] [] []

end Scan

/-! ## The certificate -/

section Certificate

open PFunctor PFunctor.DynSystem.DynComputation Cslib Cslib.Probability

/-- The scan state: the stack of labels, then the output vertices. -/
private abbrev encScanState (eY : Y ↪ List Bool) : ScanState Y ↪ List Bool :=
  encProd (encList (encOption eY)) (encList (encSum (encOption eY) (encOption eY)))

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

/-- The vertices visited by a scan that emitted a tree in preorder read back as that tree. -/
private theorem readTree_preorder {s : Skeleton} (tree : FullData (Option Y) s) :
    readTree eY ([], tree.toBinTree.preorder.reverse) = ⟨s, tree⟩ := by
  rw [readTree, List.reverse_reverse, ← encBinTree_tokens_eq_preorder (Option Y) (Option Y)
    (encOption eY) (encOption eY), encBinTree_decodeTokens_tokens, Option.getD_some]
  exact (FullData.sigmaEquivBinTree (Option Y)).symm_apply_apply ⟨s, _⟩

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
    ((length_le_encProd_left (encQueryLog eQ eY) eY x.2).trans
      (length_le_encProd_right (encKeyedSkeleton eA) _ x))

/-- The vertex stream has at most as many vertices as the input has bits. -/
private theorem length_preorder_le (x : ExtractorInput Query Address Y) :
    (SkeletonInternalIndex.sigmaFunEquivBinTree Address x.1).preorder.length ≤
      (encExtractorInput eQ eA eY x).length := by
  refine le_trans ?_ (length_le_encProd_left (encKeyedSkeleton eA) _ x)
  rw [← encBinTree_tokens_eq_preorder Unit Address encUnit eA]
  exact SizedListEncoding.length_le (encA := encToken eA) (encL := encList _) _

/-- After an internal vertex whose children were found in the log, the invariant holds with one
vertex fewer to scan. -/
private theorem scanInvariant_pushChildren {view : QueryView Query Address Y}
    {x : ExtractorInput Query Address Y} {state : ScanState Y} {address : Address}
    {tail : List (Unit ⊕ Address)} {found : Option (Y × Y)}
    (h : ScanInvariant view x state (.inr address :: tail))
    (hfound : ∀ c ∈ found, ∃ e ∈ x.2.1, c = view.input e.1) :
    ScanInvariant view x (pushChildren found state) tail := by
  obtain ⟨hstack, hout, hlength⟩ := h
  have htail : ∀ label ∈ state.1.tail, LabelFrom view x label :=
    fun label hl => hstack label (List.mem_of_mem_tail hl)
  have hlen : state.1.tail.length ≤ state.1.length := by rw [List.length_tail]; omega
  simp only [List.length_cons] at hlength
  have hchild (f : Y × Y → Y) (hf : ∀ c, f c = c.1 ∨ f c = c.2) :
      LabelFrom view x (found.map f) := by
    rcases found with _ | c
    · intro y hy
      cases hy
    · intro y hy
      rw [Option.map_some, Option.mem_some_iff] at hy
      obtain ⟨e, he, rfl⟩ := hfound c rfl
      exact .inr ⟨e, he, hy ▸ hf _⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [pushChildren, List.mem_cons, forall_eq_or_imp]
    exact ⟨hchild Prod.fst fun _ => .inl rfl, hchild Prod.snd fun _ => .inr rfl, htail⟩
  · simp only [pushChildren, List.mem_cons, forall_eq_or_imp]
    exact ⟨labelFrom_headD hstack, hout⟩
  · simp only [pushChildren, List.length_cons]
    omega

/-- Whatever the inspections answer, the search of the log returns the children of a logged query
or none. -/
private theorem wpFold_childrenProg
    (allows : ∀ position, (treeAtSpec Address Y).toPFunctor.B position → Prop)
    (view : QueryView Query Address Y) (log : QueryLog Query Y) (address : Address) (root : Y)
    {post : Option (Y × Y) → Prop}
    (h : ∀ found, (∀ c ∈ found, ∃ e ∈ log, c = view.input e.1) → post found) :
    FreeM.wpFold (OpSpec.demonicUnder allows) (childrenProg view log address root) post := by
  induction log generalizing post with
  | nil => exact h none fun _ hc => by cases hc
  | cons entry log ih =>
    intro hit _
    cases hit
    · exact ih fun found hfound => h found fun c hc => by
        obtain ⟨e, he, rfl⟩ := hfound c hc
        exact ⟨e, List.mem_cons_of_mem _ he, rfl⟩
    · exact h _ fun c hc => ⟨entry, List.mem_cons_self .., (Option.mem_some_iff.mp hc).symm⟩

/-- Whatever the inspections answer, one step of the scan keeps the invariant. -/
private theorem scanInvariant_treeAtStepProg
    (allows : ∀ position, (treeAtSpec Address Y).toPFunctor.B position → Prop)
    (view : QueryView Query Address Y) (x : ExtractorInput Query Address Y) (state : ScanState Y)
    (head : Unit ⊕ Address) (tail : List (Unit ⊕ Address))
    (h : ScanInvariant view x state (head :: tail)) :
    FreeM.wpFold (OpSpec.demonicUnder allows) (treeAtStepProg view x.2.1 state head)
      fun state' => ScanInvariant view x state' tail := by
  rcases head with ⟨⟩ | address
  · intro _ _
    obtain ⟨hstack, hout, hlength⟩ := h
    refine ⟨fun label hl => hstack label (List.mem_of_mem_tail hl), ?_, ?_⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨labelFrom_headD hstack, hout⟩
    · have hlen : state.1.tail.length ≤ state.1.length := by rw [List.length_tail]; omega
      simp only [List.length_cons] at hlength ⊢
      omega
  · intro _ _
    change FreeM.wpFold _
      ((state.1.headD none).elim (pure none) (childrenProg view x.2.1 address) >>= fun found =>
        pure (pushChildren found state)) _
    rw [FreeM.wpFold_bind]
    rcases state.1.headD none with _ | root
    · exact scanInvariant_pushChildren h fun _ hc => by cases hc
    · exact wpFold_childrenProg allows view x.2.1 address root fun found hfound =>
        scanInvariant_pushChildren h hfound

/-- Under the invariant, the scan state is polynomial in the input: every label is the root or a
child label in the log, and there are linearly many of them. -/
private theorem exists_scanState_length_le (view : QueryView Query Address Y)
    (hinput : ComputableInPolyTime view.input eQ (encProd eY eY)) :
    ∃ bound : ExtractorInput Query Address Y → ℕ,
      StepClass.IsPolyBounded (C := StepClass.multiTapePolyTime) (encExtractorInput eQ eA eY)
        bound ∧
      ∀ x state rest, ScanInvariant view x state rest →
        (encScanState eY state).length ≤ bound x := by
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
      · have : (eY x.2.2).length ≤ size x := (length_le_encProd_right (encQueryLog eQ eY) eY
          x.2).trans (length_le_encProd_right (encKeyedSkeleton eA) _ x)
        simp only [labelBound]
        omega
      all_goals
        have hpair := hchild e.1
        change (encProd eY eY (view.input e.1)).length ≤ c * ((eQ e.1).length + 1) ^ d at hpair
        have hq := length_query_le (eQ := eQ) (eA := eA) (eY := eY) he
        have hmono : c * ((eQ e.1).length + 1) ^ d ≤ c * (size x + 1) ^ d :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by simp only [size]; omega) d)
      · have := length_le_encProd_left eY eY (view.input e.1)
        rw [← hy] at this
        simp only [labelBound]
        omega
      · have := length_le_encProd_right eY eY (view.input e.1)
        rw [← hy] at this
        simp only [labelBound]
        omega
  refine ⟨fun x => (3 * size x + 6 * labelBound x + 6) ^ 2, ?_, fun x state rest h => ?_⟩
  · have hsize : StepClass.IsPolyBounded (C := StepClass.multiTapePolyTime)
        (encExtractorInput eQ eA eY) size :=
      StepClass.isPolyBounded_size _
    have hbound : StepClass.IsPolyBounded (C := StepClass.multiTapePolyTime)
        (encExtractorInput eQ eA eY) labelBound :=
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
    rw [length_encProd]
    simp only [size] at hT ⊢
    nlinarith

/-! ### The interface by kinds of request -/

/-- The two kinds of step of the extractor. -/
private inductive TreeAtKind
  | inspect
  | node

-- `deriving Fintype` fails at this package's Mathlib pin, so finiteness comes from `Bool`.
private instance instFiniteTreeAtKind : Finite TreeAtKind :=
  Finite.of_surjective (fun b : Bool => if b then TreeAtKind.inspect else .node) fun
    | .inspect => ⟨true, rfl⟩
    | .node => ⟨false, rfl⟩

/-- The payload of each kind: the two addresses and the two labels that an inspection compares,
and nothing to build a vertex. -/
private abbrev TreeAtPayload (Address Y : Type) : TreeAtKind → Type
  | .inspect => Address × Address × Y × Y
  | .node => Unit

/-- The answer of each kind: whether both comparisons succeed, and nothing. -/
private abbrev TreeAtAnswer : TreeAtKind → Type
  | .inspect => Bool
  | .node => Unit

/-- The steps of the extractor presented by their kind and payload, with the same answers. -/
private def treeAtPresentation (Address Y : Type) :
    PFunctor.sigma (fun t => monomial (TreeAtPayload Address Y t) (TreeAtAnswer t)) ≃ₚ
      (treeAtSpec Address Y).toPFunctor where
  equivA :=
    { toFun := fun
        | ⟨.inspect, q⟩ => .inspect q.1 q.2.1 q.2.2.1 q.2.2.2
        | ⟨.node, _⟩ => .node
      invFun := fun
        | .inspect address address' label label' =>
          ⟨.inspect, (address, address', label, label')⟩
        | .node => ⟨.node, ()⟩
      left_inv := by rintro ⟨_ | _, _⟩ <;> rfl
      right_inv := by rintro (_ | _) <;> rfl }
  equivB
    | ⟨.inspect, _⟩ | ⟨.node, _⟩ => Equiv.refl _

/-- A payload in the encoding of its kind. -/
private def encTreeAtPayload (eA : Address ↪ List Bool) (eY : Y ↪ List Bool) :
    ∀ t, TreeAtPayload Address Y t ↪ List Bool
  | .inspect => encProd eA (encProd eA (encProd eY eY))
  | .node => encUnit

/-- An answer in the encoding of its kind. -/
private def encTreeAtAnswer : ∀ t, TreeAtAnswer t ↪ List Bool
  | .inspect => encBool
  | .node => encUnit

/-- A request of the extractor as its kind followed by its payload. -/
private noncomputable abbrev encTreeAtPos (eA : Address ↪ List Bool) (eY : Y ↪ List Bool) :
    (treeAtSpec Address Y).toPFunctor.A ↪ List Bool :=
  encOfEquiv (treeAtPresentation Address Y).equivA.symm
    (encSigma (encFinite TreeAtKind) (encTreeAtPayload eA eY))

/-- An answered request of the extractor as the request followed by the answer. -/
private noncomputable abbrev encTreeAtIdx (eA : Address ↪ List Bool) (eY : Y ↪ List Bool) :
    (treeAtSpec Address Y).toPFunctor.Idx ↪ List Bool :=
  encOfEquiv (treeAtPresentation Address Y).idxEquiv.symm
    (encSigmaIdx (encSigma (encFinite TreeAtKind) (encTreeAtPayload eA eY)) encTreeAtAnswer)

/-- The extractor's input, the results `out`, and the requests and answered requests by kind. -/
private noncomputable abbrev treeAtBoundary {β : Type} (eQ : Query ↪ List Bool)
    (eA : Address ↪ List Bool) (eY : Y ↪ List Bool) (out : β ↪ List Bool) :
    Boundary StepClass.multiTapePolyTime (treeAtSpec Address Y).toPFunctor
      (ExtractorInput Query Address Y) β :=
  ⟨encExtractorInput eQ eA eY, out, encTreeAtPos eA eY, encTreeAtIdx eA eY⟩

/-- The answers of an implementation to each kind of request. -/
private def treeAtProcedure (impl : QueryImpl (treeAtSpec Address Y) _root_.ProbComp) :
    ∀ t, Handler Cslib.ProbComp (monomial (TreeAtPayload Address Y t) (TreeAtAnswer t))
  | .inspect => ⟨fun q => impl (.inspect q.1 q.2.1 q.2.2.1 q.2.2.2)⟩
  | .node => ⟨fun _ => impl .node⟩

/-- What the calls of the extractor need, when an implementation answers each kind of request in
strict PPT. -/
private theorem treeAtAccess (impl : QueryImpl (treeAtSpec Address Y) _root_.ProbComp)
    (hinspect : IsPPTOn (encProd eA (encProd eA (encProd eY eY))) encBool fun q =>
      impl (.inspect q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hnode : IsPPTOn encUnit encUnit fun _ => impl .node) :
    SigmaAccess (treeAtPresentation Address Y) (encTreeAtPayload eA eY) encTreeAtAnswer
      impl.toHandler (encTreeAtPos eA eY) (encTreeAtIdx eA eY) :=
  (SigmaAccess.of_isPPTOn (procedure := treeAtProcedure impl) (encFinite TreeAtKind) fun
    | .inspect => hinspect
    | .node => hnode).of_equiv _ _ fun
    | ⟨.inspect, _⟩ | ⟨.node, _⟩ =>
      congrArg Cslib.ProbComp.eval (LawfulFunctor.id_map _).symm

/-! ### The derivation -/

/-- What the search of the log at an internal vertex reads: the vertex's address and label, the
log and the scan state. -/
private abbrev SearchInput (Query Address Y : Type) :=
  (Address × Y) × QueryLog Query Y × ScanState Y

/-- The address and label, then the log, then the scan state. -/
private abbrev encSearchInput (eQ : Query ↪ List Bool) (eA : Address ↪ List Bool)
    (eY : Y ↪ List Bool) : SearchInput Query Address Y ↪ List Bool :=
  encProd (encProd eA eY) (encProd (encQueryLog eQ eY) (encScanState eY))

/-- The rest of a step of the scan once its vertex is built. At a leaf, or at an internal vertex
with an unknown label, it is the next state. At an internal vertex with a known label, it is what
the search of the log reads. -/
private def stepCase (log : QueryLog Query Y) (state : ScanState Y) (token : Unit ⊕ Address) :
    ScanState Y ⊕ SearchInput Query Address Y :=
  token.elim (fun _ => .inl (state.1.tail, .inl (state.1.headD none) :: state.2)) fun address =>
    (state.1.headD none).elim (.inl (pushChildren none state)) fun root =>
      .inr ((address, root), log, state)

/-- One inspection of the search: a logged entry's address and label against the vertex's, with
the entry's children kept on a match. -/
private def inspectEntry (view : QueryView Query Address Y) (d : SearchInput Query Address Y)
    (entry : (_ : Query) × Y) : _root_.OracleComp (treeAtSpec Address Y) (Option (Y × Y)) :=
  FreeM.lift (P := (treeAtSpec Address Y).toPFunctor)
      (.inspect (view.address entry.1) d.1.1 entry.2 d.1.2) >>= fun hit =>
    pure (if hit then some (view.input entry.1) else none)

/-- The search of the log at an internal vertex with a known label, then the children pushed. -/
private def searchStep (view : QueryView Query Address Y) (d : SearchInput Query Address Y) :
    _root_.OracleComp (treeAtSpec Address Y) (ScanState Y) :=
  d.2.1.findSomeM? (inspectEntry view d) >>= fun found => pure (pushChildren found d.2.2)

/-- The search of the log is a list search with at most one inspection per entry, stopping at the
first match. -/
private theorem childrenProg_eq_findSomeM? (view : QueryView Query Address Y)
    (log : QueryLog Query Y) (d : SearchInput Query Address Y) :
    childrenProg view log d.1.1 d.1.2 = log.findSomeM? (inspectEntry view d) := by
  induction log with
  | nil => simp only [childrenProg, List.findSomeM?_nil]
  | cons entry log ih =>
    simp only [childrenProg, List.findSomeM?_cons, inspectEntry, bind_assoc, pure_bind]
    refine bind_congr fun hit => ?_
    cases hit
    · exact ih
    · rfl

/-- A step of the scan builds its vertex, then continues by `stepCase`. -/
private theorem treeAtStepProg_eq_elim (view : QueryView Query Address Y)
    (log : QueryLog Query Y) (state : ScanState Y) (token : Unit ⊕ Address) :
    treeAtStepProg view log state token =
      (FreeM.lift (P := (treeAtSpec Address Y).toPFunctor) TreeAtOp.node >>= fun _ => pure ()) >>=
        fun _ => Sum.elim (fun state => pure (id state)) (searchStep view)
          (stepCase log state token) := by
  rcases token with ⟨⟩ | address
  · simp only [bind_assoc, pure_bind]
    rfl
  · simp only [treeAtStepProg, stepCase, Sum.elim_inr, bind_assoc, pure_bind]
    refine bind_congr fun _ => ?_
    rcases state.1.headD none with _ | root
    · simp
    · simp only [Option.elim_some, Sum.elim_inr, searchStep, ← childrenProg_eq_findSomeM?]

/-- The rest of a step runs in polynomial time. -/
private theorem computableInPolyTime_stepCase :
    ComputableInPolyTime
      (fun z : Unit × ExtractorInput Query Address Y × ScanState Y × (Unit ⊕ Address) =>
        stepCase z.2.1.2.1 z.2.2.1 z.2.2.2)
      (encProd encUnit (encProd (encExtractorInput eQ eA eY)
        (encProd (encScanState eY) (encToken eA))))
      (encSum (encScanState eY) (encSearchInput eQ eA eY)) := by
  unfold stepCase pushChildren encExtractorInput
  fun_prop

/-- Pushing the children found runs in polynomial time. -/
private theorem computableInPolyTime_pushChildren :
    ComputableInPolyTime
      (fun p : Option (Y × Y) × SearchInput Query Address Y => pushChildren p.1 p.2.2.2)
      (encProd (encOption (encProd eY eY)) (encSearchInput eQ eA eY)) (encScanState eY) := by
  unfold pushChildren
  fun_prop

/-- **Under each PPT implementation, the priced extractor is one PPT machine.** Let the address and
the children of a query be read in polynomial time, and let an implementation answer inspections
and vertex builds in strict PPT. Then one probabilistic polynomial-time machine maps the encoded
skeleton with the oracle key of each internal vertex, the query log and the claimed root to the
encoded result of `treeAtProg` simulated by the implementation. The skeleton and its keys are part
of the input, so the same machine serves every tree shape and every assignment of keys. -/
theorem treeAtProg_isPPTOn (view : QueryView Query Address Y)
    (haddress : ComputableInPolyTime view.address eQ eA)
    (hinput : ComputableInPolyTime view.input eQ (encProd eY eY))
    (impl : QueryImpl (treeAtSpec Address Y) _root_.ProbComp)
    (hinspect : IsPPTOn (encProd eA (encProd eA (encProd eY eY))) encBool fun q =>
      impl (.inspect q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hnode : IsPPTOn encUnit encUnit fun _ => impl .node) :
    IsPPTOn (encExtractorInput eQ eA eY) (encLabelledSkeleton (encOption eY)) fun x =>
      (fun tree => ⟨x.1.1, tree⟩) <$>
        simulateQ impl (treeAtProg view x.1.1 x.1.2 x.2.1 x.2.2) := by
  -- The realizability rules take decidable equality of requests, supplied classically here, so
  -- the statement needs none.
  classical
  have access := treeAtAccess (eA := eA) (eY := eY) impl hinspect hnode
  -- Generic: cslib-frontier reads the index of a dependent pair (`sigmaFst`) but has no rule for
  -- the second component under a constant family; it belongs beside `sigmaView` there.
  have hsnd : ComputableInPolyTime (fun e : (_ : Query) × Y => e.2)
      (encSigma eQ fun _ => eY) eY :=
    (ComputableInPolyTime.snd eQ eY).comp
      (ComputableInPolyTime.of_eq (f := fun e : (_ : Query) × Y => (e.1, e.2)) fun _ => rfl)
  -- The search of the log at an internal vertex: at most one inspection per entry.
  let search := (treeAtBoundary eQ eA eY (encProd eY eY)).withInput (encSearchInput eQ eA eY)
  have hpayload : ComputableInPolyTime
      (fun p : SearchInput Query Address Y × ((_ : Query) × Y) =>
        (view.address p.2.1, p.1.1.1, p.2.2, p.1.1.2))
      (encProd (encSearchInput eQ eA eY) (encSigma eQ fun _ => eY))
      (encProd eA (encProd eA (encProd eY eY))) := by
    fun_prop
  have hkeep : ComputableInPolyTime
      (fun r : (SearchInput Query Address Y × ((_ : Query) × Y)) × Bool =>
        if r.2 then some (view.input r.1.2.1) else none)
      (encProd (encProd (encSearchInput eQ eA eY) (encSigma eQ fun _ => eY)) encBool)
      (encOption (encProd eY eY)) :=
    ComputableInPolyTime.ite (by fun_prop) (by fun_prop) (.const none)
  have hinspectCall := isPolyRealizableWithSilentOn_handledCall
    (bd := (search.withInput (encProd search.input (encSigma eQ fun _ => eY))).withOut
      (encOption search.out)) access .inspect (s := Set.univ) hpayload hkeep
  have hfind := IsPolyRealizableWithSilentOn.findSomeM?_multiTapePolyTime (bd := search)
    access.position (elemEnc := encSigma eQ fun _ => eY) (step := inspectEntry view)
    (s := Set.univ) hinspectCall (list := fun d => d.2.1)
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
    fun _ _ _ _ => Set.mem_univ _
  have hsearch := hfind.bindWith (outRep := encScanState eY)
    (next := fun d found => pure (pushChildren found d.2.2))
    (isPolyRealizableWithSilentOn_ofFn computableInPolyTime_pushChildren)
  -- Build the vertex, then the rest of the step: the next state, or the search.
  let scan := treeAtBoundary eQ eA eY (encScanState eY)
  -- Either side of the test runs on every input.
  have hrest : IsPolyRealizableWithSilentOn StepClass.multiTapePolyTime
      (((scan.withInput (encProd scan.input (encProd scan.out (encToken eA)))).withOut
        encUnit).withSilent.strongMid (encScanState eY))
      (fun position answer => answer ∈ (Cslib.ProbComp.eval (impl.toHandler position)).support)
      Set.univ fun pair => Sum.elim (fun state => pure (id state)) (searchStep view)
        (stepCase pair.2.1.2.1 pair.2.2.1 pair.2.2.2) :=
    ((isPolyRealizableWithSilentOn_ofFn (bd := (scan.withInput (encScanState eY)).withSilent)
      (s := Set.univ) (f := id) ComputableInPolyTime.id').branch hsearch
        computableInPolyTime_stepCase).mono fun _ _ => by simp
  have hnodeCall := isPolyRealizableWithSilentOn_handledCall
    (bd := (scan.withInput (encProd scan.input (encProd scan.out (encToken eA)))).withOut encUnit)
    access .node (payload := fun _ => ()) (g := fun _ => ()) (s := Set.univ) (.const ()) (.const ())
  have hbuild := hnodeCall.bindWith (outRep := encScanState eY)
    (next := fun (z : ExtractorInput Query Address Y × ScanState Y × (Unit ⊕ Address)) _ =>
      Sum.elim (fun state => pure (id state)) (searchStep view) (stepCase z.1.2.1 z.2.1 z.2.2))
    (hrest.mono fun _ _ => Set.mem_univ _)
  have hstep : IsPolyRealizableWithSilentOn StepClass.multiTapePolyTime
      (scan.withInput (encProd scan.input (encProd scan.out (encToken eA)))).withSilent
      (fun position answer => answer ∈ (Cslib.ProbComp.eval (impl.toHandler position)).support)
      Set.univ fun z => treeAtStepProg view z.1.2.1 z.2.1 z.2.2 :=
    hbuild.congr fun z => (treeAtStepProg_eq_elim view z.1.2.1 z.2.1 z.2.2).symm
  have hinit : ComputableInPolyTime (fun x : ExtractorInput Query Address Y => ([some x.2.2], []))
      (encExtractorInput eQ eA eY) (encScanState eY) := by
    unfold encExtractorInput
    fun_prop
  obtain ⟨bound, hbound, hle⟩ := exists_scanState_length_le (eA := eA) view hinput
  have hscan := IsPolyRealizableWithSilentOn.foldlM_multiTapePolyTime (bd := scan)
    access.position (elemEnc := encToken eA) (s := Set.univ)
    (step := fun x state token => treeAtStepProg view x.2.1 state token)
    hstep hinit computableInPolyTime_preorder (ScanInvariant view)
    (fun x _ => ⟨fun label hl y hy => by
        obtain rfl := List.mem_singleton.mp hl
        exact .inl (Option.mem_some_iff.mp hy).symm,
      by simp, by simp only [List.length_singleton, List.length_nil]; omega⟩)
    (fun _ _ _ _ _ _ _ => Set.mem_univ _)
    (fun x _ state head tail _ h => scanInvariant_treeAtStepProg _ view x state head tail h)
    ⟨bound, hbound, fun x _ state rest _ h => hle x state rest h⟩
  refine (IsPolyRealizableWithSilentOn.isPPTOn_simulateQ
    (bd := treeAtBoundary eQ eA eY (encLabelledSkeleton (encOption eY))) impl access.isPPTOn
    (hscan.mapResult computableInPolyTime_readTree)).congr fun x => ?_
  obtain ⟨⟨s, addressKey⟩, log, root⟩ := x
  refine congrArg Cslib.ProbComp.eval ?_
  dsimp only
  rw [foldlM_treeAtStepProg_eq, Functor.map_map, simulateQ_map]
  exact congrArg (· <$> _) (funext readTree_preorder)

variable [DecidableEq Address] [DecidableEq Y]

/-- **The transcript extractor is one PPT machine.** When the address and the children of a query
are read in polynomial time, one probabilistic polynomial-time machine maps the encoded skeleton
with the oracle key of each internal vertex, the query log and the claimed root to the encoded
partial tree that `treeAt` reconstructs. The skeleton and its keys are part of the input, so the
same machine serves every tree shape and every assignment of keys. It is `treeAtProg_isPPTOn` at
the implementation that answers inspections by the actual comparisons (`treeAtImpl`). -/
theorem treeAt_isPPTOn (view : QueryView Query Address Y)
    (haddress : ComputableInPolyTime view.address eQ eA)
    (hinput : ComputableInPolyTime view.input eQ (encProd eY eY)) :
    IsPPTOn (encExtractorInput eQ eA eY) (encLabelledSkeleton (encOption eY))
      fun x => pure ⟨x.1.1, treeAt view x.1.1 x.1.2 x.2.1 x.2.2⟩ := by
  have hcompare : ComputableInPolyTime
      (fun q : Address × Address × Y × Y => q.1 == q.2.1 && q.2.2.1 == q.2.2.2)
      (encProd eA (encProd eA (encProd eY eY))) encBool :=
    ComputableInPolyTime.bool_and' (.beq (by fun_prop) (by fun_prop))
      (.beq (by fun_prop) (by fun_prop))
  refine (treeAtProg_isPPTOn view haddress hinput ⟨fun t => pure (treeAtImpl t)⟩
    (hcompare.isPPTOn.congr fun _ => by simp only [treeAtImpl_apply])
    ((ComputableInPolyTime.const ()).isPPTOn.congr fun _ => by simp only [treeAtImpl_apply])).congr
      fun x => ?_
  rw [simulateQ_pure_eq_evalWithAnswerFn, evalWithAnswerFn_treeAtImpl_treeAtProg, map_pure]

/-- **One program, read two ways.** For the priced program `treeAtProg` of the transcript
extractor:

* answering its inspections by the actual comparisons gives back `treeAt`;
* under a price list `p`, on a skeleton with `ℓ` leaves it costs at most
  `(ℓ - 1) · |log| · p.inspect + (2ℓ - 1) · p.node`;
* simulated by any implementation that answers inspections and vertex builds in strict PPT, it is
  one probabilistic polynomial-time machine on the encoded skeleton, keys, log and root. This
  needs the address and the children of a query to be read in polynomial time. -/
theorem treeAtProg_erasure_runningTime_and_isPPTOn (view : QueryView Query Address Y)
    (haddress : ComputableInPolyTime view.address eQ eA)
    (hinput : ComputableInPolyTime view.input eQ (encProd eY eY))
    (impl : QueryImpl (treeAtSpec Address Y) _root_.ProbComp)
    (hinspect : IsPPTOn (encProd eA (encProd eA (encProd eY eY))) encBool fun q =>
      impl (.inspect q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hnode : IsPPTOn encUnit encUnit fun _ => impl .node) (p : TreeAtPrices) :
    (∀ s addressKey log root,
      evalWithAnswerFn treeAtImpl (treeAtProg view s addressKey log root) =
        treeAt view s addressKey log root) ∧
    (∀ s addressKey log root, FreeM.IsChargeBound (treeAtProg view s addressKey log root) p.charge
      ((s.leafCount - 1) * log.length * p.inspect + (2 * s.leafCount - 1) * p.node)) ∧
    IsPPTOn (encExtractorInput eQ eA eY) (encLabelledSkeleton (encOption eY)) fun x =>
      (fun tree => ⟨x.1.1, tree⟩) <$>
        simulateQ impl (treeAtProg view x.1.1 x.1.2 x.2.1 x.2.2) :=
  ⟨evalWithAnswerFn_treeAtImpl_treeAtProg view, treeAtProg_isChargeBound p view,
    treeAtProg_isPPTOn view haddress hinput impl hinspect hnode⟩

open OracleComp OracleSpec InductiveMerkleTree MerkleTreeExtractability in
/-- One machine extracts at every skeleton. The ROM experiment uses precisely this
function on the commit log, before opening queries can change the cache. -/
theorem treeAt_isPPTOn_and_rom_bound [DecidableEq Query] [Fintype Y]
    [UniformAnswerMeasure (Query →ₒ Y)]
    (model : NodeQueryModel Query Address Y)
    (haddress : ComputableInPolyTime model.view.address eQ eA)
    (hinput : ComputableInPolyTime model.view.input eQ (encProd eY eY))
    {s : Skeleton} (addressKey : SkeletonInternalIndex s → Address)
    (𝒜 : MerkleTreeExtractability.Adversary Query Y s) (qb : ℕ)
    (h : 𝒜.IsTwoPhaseTotalQueryBound qb) :
    let extract := treeAt model.view
    (IsPPTOn (encExtractorInput eQ eA eY) (encLabelledSkeleton (encOption eY))
      fun x => pure ⟨x.1.1, extract x.1.1 x.1.2 x.2.1 x.2.2⟩) ∧
    extractabilityExperiment model addressKey 𝒜 =
      (Query →ₒ Y).withCacheOverlay ∅
        (extractabilityInnerWith model addressKey 𝒜 (extract s addressKey)) ∧
    Pr{let z ← extractabilityExperiment model addressKey 𝒜}[OpeningExtractionFailure z] ≤
      ((max ((2 * s.leafCount - 1) * qb) (qb.choose 2) +
        (2 * s.leafCount - 1) * s.depth : ℕ) : ENNReal) * (Fintype.card Y : ENNReal)⁻¹ :=
  ⟨treeAt_isPPTOn model.view haddress hinput, rfl,
    extractability_rom_bound_coarse model addressKey 𝒜 qb h⟩

end Certificate

end MerkleTreeExtractor
