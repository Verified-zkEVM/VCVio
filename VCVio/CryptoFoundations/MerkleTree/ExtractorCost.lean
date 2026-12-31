/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.MerkleTree.Extractor
import ToMathlib.Data.IndexedBinaryTree.Lemmas

/-!
# Running time of the Merkle transcript extractor

`treeAtProg` is the transcript extractor `treeAt` written as a free program whose requests are
its primitive steps (`TreeAtOp`): an inspection of one logged entry, which compares the entry's
address and label with the sought ones, and building one vertex of the output tree. Walking the
log and projecting a logged query to its address and children are free at this accounting
boundary. `treeAtImpl` answers inspections by the actual comparisons, and evaluating the program
with it gives back `treeAt` (`evalWithAnswerFn_treeAtImpl_treeAtProg`).

Under a price list `TreeAtPrices`, the extractor runs within
`(ℓ - 1) · |log| · t_inspect + (2ℓ - 1) · t_node` on a skeleton with `ℓ` leaves
(`treeAtProg_isChargeBound`). It searches the log once per internal vertex it reaches, and it
builds every vertex of the output tree, filling the unreached subtrees with `none`.

The label type lives in `Type` because the handler answers in `Bool` and `Unit`, which `Id`
evaluation needs in the universe of the output tree. The random-oracle extractability theorem
uses the same universe.
-/

public section

namespace MerkleTreeExtractor

open BinaryTree OracleComp OracleSpec PFunctor.FreeM

universe u v

variable {Query : Type u} {Address : Type v} {Y : Type}

/-- The primitive steps of the transcript extractor. -/
inductive TreeAtOp (Address : Type v) (Y : Type) : Type v
  /-- Compare a logged entry's address and label with the sought address and label. -/
  | inspect (address address' : Address) (label label' : Y)
  /-- Build one vertex of the output tree. -/
  | node

/-- The interface of the extractor's steps: an inspection answers whether both comparisons
succeed, and building a vertex answers nothing. -/
@[expose, reducible] def treeAtSpec (Address : Type v) (Y : Type) :
    OracleSpec (TreeAtOp Address Y)
  | .inspect _ _ _ _ => Bool
  | .node => Unit

/-- A price for each step of the transcript extractor. -/
structure TreeAtPrices where
  /-- Inspecting one logged entry: one address comparison and one label comparison. -/
  inspect : ℕ
  /-- Building one vertex of the output tree. -/
  node : ℕ

/-- The charge of a price list: each request costs the price of its step. -/
@[expose] def TreeAtPrices.charge (p : TreeAtPrices) : TreeAtOp Address Y → ℕ
  | .inspect _ _ _ _ => p.inspect
  | .node => p.node

/-- The first-match search of `children`: inspect the logged entries in order, one request per
entry, until one has the sought address and label. -/
@[expose] def childrenProg (view : QueryView Query Address Y) :
    QueryLog Query Y → Address → Y → OracleComp (treeAtSpec Address Y) (Option (Y × Y))
  | [], _, _ => pure none
  | entry :: log, address, root => do
    let hit ← (treeAtSpec Address Y).query (.inspect (view.address entry.1) address entry.2 root)
    bif hit then pure (some (view.input entry.1)) else childrenProg view log address root

/-- Build a subtree whose vertices are all unknown, one request per vertex. -/
@[expose] def unknownTreeProg :
    (s : Skeleton) → OracleComp (treeAtSpec Address Y) (FullData (Option Y) s)
  | .leaf => do
    let _ ← (treeAtSpec Address Y).query .node
    pure (.leaf none)
  | .internal left right => do
    let _ ← (treeAtSpec Address Y).query .node
    let leftTree ← unknownTreeProg left
    let rightTree ← unknownTreeProg right
    pure (.internal none leftTree rightTree)

/-- `treeWith` as a program: one request per vertex of the output tree, and the resolver's
requests at each internal vertex the recursion reaches. -/
@[expose] def treeWithProg
    (resolve : Address → Y → OracleComp (treeAtSpec Address Y) (Option (Y × Y))) :
    (subtree : Skeleton) → (SkeletonInternalIndex subtree → Address) → Y →
      OracleComp (treeAtSpec Address Y) (FullData (Option Y) subtree)
  | .leaf, _, root => do
    let _ ← (treeAtSpec Address Y).query .node
    pure (.leaf (some root))
  | .internal left right, addressKey, root => do
    let _ ← (treeAtSpec Address Y).query .node
    match ← resolve (addressKey .ofInternal) root with
    | none =>
      let leftTree ← unknownTreeProg left
      let rightTree ← unknownTreeProg right
      pure (.internal (some root) leftTree rightTree)
    | some (leftRoot, rightRoot) =>
      let leftTree ← treeWithProg resolve left (fun address => addressKey (.ofLeft address))
        leftRoot
      let rightTree ← treeWithProg resolve right (fun address => addressKey (.ofRight address))
        rightRoot
      pure (.internal (some root) leftTree rightTree)

/-- **The transcript extractor as a program over its steps.** At each internal vertex it reaches,
it searches the log for the vertex's address and label; it builds every vertex of the output
tree. -/
@[expose] def treeAtProg (view : QueryView Query Address Y) (subtree : Skeleton)
    (addressKey : SkeletonInternalIndex subtree → Address) (log : QueryLog Query Y) (root : Y) :
    OracleComp (treeAtSpec Address Y) (FullData (Option Y) subtree) :=
  treeWithProg (childrenProg view log) subtree addressKey root

/-! ## Erasure -/

section Erasure

variable [DecidableEq Address] [DecidableEq Y]

/-- Answer inspections by the actual comparisons; building a vertex needs no answer. -/
@[expose, simps -isSimp] def treeAtImpl : QueryImpl (treeAtSpec Address Y) Id where
  toFun
  | .inspect address address' label label' => (address == address' && label == label' : Bool)
  | .node => ()

private theorem evalWithAnswerFn_childrenProg (view : QueryView Query Address Y)
    (log : QueryLog Query Y) (address : Address) (root : Y) :
    evalWithAnswerFn treeAtImpl (childrenProg view log address root) =
      children view log address root := by
  induction log with
  | nil => rfl
  | cons entry log ih =>
    simp only [childrenProg, evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query]
    change evalWithAnswerFn treeAtImpl (bif (view.address entry.1 == address && entry.2 == root)
      then pure (some (view.input entry.1)) else childrenProg view log address root) = _
    unfold children
    rw [List.find?_cons]
    cases view.address entry.1 == address && entry.2 == root
    · exact ih
    · rfl

private theorem evalWithAnswerFn_unknownTreeProg (s : Skeleton) :
    evalWithAnswerFn (treeAtImpl (Address := Address) (Y := Y)) (unknownTreeProg s) =
      populateDown s (fun _ : Option Y => (none, none)) none := by
  induction s with
  | leaf => rfl
  | internal left right ihl ihr =>
    simp only [unknownTreeProg, evalWithAnswerFn_bind, evalWithAnswerFn_pure, ihl, ihr]
    rfl

private theorem evalWithAnswerFn_treeWithProg
    {resolve : Address → Y → OracleComp (treeAtSpec Address Y) (Option (Y × Y))}
    {resolve' : Address → Y → Option (Y × Y)}
    (h : ∀ address root, evalWithAnswerFn treeAtImpl (resolve address root) = resolve' address root)
    (s : Skeleton) (addressKey : SkeletonInternalIndex s → Address) (root : Y) :
    evalWithAnswerFn treeAtImpl (treeWithProg resolve s addressKey root) =
      treeWith resolve' s addressKey root := by
  induction s generalizing root with
  | leaf => rfl
  | internal left right ihl ihr =>
    simp only [treeWithProg, evalWithAnswerFn_bind, h, treeWith]
    rcases resolve' (addressKey .ofInternal) root with _ | ⟨leftRoot, rightRoot⟩
    · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_unknownTreeProg, evalWithAnswerFn_pure]
    · simp only [evalWithAnswerFn_bind, ihl, ihr, evalWithAnswerFn_pure]

/-- **Erasure.** Answering inspections by the actual comparisons gives back `treeAt`. -/
theorem evalWithAnswerFn_treeAtImpl_treeAtProg (view : QueryView Query Address Y)
    (subtree : Skeleton) (addressKey : SkeletonInternalIndex subtree → Address)
    (log : QueryLog Query Y) (root : Y) :
    evalWithAnswerFn treeAtImpl (treeAtProg view subtree addressKey log root) =
      treeAt view subtree addressKey log root :=
  evalWithAnswerFn_treeWithProg (evalWithAnswerFn_childrenProg view log) subtree addressKey root

end Erasure

/-! ## Running time -/

section RunningTime

/-- One request costs its charge. -/
private theorem isChargeBound_query (p : TreeAtPrices) (t : TreeAtOp Address Y) :
    IsChargeBound (liftM ((treeAtSpec Address Y).query t) :
      OracleComp (treeAtSpec Address Y) ((treeAtSpec Address Y).Range t)) p.charge (p.charge t) :=
  ⟨(zero_add _).le, fun _ => (zero_add _).le⟩

private theorem childrenProg_isChargeBound (p : TreeAtPrices) (view : QueryView Query Address Y)
    (log : QueryLog Query Y) (address : Address) (root : Y) :
    IsChargeBound (childrenProg view log address root) p.charge (log.length * p.inspect) := by
  induction log with
  | nil => exact isChargeBound_pure (P := (treeAtSpec Address Y).toPFunctor) (c := p.charge) _
  | cons entry log ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    refine (isChargeBound_query p
      (.inspect (view.address entry.1) address entry.2 root)).bind fun hit => ?_
    cases hit
    · exact ih
    · exact isChargeBound_pure _

private theorem unknownTreeProg_isChargeBound (p : TreeAtPrices) (s : Skeleton) :
    IsChargeBound (unknownTreeProg (Address := Address) (Y := Y) s) p.charge
      ((2 * s.leafCount - 1) * p.node) := by
  induction s with
  | leaf =>
    refine (?_ : IsChargeBound _ _ (p.node + 0)).mono (by simp)
    exact (isChargeBound_query p .node).bind fun _ => isChargeBound_pure _
  | internal left right ihl ihr =>
    refine (?_ : IsChargeBound _ _ (p.node + ((2 * left.leafCount - 1) * p.node +
      ((2 * right.leafCount - 1) * p.node + 0)))).mono (le_of_eq ?_)
    · exact (isChargeBound_query p .node).bind fun _ => ihl.bind fun _ => ihr.bind fun _ =>
        isChargeBound_pure _
    · have hl := Skeleton.leafCount_pos left
      have hr := Skeleton.leafCount_pos right
      rw [Skeleton.leafCount_internal,
        show 2 * (left.leafCount + right.leafCount) - 1 =
          1 + (2 * left.leafCount - 1) + (2 * right.leafCount - 1) by omega]
      ring

private theorem treeWithProg_isChargeBound (p : TreeAtPrices)
    {resolve : Address → Y → OracleComp (treeAtSpec Address Y) (Option (Y × Y))} {K : ℕ}
    (h : ∀ address root, IsChargeBound (resolve address root) p.charge K)
    (s : Skeleton) (addressKey : SkeletonInternalIndex s → Address) (root : Y) :
    IsChargeBound (treeWithProg resolve s addressKey root) p.charge
      ((s.leafCount - 1) * K + (2 * s.leafCount - 1) * p.node) := by
  induction s generalizing root with
  | leaf =>
    refine (?_ : IsChargeBound _ _ (p.node + 0)).mono (by simp)
    exact (isChargeBound_query p .node).bind fun _ => isChargeBound_pure _
  | internal left right ihl ihr =>
    refine (?_ : IsChargeBound _ _ (p.node + (K +
      (((left.leafCount - 1) * K + (2 * left.leafCount - 1) * p.node) +
        (((right.leafCount - 1) * K + (2 * right.leafCount - 1) * p.node) + 0))))).mono
      (le_of_eq ?_)
    · refine (isChargeBound_query p .node).bind fun _ => (h _ _).bind fun r => ?_
      rcases r with _ | ⟨leftRoot, rightRoot⟩
      · exact ((unknownTreeProg_isChargeBound p left).mono (Nat.le_add_left _ _)).bind fun _ =>
          ((unknownTreeProg_isChargeBound p right).mono (Nat.le_add_left _ _)).bind fun _ =>
            isChargeBound_pure _
      · exact (ihl _ _).bind fun _ => (ihr _ _).bind fun _ => isChargeBound_pure _
    · have hl := Skeleton.leafCount_pos left
      have hr := Skeleton.leafCount_pos right
      rw [Skeleton.leafCount_internal,
        show left.leafCount + right.leafCount - 1 =
          1 + (left.leafCount - 1) + (right.leafCount - 1) by omega,
        show 2 * (left.leafCount + right.leafCount) - 1 =
          1 + (2 * left.leafCount - 1) + (2 * right.leafCount - 1) by omega]
      ring

/-- **Running time of the transcript extractor.** Under a price list `p`, on a skeleton with `ℓ`
leaves the extractor runs within `(ℓ - 1) · |log| · p.inspect + (2ℓ - 1) · p.node`: at most one
search of the log per internal vertex, each inspecting every entry at most once, and one build
step per vertex of the output tree. -/
theorem treeAtProg_isChargeBound (p : TreeAtPrices) (view : QueryView Query Address Y)
    (subtree : Skeleton) (addressKey : SkeletonInternalIndex subtree → Address)
    (log : QueryLog Query Y) (root : Y) :
    IsChargeBound (treeAtProg view subtree addressKey log root) p.charge
      ((subtree.leafCount - 1) * log.length * p.inspect +
        (2 * subtree.leafCount - 1) * p.node) := by
  rw [Nat.mul_assoc]
  exact treeWithProg_isChargeBound p (childrenProg_isChargeBound p view log) subtree addressKey
    root

end RunningTime

end MerkleTreeExtractor
