/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import HashSig.GXMSS.Security.Interval.Auxiliary.MerkleWitnesses
public import HashSigTest.GXMSS.IntervalConstruction

/-!
# Openings at inactive epochs: examples

The height-three interval `[2, 4]` has frontier nodes `(1, 0)`, `(0, 5)` and `(1, 3)`. On the trace
instance, which records every hash call, the tests evaluate the digest an opening reaches at its
frontier node and the pair hashed there, for a left and a right child and for a frontier node
that is a leaf, and check which openings give a preimage of the filler.

The trace instance has no collisions. The collision tests use a variant whose pair hash at height
two forgets its inputs, so that an opening with a wrong digest at the frontier node `(1, 0)` still
recovers the root, and check the height, the address and the order of the collision found.
-/

public section

namespace GXMSS.IntervalMerkleWitnessesTest

open GXMSS.IntervalMerkle GXMSS.Interval.MerkleWitnesses GXMSS.IntervalConstructionProbe

/-- The endpoint vectors of the construction tests. -/
abbrev ends : Fin 8 → Fin 1 → List ℕ := IntervalConstructionProbe.endpoints

/-- The trace instance at height three. -/
abbrev trace := ChainProbe.traceInstance 3 3

/-! ## The digest at the frontier node and the pair hashed there -/

/-- An opening path whose entries are told apart by their tags. -/
def path : Fin 3 → List ℕ := ![[7], [8], [9]]

/-- Epoch zero is the left leaf under the frontier node `(1, 0)`: the leaf hash comes first. -/
example : openingFrontierDigest trace active () 0 (ends 0) path =
    [90, 2000, 0, 0, 7, 3000, 1, 0] := by decide

/-- Epoch one is the right leaf under the same node: the path entry comes first. -/
example : openingFrontierDigest trace active () 1 (ends 1) path =
    [7, 91, 2000, 0, 1, 3000, 1, 0] := by decide

/-- Epoch seven lies under the frontier node `(1, 3)`. -/
example : openingFrontierDigest trace active () 7 (ends 7) path =
    [7, 97, 2000, 0, 7, 3000, 1, 3] := by decide

/-- The frontier node of epoch five is the leaf itself: no path entry is used. -/
example : openingFrontierDigest trace active () 5 (ends 5) path = [95, 2000, 0, 5] := by
  decide

example : openingFrontierPair trace active () 0 (ends 0) path = ([90, 2000, 0, 0], [7]) := by
  decide

example : openingFrontierPair trace active () 1 (ends 1) path = ([7], [91, 2000, 0, 1]) := by
  decide

/-- The digest at a frontier node above the leaves is the pair hash of `openingFrontierPair` at
the node's own address. -/
example : openingFrontierDigest trace active () 7 (ends 7) path =
    trace.nodeHash () 1 3 [7] [97, 2000, 0, 7] :=
  openingFrontierDigest_eq_nodeHash trace active () 7 (by decide) (by decide) (ends 7) path

/-- The same at a left child, at the address `(1, 0)`. -/
example : openingFrontierDigest trace active () 0 (ends 0) path =
    trace.nodeHash () 1 0 [90, 2000, 0, 0] [7] :=
  openingFrontierDigest_eq_nodeHash trace active () 0 (by decide) (by decide) (ends 0) path

/-! ## Preimages of the filler -/

/-- Fillers that store, at each frontier node, the digest the opening `(ends e, path)`
reaches there from epoch zero, five or seven. -/
def openedFillers : Fillers active (List ℕ) := fun node =>
  if node.val.1.val = 0 then [95, 2000, 0, 5]
  else if node.val.2.val = 0 then [90, 2000, 0, 0, 7, 3000, 1, 0]
  else [7, 97, 2000, 0, 7, 3000, 1, 3]

example : openingFrontierPreimage trace active () openedFillers 0 (by decide) (ends 0) path =
    some (.inr ([90, 2000, 0, 0], [7])) := by decide

example : openingFrontierPreimage trace active () openedFillers 7 (by decide) (ends 7) path =
    some (.inr ([7], [97, 2000, 0, 7])) := by decide

/-- At a frontier node that is a leaf the preimage is the endpoint vector. -/
example : openingFrontierPreimage trace active () openedFillers 5 (by decide) (ends 5) path =
    some (.inl (ends 5)) := by decide

/-- The opening from epoch one reaches another digest at the node `(1, 0)`. -/
example : openingFrontierPreimage trace active () openedFillers 1 (by decide) (ends 1) path =
    none := by decide

/-- Against the fillers of the construction tests no digest matches. -/
example : openingFrontierPreimage trace active () fillers 0 (by decide) (ends 0) path =
    none := by decide

/-- The returned pair hashes to the filler at the frontier node's address. -/
example : trace.nodeHash () 1 0 [90, 2000, 0, 0] [7] =
    openedFillers (frontierOf active 0 (by decide)) :=
  (openingFrontierPreimage_sound trace active () openedFillers 0 (by decide) (ends 0) path
    (.inr ([90, 2000, 0, 0], [7])) (by decide)).2

/-- The returned vector hashes to the filler at the leaf. -/
example : trace.leafHash () 5 (ends 5) = openedFillers (frontierOf active 5 (by decide)) :=
  (openingFrontierPreimage_sound trace active () openedFillers 5 (by decide) (ends 5) path
    (.inl (ends 5)) (by decide)).2

/-- A pair is no preimage at a leaf, and a vector none above the leaves. -/
example : ¬ IsFrontierPreimage trace active () openedFillers 5 (by decide)
    (.inr ([90, 2000, 0, 0], [7])) := by
  rintro ⟨h, -⟩
  revert h
  decide

example : ¬ IsFrontierPreimage trace active () openedFillers 0 (by decide)
    (.inl (ends 0)) := by
  rintro ⟨h, -⟩
  revert h
  decide

/-! ## Collisions above the frontier node -/

/-- The trace instance, except that the pair hash at height two forgets its two inputs. -/
def lossy : HashInstance Unit ChainProbe.TraceTweak ChainProbe.TraceInput
    ChainProbe.TraceDigest 3 3 1 :=
  { trace with
    thf := {
      seedGen := pure ()
      eval := fun pp t x => match t with
        | .inr (2, i) => [3000, 2, i]
        | _ => trace.thf.eval pp t x } }

/-- The root of the tree with fillers under the lossy hash. -/
def lossyRoot : List ℕ := [3000, 2, 0, 3000, 2, 1, 3000, 3, 0]

example : root lossy active () ends fillers = lossyRoot := by decide

/-- An endpoint vector that is not the one of the tree. -/
def five : Fin 1 → List ℕ := fun _ => [5]

/-- An opening at epoch zero whose digest at `(1, 0)` is not the filler `[9100]`, and whose last
entry is the sibling `(2, 1)` of the tree. -/
def forged : Fin 3 → List ℕ := ![[7], [8], [3000, 2, 1]]

example : lossy.recoverRoot () 0 five forged = lossyRoot := by decide

/-- The collision is one level above the frontier node, at `(2, 0)`: the first pair holds the
filler at `(1, 0)` and the root of the subtree `(1, 1)`, in that order, and the second pair is the
one the forged opening hashes there. -/
example : findAboveFrontier lossy active () ends fillers 0 five forged =
    some (1, ([9100], [92, 2000, 0, 2, 93, 2000, 0, 3, 3000, 1, 1]),
      ([5, 2000, 0, 0, 7, 3000, 1, 0], [8])) := by decide

/-- `findAboveFrontier_oriented_sound` applies to the forged opening. -/
example : ∃ (q : ℕ) (second : List ℕ × List ℕ) (_ : 0 < q) (_ : frontierLevel active 0 + q ≤ 3),
    findAboveFrontier lossy active () ends fillers 0 five forged =
      some (q, (subtreeRoot lossy active () ends fillers (frontierLevel active 0 + q - 1)
          (2 * (0 / 2 ^ (frontierLevel active 0 + q))),
        subtreeRoot lossy active () ends fillers (frontierLevel active 0 + q - 1)
          (2 * (0 / 2 ^ (frontierLevel active 0 + q)) + 1)), second) := by
  obtain ⟨q, second, hq, hle, hfind, -⟩ := findAboveFrontier_oriented_sound lossy active ()
    ends fillers 0 (by decide) five forged (by decide) (by decide)
  exact ⟨q, second, hq, hle, hfind⟩

/-- On the trace instance the same opening does not recover the root, and the search finds
nothing. -/
example : trace.recoverRoot () 0 five forged ≠ expectedRoot := by decide

example : findAboveFrontier trace active () ends fillers 0 five forged = none := by decide

/-- At epoch five the frontier node is the leaf `(0, 5)`, and the opening's leaf hash is not the
filler `[9005]`. The collision is two levels up, at `(2, 1)`: the first pair holds the root of
the subtree `(1, 2)` and the filler at `(1, 3)`. -/
def forgedFive : Fin 3 → List ℕ := ![[9005], [9103], [3000, 2, 0]]

example : lossy.recoverRoot () 5 (ends 5) forgedFive = lossyRoot := by decide

example : findAboveFrontier lossy active () ends fillers 5 (ends 5) forgedFive =
    some (2, ([94, 2000, 0, 4, 9005, 3000, 1, 2], [9103]),
      ([9005, 95, 2000, 0, 5, 3000, 1, 2], [9103])) := by decide

/-- At epoch seven the path runs through the right child `(1, 3)` of `(2, 1)`: the digest the
opening reaches there is the second component of the pair it hashes. -/
def forgedSeven : Fin 3 → List ℕ := ![[7], [8], [3000, 2, 0]]

example : lossy.recoverRoot () 7 five forgedSeven = lossyRoot := by decide

example : findAboveFrontier lossy active () ends fillers 7 five forgedSeven =
    some (1, ([94, 2000, 0, 4, 9005, 3000, 1, 2], [9103]),
      ([8], [7, 5, 2000, 0, 7, 3000, 1, 3])) := by decide

/-- An opening that reaches the filler at the frontier node and carries the tree's own digests
above it gives no collision, even under the lossy hash. -/
example : findAboveFrontier lossy active () ends openedFillers 0 (ends 0)
    ![[7], [92, 2000, 0, 2, 93, 2000, 0, 3, 3000, 1, 1], [3000, 2, 1]] = none := by decide

end GXMSS.IntervalMerkleWitnessesTest
