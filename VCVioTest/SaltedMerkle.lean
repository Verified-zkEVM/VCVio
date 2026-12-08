/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.CryptoFoundations.MerkleTree.Salted.Commutativity
public import VCVio.CryptoFoundations.MerkleTree.Salted.Extraction

/-!
# Tests for salted Merkle trees

Toy instances of Chiesa, Di, Hu and Zheng, ePrint 2025/2166, Definition 8.2, with one-bit labels,
messages and salts and tagged oracle inputs:

* depth `d = 0`, where an opening lists at most one distinct pair;
* an honest commitment for an explicit hash function, opened and checked by evaluation;
* `MTExtract` evaluated on a small explicit database;
* the P2 error bound at two output sizes, sharp P3, and the seven-cell extraction bound.
-/

public section

namespace VCVioTest.SaltedMerkleCanary

open SaltedMerkle Quantum MerkleTreeHashing BinaryTree OracleSpec

/-- Tagged inputs: node inputs on the left, leaf inputs `(m, γ)` on the right. -/
abbrev X := (Bool × Bool) ⊕ (Bool × Bool)

/-- The tagged encoding. -/
def enc : QueryEncoding X Unit Unit (Bool × Bool) Bool where
  node _ := Sum.inl
  leaf _ := Sum.inr
  node_injective _ := Sum.inl_injective
  leaf_injective _ := Sum.inr_injective

/-! ## Depth `0` -/

/-- At depth `0`, the one opening lists at most `2 · 1 - 1 = 1` distinct pair. -/
example (rt : Bool) (ans : PartialVec 1 Bool) (td : Td Bool Bool 0) (log : QueryLog (X →ₒ Bool))
    (h : pairs enc 0 rt ans (opening 0 ans.dom td) = some log) : log.length ≤ 1 :=
  length_pairs_opening_le enc rt ans _ td log h

/-! ## The extraction cell bound -/

/-- The depth-two extraction bound is seven cells, while arbitrary paths allow twelve. -/
example : 2 * 2 ^ 2 - 1 = 7 ∧ (nonadaptiveCheck enc 2).qVC 4 = 12 := by decide

/-- The seven-cell bound applies to every proof read from one depth-two trapdoor. -/
example (rt : Bool) (ans : PartialVec 4 Bool) (td : Td Bool Bool 2) (log : QueryLog (X →ₒ Bool))
    (h : pairs enc 2 rt ans (opening 2 ans.dom td) = some log) : log.length ≤ 7 :=
  length_pairs_opening_le enc rt ans _ td log h

/-! ## The P2 error bound

`comErrorBound` with no prior calls, at three and at ninety-seven hash outputs, where the universal
cap and the constant-24 estimate are active. These fail if its formula changes. The encoding `enc3`
defined here also serves the P3 section. -/

/-- A tagged encoding with three possible hash outputs. -/
def enc3 :
    QueryEncoding ((ZMod 3 × ZMod 3) ⊕ (Bool × Bool)) Unit Unit (Bool × Bool) (ZMod 3) where
  node _ := Sum.inl
  leaf _ := Sum.inr
  node_injective _ := Sum.inl_injective
  leaf_injective _ := Sum.inr_injective

noncomputable local instance :
    OracleSpec.UniformAnswerMeasure (((ZMod 3 × ZMod 3) ⊕ (Bool × Bool)) →ₒ ZMod 3) :=
  OracleSpec.UniformAnswerMeasure.ofFiniteNonempty _

local instance : LinearOrder (ZMod 3) := inferInstanceAs (LinearOrder (Fin 3))

/-- The checked-read clause of P2 charges a read at an outcome-dependent address `c` against the
same budget as an extraction, `SaltedMerkle.comErrorBound`. This is the only check that
`SaltedMerkle.readComError_le` holds when the address depends on the outcome. -/
example {Z : Type} [Fintype Z] [DecidableEq Z] [AddGroup Z]
    (code : TpDCode 2 (DmOf (fun i ↦ 2 ^ (![0, 2] i)) Bool
      fun i ↦ Td (ZMod 3) Bool (![0, 2] i)) Z)
    (s : ℕ) {A Env : QReg} {α : Type}
    (r : QuantumComp₂ LocalSig.instruments.{0}
      (mixedExtSpec 2 ((ZMod 3 × ZMod 3) ⊕ (Bool × Bool)) (ZMod 3) (ZMod 3) Z) A
      (ReadComOut 2 (ZMod 3) Z Env) α)
    (ρ : SubState A) (c : α → Fin 2 × ((ZMod 3 × ZMod 3) ⊕ (Bool × Bool)))
    (hr : r.IsTotalQueryBound s) :
    readComError (compressedVCOracle 2 _ _) (multiExtract enc3 ![0, 2]) code r ρ c ≤
        SaltedMerkle.comErrorBound (Y := ZMod 3) s :=
  SaltedMerkle.readComError_le enc3 ![0, 2] code s r ρ c hr

/-- The universal cap is active for three possible hash outputs. -/
example : SaltedMerkle.comErrorBound (Y := ZMod 3) 0 = 4 := by
  norm_num [SaltedMerkle.comErrorBound, ZMod.card]
  norm_num [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le]

/-- With 97 outputs and no prior calls the constant-24 estimate is active. -/
example : SaltedMerkle.comErrorBound (Y := ZMod 97) 0 = 24 / 97 := by
  norm_num [SaltedMerkle.comErrorBound, ZMod.card]
  rw [← div_eq_mul_inv, min_eq_right]
  norm_num [ENNReal.div_le_iff]

/-! ## Sharp P3 -/

/-- At depth zero, checked P3 still charges the single leaf cell per opening. -/
example {Z : Type} [Fintype Z] [DecidableEq Z] [AddGroup Z]
    (code : TpDCode 2 (DmOf (fun _ ↦ 2 ^ 0) Bool fun _ ↦ Td (ZMod 3) Bool 0) Z) :
    ExtractionCorrect.{0, 0} (fun _ : Fin 2 ↦ (scheme enc3 0).toVectorCommitment)
      (compressedVCOracle 2 ((ZMod 3 × ZMod 3) ⊕ (Bool × Bool)) (ZMod 3))
      (multiExtract enc3 (fun _ ↦ 0)) code
      (fun _ _ _ n ↦ ENNReal.ofReal (1 - (1 - (3 : ℝ)⁻¹) ^ (2 * n * 1))) :=
  extractionCorrect_uniformDepth enc3 0 code

/-- P3 for two depth-two trees uses seven cells per opening, with exponent `14n`. -/
example {Z : Type} [Fintype Z] [DecidableEq Z] [AddGroup Z]
    (code : TpDCode 2 (DmOf (fun _ ↦ 2 ^ 2) Bool fun _ ↦ Td (ZMod 3) Bool 2) Z) :
    ExtractionCorrect.{0, 0} (fun _ : Fin 2 ↦ (scheme enc3 2).toVectorCommitment)
      (compressedVCOracle 2 ((ZMod 3 × ZMod 3) ⊕ (Bool × Bool)) (ZMod 3))
      (multiExtract enc3 (fun _ ↦ 2)) code
      (fun _ _ _ n ↦ ENNReal.ofReal (1 - (1 - (3 : ℝ)⁻¹) ^ (2 * n * 7))) :=
  extractionCorrect_uniformDepth enc3 2 code

/-- One depth-one opening with three possible outputs has exact bound `1 - (2/3)^6`. -/
example : SaltedMerkle.extractErrorBound (Y := ZMod 3) 2 1 = ENNReal.ofReal (665 / 729) := by
  norm_num [SaltedMerkle.extractErrorBound, ZMod.card]

/-- Checking no openings incurs zero extraction error. -/
example (L : ℕ) : SaltedMerkle.extractErrorBound (Y := ZMod 3) L 0 = 0 := by
  simp [SaltedMerkle.extractErrorBound]

/-! ## An honest commitment, opened and checked -/

/-- A hash function that tells nodes and leaves apart and is not symmetric in its arguments. -/
def H : X → Bool
  | .inl (a, b) => a && !b
  | .inr (m, γ) => m != γ

/-- The committed message `(true, false)`. -/
def msg : Fin 2 → Bool := ![true, false]

/-- The salts `(false, false)`. -/
def salts : Fin 2 → Bool := ![false, false]

/-- The leaf labels are `H (true, false) = true` and `H (false, false) = false`, and the root is
`H (true, false) = true`. -/
example : (honestTree enc 1 H msg salts).1 = true := by decide

/-- The honest opening of both positions passes the check. -/
example : (nonadaptiveCheck enc 1).checkOn (fun x ↦ some (H x)) (honestTree enc 1 H msg salts).1
    (PartialVec.restrict msg Finset.univ)
    (opening 1 Finset.univ (honestTree enc 1 H msg salts).2) = true := by decide

/-- A wrong answer is rejected. -/
example : (nonadaptiveCheck enc 1).checkOn (fun x ↦ some (H x)) (honestTree enc 1 H msg salts).1
    (PartialVec.restrict ![false, false] Finset.univ)
    (opening 1 Finset.univ (honestTree enc 1 H msg salts).2) = false := by decide

/-! ## Extraction from an explicit database -/

/-- The database of the honest tree above: the two leaf queries and the root query. -/
def D : Database X Bool
  | .inr (true, false) => some true
  | .inr (false, false) => some false
  | .inl (true, false) => some true
  | _ => none

/-- `MTExtract(true, D)` recovers the message and the salts. -/
example : (extract enc 1 true D).1 = ![some true, some false] := by decide

example : (extract enc 1 true D).2.1 = ![some false, some false] := by decide

/-- The extracted labels: the root, then the leaf labels. -/
example : (extract enc 1 true D).2.2.get
    (SkeletonLeafIndex.perfectEquiv 1 0).toNodeIndex = some true ∧
    (extract enc 1 true D).2.2.get
      (SkeletonLeafIndex.perfectEquiv 1 1).toNodeIndex = some false := by
  decide

/-- From the root `false`, which has no node-shaped preimage in `D` (its only preimage is the leaf
input `(false, false)`), nothing is extracted. -/
example : (extract enc 1 false D).1 = fun _ ↦ none := by decide

/-- An entry whose output is the root can change the extraction: after adding
`(false, true) ↦ true`, the root `true` has the lexicographically first preimage `(false, true)`,
and the leaves swap. -/
example : (extract enc 1 true (Function.update D (.inl (false, true)) (some true))).1 =
    ![some false, some true] := by decide

/-! ## Typed perfect trees and prescribed checks

Layouts and orders, by evaluation: where trapdoors store labels, which bit `perfectEquiv` reads
first, the order in which `pairs` and `leafLog` list queries, and the checks that reject an absent
salt, a swapped sibling or an out-of-domain entry. Each fails if that layout, order or rejection
changes. -/

/-- The depth-zero trapdoor stores its only leaf at the root. -/
example : (honestTree enc 0 H (fun _ => true) (fun _ => false)).2.2 =
    FullData.leaf (some true) := rfl

/-- Depth-one labels are stored in the shared typed tree representation. -/
example : (honestTree enc 1 H msg salts).2.2 =
    FullData.internal (some true) (.leaf (some true)) (.leaf (some false)) := rfl

/-- Index zero selects the left child and index one the right child. -/
example : SkeletonLeafIndex.perfectEquiv 1 0 = .ofLeft .ofLeaf ∧
    SkeletonLeafIndex.perfectEquiv 1 1 = .ofRight .ofLeaf := ⟨rfl, rfl⟩

/-- The high bit is read first at depth two. -/
example : SkeletonLeafIndex.perfectEquiv 2 1 = .ofLeft (.ofRight .ofLeaf) ∧
    SkeletonLeafIndex.perfectEquiv 2 2 = .ofRight (.ofLeft .ofLeaf) := ⟨rfl, rfl⟩

/-- Leaf data transported across the public equivalence recovers the original message. -/
example (i : Fin 2) :
    (LeafData.ofFun (Skeleton.perfect 1)
      (fun j => msg ((SkeletonLeafIndex.perfectEquiv 1).symm j))).get
        (SkeletonLeafIndex.perfectEquiv 1 i) = msg i := by simp

/-- An absent salt prevents an answered leaf from opening. -/
example : checkOn enc 1 (fun x => some (H x)) true (PartialVec.restrict msg {0})
    (opening 1 {0} ((fun _ => none), (honestTree enc 1 H msg salts).2.2)) = false := by
  decide

/-- Swapping the path label and sibling falsifies the prescribed root check. -/
example : checkOn enc 1 (fun x => some (H x)) true (PartialVec.restrict msg {0})
    ![some ⟨false, ⟨[(false, true)], rfl⟩⟩, none] = false := by decide

/-- An entry outside the answer domain is rejected even when its hash checks are honest. -/
example : pairs enc 1 true (PartialVec.restrict msg {0})
    (opening 1 Finset.univ (honestTree enc 1 H msg salts).2) = none := by decide

/-- A singleton opening queries the leaf before its parent. -/
example : pairs enc 1 true (PartialVec.restrict msg {0})
    (opening 1 {0} (honestTree enc 1 H msg salts).2) =
    some [⟨enc.leaf () (true, false), true⟩, ⟨enc.node () (true, false), true⟩] := by decide

/-- At depth two the leaf comes first, followed by the root and then its child. -/
example : leafLog enc true (0 : Fin 4) false
    ⟨false, ⟨[(true, false), (false, true)], rfl⟩⟩ =
    [⟨enc.leaf () (false, false), false⟩, ⟨enc.node () (true, false), true⟩,
      ⟨enc.node () (false, true), true⟩] := by decide

/-- Right edges preserve sibling orientation after placing the leaf first. -/
example : leafLog enc true (3 : Fin 4) false
    ⟨false, ⟨[(true, false), (false, true)], rfl⟩⟩ =
    [⟨enc.leaf () (false, false), false⟩, ⟨enc.node () (false, true), true⟩,
      ⟨enc.node () (true, false), true⟩] := by decide

/-- Two openings share the root pair; deduplication keeps it only once. -/
example : pairs enc 1 true (PartialVec.restrict msg Finset.univ)
    (opening 1 Finset.univ (honestTree enc 1 H msg salts).2) =
    some [⟨enc.leaf () (true, false), true⟩, ⟨enc.leaf () (false, false), false⟩,
      ⟨enc.node () (true, false), true⟩] := by decide

/-- An extracted empty table knows the claimed root, unlike the repeated-index bottom. -/
example : (extract enc 0 true Database.empty).2.2.getRootValue = some true ∧
    (tdBot : Td Bool Bool 0).2.getRootValue = none := ⟨rfl, rfl⟩

/-- With an empty answer domain, the empty opening has no checks. -/
example : pairs enc 0 true (fun _ => none) (opening 0 ∅ tdBot) = some [] := by decide

/-! ## Overlapping oracle roles and ordered collisions

Each role reaches the oracle through its own encoding. When the leaf and node encodings coincide,
both roles read the same database cell, and on a table with a collision the extractor takes the
least candidate in either role. These fail if `queryImpl` routes a role or orders the children
differently, or if the extractor's resolution or ordering changes. -/

/-- Leaf and node encodings have identical ranges. -/
def overlapEnc : QueryEncoding (Bool × Bool) Unit Unit (Bool × Bool) Bool where
  leaf _ := id
  node _ := id
  leaf_injective _ := Function.injective_id
  node_injective _ := Function.injective_id

/-- Each role queries the oracle at its own encoding, with node children in order: under the tagged
encoding a leaf query is `.inr` of its payload and a node query is `.inl` of its two children. This
fails if `QueryEncoding.encodeQuery` swaps the children or routes a role through the other
encoding. -/
example : enc.queryImpl (.leaf () (true, false)) = (X →ₒ Bool).query (.inr (true, false)) ∧
    enc.queryImpl (.node () true false) = (X →ₒ Bool).query (.inl (true, false)) :=
  ⟨rfl, rfl⟩

/-- A single supported input serves both roles. -/
def overlapD : Database (Bool × Bool) Bool
  | (false, true) => some true
  | _ => none

/-- Node recovery and leaf recovery read the same database cell. -/
example : MerkleTreeExtractor.resolvePair (overlapEnc.node ()) overlapD true = some (false, true) ∧
    MerkleTreeExtractor.resolvePair (overlapEnc.leaf ()) overlapD true = some (false, true) := by
  decide

/-- The shared cell supplies a child pair and the payload of the reached right leaf. -/
example : (extract overlapEnc 1 true overlapD).1 = ![none, some false] ∧
    (extract overlapEnc 1 true overlapD).2.1 = ![none, some true] := by decide

/-- A collisionful table presents two candidates in each role. -/
def collisionD : Database (Bool × Bool) Bool
  | (false, true) | (true, false) => some true
  | _ => none

/-- Candidate ordering chooses `(false, true)` in both roles despite the collision. -/
example : MerkleTreeExtractor.resolvePair (overlapEnc.node ()) collisionD true =
    some (false, true) ∧
    MerkleTreeExtractor.resolvePair (overlapEnc.leaf ()) collisionD true =
      some (false, true) := by decide

/-- Depth-zero extraction uses the same least leaf candidate. -/
example : (extract overlapEnc 0 true collisionD).1 = ![some false] ∧
    (extract overlapEnc 0 true collisionD).2.1 = ![some true] := by decide

/-- The collision is real: distinct actual inputs have the same response. -/
example : collisionD (false, true) = some true ∧ collisionD (true, false) = some true ∧
    (false, true) ≠ (true, false) := by decide

/-! ## Randomized algorithms in the general interface

Commitments whose algorithms sample coins fit the general interface, and its completeness
experiment passes the opened proof to `Check`. `coinVC`, whose check ignores its coin on honest
proofs, is perfectly complete against every oracle function, and a variant that always tosses its
coin is not. These fail if the interface stops admitting randomized algorithms, or if
`completenessExp` changes what `Check` receives or how its coins enter. -/

/-- A toy commitment whose `Open` appends a fresh, ignored coin and whose `Check` tosses a coin on
a malformed proof. Neither algorithm is deterministic, and the general interface holds it. -/
def coinVC : VectorCommitment Bool Bool Bool Unit Unit (Bool × Bool) 1 where
  commit _ := pure ((), ())
  opening _ _ := do
    let b ← $ᵗ Bool
    pure (true, b)
  check _ _ pf := if pf.1 then pure true else OracleComp.liftComp ($ᵗ Bool) _

/-- The toy commitment is perfectly complete against every oracle function, hence for every oracle
distribution. -/
theorem coinVC_perfectlyCompleteForAll : coinVC.PerfectlyCompleteForAll := by
  intro H m Q b hb
  revert hb
  simp [VectorCommitment.completenessExp, coinVC]

/-- The same commitment with a `Check` that tosses its coin on every proof. -/
def coinTossVC : VectorCommitment Bool Bool Bool Unit Unit (Bool × Bool) 1 where
  commit _ := pure ((), ())
  opening _ _ := do
    let b ← $ᵗ Bool
    pure (true, b)
  check _ _ _ := OracleComp.liftComp ($ᵗ Bool) _

/-- A check that tosses its coin on an honest proof can reject it, so `coinTossVC` is not perfectly
complete: against the oracle that always answers `true`, the experiment can return `false`. -/
theorem not_coinTossVC_perfectlyCompleteForAll : ¬ coinTossVC.PerfectlyCompleteForAll := by
  intro h
  exact Bool.false_ne_true (h (fun _ ↦ true) (fun _ ↦ true) ∅ false
    (by simp [VectorCommitment.completenessExp, coinTossVC, VectorCommitment.fixedOracleImpl,
      QueryImpl.simulateQ_add_liftM_left, simulateQ_id']))

/-! ## Universe canaries -/

/-- Pairs of tuples with commitments and decommitments in different universes are finite. -/
example : Fintype (TpICD 2 (ULift.{1} Bool) fun _ ↦ ULift.{2} Bool) := inferInstance

/-- A multi-extractor with commitments, decommitments and states in three nonzero universes. -/
example : MultiExtractor 2 (ULift.{1} Bool) (fun _ ↦ ULift.{2} Bool) (ULift.{3} Unit) :=
  ⟨fun _ _ _ ↦ ⟨true⟩⟩

/-- The tagged encoding with every type lifted to a nonzero universe. -/
def encU : QueryEncoding (ULift.{1} X) Unit Unit
    (ULift.{3} Bool × ULift.{4} Bool) (ULift.{2} Bool) where
  node _ c := ⟨enc.node () (c.1.down, c.2.down)⟩
  leaf _ p := ⟨enc.leaf () (p.1.down, p.2.down)⟩
  node_injective _ := by
    rintro ⟨⟨a⟩, ⟨b⟩⟩ ⟨⟨c⟩, ⟨e⟩⟩ h
    simp_all [enc]
  leaf_injective _ := by
    rintro ⟨⟨a⟩, ⟨b⟩⟩ ⟨⟨c⟩, ⟨e⟩⟩ h
    simp_all [enc]

/-- `MTMultiExtract` over the lifted encoding is an admissible multi-extractor. -/
example : (multiExtract encU (k := 2) fun _ ↦ 1).Admissible fun _ ↦ (fun _ ↦ none, tdBot) :=
  multiExtract_admissible encU _

/-- An encoding with labels and salts in `Type 1`, oracle inputs in `Type 2` and messages in
`Type 3`. -/
def encY : QueryEncoding (ULift.{2} X) Unit Unit
    (ULift.{3} Bool × ULift.{1} Bool) (ULift.{1} Bool) where
  node _ c := ⟨enc.node () (c.1.down, c.2.down)⟩
  leaf _ p := ⟨enc.leaf () (p.1.down, p.2.down)⟩
  node_injective _ := by
    rintro ⟨⟨a⟩, ⟨b⟩⟩ ⟨⟨c⟩, ⟨e⟩⟩ h
    simp_all [enc]
  leaf_injective _ := by
    rintro ⟨⟨a⟩, ⟨b⟩⟩ ⟨⟨c⟩, ⟨e⟩⟩ h
    simp_all [enc]

/-- `commitTree` with labels and salts in `Type 1`, answered by a fixed function, gives the
honest root and trapdoor. -/
example (H : ULift.{2} X → ULift.{1} Bool) (msg : Fin (2 ^ 1) → ULift.{3} Bool)
    (γ : Fin (2 ^ 1) → ULift.{1} Bool) :
    simulateQ ⟨fun x ↦ (pure (H x) : Id (ULift.{1} Bool))⟩ (commitTree encY 1 msg γ) =
      pure (honestTree encY 1 H msg γ) :=
  simulateQ_commitTree encY 1 H msg γ

/-- An encoding whose oracle input type `X` lives in `Type 1`; the answers and salts are bits. -/
def encX : QueryEncoding (ULift.{1} X) Unit Unit (ULift.{2} Bool × Bool) Bool where
  node _ c := ⟨enc.node () c⟩
  leaf _ p := ⟨enc.leaf () (p.1.down, p.2)⟩
  node_injective _ := fun _ _ h ↦ (enc.node_injective ()) (congrArg ULift.down h)
  leaf_injective _ := by
    rintro ⟨⟨a⟩, b⟩ ⟨⟨c⟩, e⟩ h
    simp_all [enc]

/-- The salted Merkle scheme over an oracle with inputs in `Type 1` and messages in `Type 2` is
perfectly complete for every oracle distribution. -/
example (D : MeasureTheory.Measure (ULift.{1} X → Bool))
    [MeasureTheory.IsProbabilityMeasure D] :
    (scheme (Msg := ULift.{2} Bool) encX 1).toVectorCommitment.PerfectlyComplete D :=
  perfectlyComplete_toVectorCommitment encX 1 D

/-! ## Half-preimages over an infinite oracle domain -/

/-- The tagged encoding into an oracle domain with an unused infinite summand. -/
def encN : QueryEncoding (X ⊕ ℕ) Unit Unit (Bool × Bool) Bool where
  node _ c := .inl (enc.node () c)
  leaf _ p := .inl (enc.leaf () p)
  node_injective _ := Sum.inl_injective.comp (enc.node_injective ())
  leaf_injective _ := Sum.inl_injective.comp (enc.leaf_injective ())

/-- `|HP(D)| ≤ 2 |dom D|` for a database with finite support over the infinite domain `X ⊕ ℕ`. -/
example (D : Database (X ⊕ ℕ) Bool) (hD : {x | D x ≠ none}.Finite) :
    (halfPreimages encN D).ncard ≤ 2 * {x | D x ≠ none}.ncard :=
  ncard_halfPreimages_le encN D hD

end VCVioTest.SaltedMerkleCanary
