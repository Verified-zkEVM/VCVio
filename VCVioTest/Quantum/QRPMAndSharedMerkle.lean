/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import VCVio.CryptoFoundations.VectorCommitment.Identity
public import VCVio.CryptoFoundations.MerkleTree.Unsalted.Defs
public import VCVio.Quantum.VC.SharedOracle
public import VCVio.Quantum.VC.Merkle.SharedMultiExtractable
public import VCVio.Quantum.Oracle.Permutation.Database
public import VCVio.Quantum.Oracle.Permutation.Model
public import VCVio.Quantum.Oracle.Permutation.Compressed
public import VCVio.Quantum.Oracle.Permutation.Commutator
public import VCVio.Quantum.Oracle.Permutation.DuplexStateRestoration
public import VCVio.Quantum.VC.Merkle.PermMultiExtractable

/-!
# Non-vacuity and boundary sanity checks for QRPM and shared-oracle Merkle definitions

This module exercises the open target definitions across `(O1)/(O4)`, `(Q1)`, and `(Q2)` with
complete, `sorry`-free sanity proofs verifying:

1. **(O1 / O4)** `VectorCommitment.identityVC`, `DetVectorCommitment.appendNonadaptive`,
   `UnsaltedMerkle.scheme`, genuinely shape-dependent `RoundShapeRule` (with nontrivial
   `RoundIVSound` and prefix-driven depth changes), non-degenerate `SharedMultiExtractor.Admissible`
   extraction on repeated commitments, boundary values (`t = 0, 1`) and strict `< 1` scaling of
   `sharedMerkleErrors` versus `sharedMerkleErrorsCDHZ`.
2. **(Q1)** Concrete `PermDatabase Bool` algebra, non-monotone `PermDatabase.instability` witness in
   `(0, 1)`, vanishing `permCommutatorSlack` (`→ 0` and `< 1` at `|S| = 2^20`) plus non-triviality
   (`< 1 < 4` for arbitrary universal `c₁, c₂ > 0`), `cpPermOracle` unitarity / inverse symmetry /
   size growth `≤ 1`, `cmDigestReadProjector` completeness, `q = 0` QRPM guessing (`1 / 16 < 1`),
   `cm26SimError` bounds, `kc`-scaling of `permMerkleErrors`, dynamic `PermRoundShapeRule`, and
   multi-block `spongeAbsorbBlocks` / `spongeExtractBlocks` round-trip (`len = 2, 4`) plus `< 1`
   `permSpongeError` up to `Lmax = 500000` (`~4.9e5` IV calls at `|S| = 2^1600, t = 2^58`).
3. **(Q2)** Concrete 3-link `duplexChain` trace, unified state `S` carrying two distinct splits
   (`splitKeccak` and `splitDuplex`), a fully inhabited `DuplexGrindingProtocol` witness (`BadStmt`,
   multiple nonces, nonzero start rates, `IsRBREscapeBounded (2 ^ rBits)⁻¹`), non-bijective function
   evaluation for `q2_duplex_state_restoration_qrom_target`, chain-length invariance between `m = 1`
   and `m = 45`, and `< 1` QRPM & QROM error bounds.
-/

public section

open Quantum VectorCommitment SharedMerkle PermMerkle Matrix OracleSpec BinaryTree
  MerkleTreeHashing
open scoped ENNReal Kronecker

namespace VCVioTest.QRPMAndSharedMerkle

/-- Local linear order on `ZMod 2` (matching `VCVioTest.SaltedMerkle`). -/
local instance : LinearOrder (ZMod 2) := inferInstanceAs (LinearOrder (Fin 2))

private theorem ennrealDivLtOne {a b : ℝ≥0∞} (hb0 : b ≠ 0) (hb : b ≠ ⊤) (h : a < b) :
    a / b < 1 := by
  rw [ENNReal.div_lt_iff (Or.inl hb0) (Or.inl hb), one_mul]
  exact h

/-! ## Section 1: Identity VC, Unsalted Merkle, and Shape-Dependent O4 -/

section SharedMerkleSanity

/-- Simple shared-node encoding over `Bool × Bool × Bool` without leaf salts or domain indices. -/
def boolQueryEncoding : QueryEncoding (Bool × Bool × Bool) Bool Unit Bool Bool where
  leaf _ m := (true, m, m)
  node _ p := (false, p.1, p.2)
  leaf_injective _ _ _ h := by
    cases h
    rfl
  node_injective _ p q h := by
    cases p
    cases q
    cases h
    rfl

theorem identityVC_perfect_example :
    (identityVC (Bool × Bool × Bool) Bool Bool 2).PerfectlyComplete :=
  identityVC_perfectlyComplete

theorem unsaltedMerkle_perfect_example :
    (UnsaltedMerkle.scheme (Msg := Bool) boolQueryEncoding true 1).PerfectlyComplete :=
  UnsaltedMerkle.perfectlyComplete boolQueryEncoding true 1

theorem appendNonadaptive_id_merkle_perfect :
    (DetVectorCommitment.appendNonadaptive
      (identityNonadaptiveCheck (X := Bool × Bool × Bool) (Y := Bool) (Msg := Bool) (ℓ := 2))
      (UnsaltedMerkle.nonadaptiveCheck boolQueryEncoding true 1)).PerfectlyComplete :=
  DetVectorCommitment.appendNonadaptive_perfectlyComplete
    identityVC_perfectlyComplete
    (UnsaltedMerkle.perfectlyComplete boolQueryEncoding true 1)

/-- Concrete tampering test: `identityVC.check` accepts the committed vector and rejects a
flipped bit without any oracle queries. -/
theorem identityVC_check_nontrivial :
    (evalWithAnswerFn (QueryImpl.ofFn (fun _ : Bool × Bool × Bool ↦ false))
      ((identityVC (Bool × Bool × Bool) Bool Bool 2).check
        (fun _ ↦ true) (fun i ↦ some (decide (i = 0))) ()) = false) ∧
    (evalWithAnswerFn (QueryImpl.ofFn (fun _ : Bool × Bool × Bool ↦ false))
      ((identityVC (Bool × Bool × Bool) Bool Bool 2).check
        (fun _ ↦ true) (fun _ ↦ some true) ()) = true) := by
  decide

/-- Shared-node encoding over `ZMod 2 × ZMod 2 × ZMod 2` (with `[Zero (ZMod 2)]`). -/
def zmod2QueryEncoding :
    QueryEncoding (ZMod 2 × ZMod 2 × ZMod 2) Bool Unit (ZMod 2) (ZMod 2) where
  leaf _ m := (1, m, m)
  node _ p := (0, p.1, p.2)
  leaf_injective _ _ _ h := by
    cases h
    rfl
  node_injective _ p q h := by
    cases p
    cases q
    cases h
    rfl

/-- Dynamic `RoundShapeRule` (`k = 2, plainLen = 1, dmax = 2`):
- Position `0` is a 1-leaf (`d = 0`) IV commitment to `stmt : ZMod 2`.
- Position `1` has `hasTree = true` iff round `0` sent plain scalar `1 : ZMod 2`, and
  `depth = 2` when `stmt? = some 1` vs `depth = 1` otherwise. -/
@[expose]
def dynRoundRule : RoundShapeRule 2 1 2 (ZMod 2 × ZMod 2 × ZMod 2) (ZMod 2) (ZMod 2) (ZMod 2) where
  hasTree _stmt? i pre _plain :=
    if _ : i.1 = 0 then true else decide ((pre ⟨0, by omega⟩).1 0 = 1)
  depth stmt? i _pre _plain :=
    if _ : i.1 = 0 then 0 else if stmt? = some 1 then 2 else 1
  depth_le stmt? i _pre _plain _ := by
    split_ifs <;> omega
  hasTree0_indep _ _ _ _ _ := rfl
  depth0_indep _ _ _ _ _ := rfl
  ivExtract cm₀ D :=
    (UnsaltedMerkle.extract zmod2QueryEncoding true 0 cm₀.2 D).1 ⟨0, by norm_num⟩

/-- Statement-IV validity checker for `dynRoundRule`: requires `stmt? = some b` matching the IV
leaf at position `1` (`plainLen`). -/
@[expose]
def dynIVValid (_hk : 1 ≤ 2) (stmt? : Option (ZMod 2)) (_cm₀ : RoundCm (ZMod 2) (ZMod 2) 1)
    (σ₀ : RoundShape 2) (ans₀ : PartialVec (roundLenOf 1 σ₀) (ZMod 2)) : Bool :=
  if hσ : σ₀ = (true, ⟨0, by decide⟩) then
    decide (stmt?.isSome ∧ ans₀ ⟨1, by rw [hσ]; decide⟩ = stmt?)
  else false

/-- `dynRoundRule` satisfies `RoundIVSound` (`0` `sorry`) via `UnsaltedMerkle.extract_binding`.
-/
theorem dynRoundRule_ivSound :
    RoundIVSound zmod2QueryEncoding (fun _ ↦ true) dynRoundRule dynIVValid := by
  intro hk D hcf stmt? cm₀ ans₀ pf₀ hiv hchk
  change dynIVValid hk stmt? cm₀ (true, ⟨0, by decide⟩) ans₀ = true at hiv
  dsimp only [dynIVValid] at hiv
  rw [dite_eq_left rfl] at hiv
  simp only [decide_eq_true_eq] at hiv
  obtain ⟨hsome, hans⟩ := hiv
  change roundCheckOn zmod2QueryEncoding (fun _ ↦ true) ⟨0, hk⟩
      (true, ⟨0, by decide⟩) D cm₀ ans₀ pf₀ = true at hchk
  dsimp only [roundCheckOn] at hchk
  rw [dite_eq_left rfl] at hchk
  simp only [Bool.and_eq_true] at hchk
  have hbind := UnsaltedMerkle.extract_binding zmod2QueryEncoding true hcf hchk.2
  have hag := hbind.1 ⟨0, by norm_num⟩ (stmt?.get hsome)
  have hlen :
      roundLenOf 1 (dynRoundRule.toShapedRule.atFull stmt? (fun _ ↦ cm₀) ⟨0, hk⟩) = 2 := rfl
  have hsplit : DetVectorCommitment.splitRight (ℓ₁ := 1) (ℓ₂ := 2 ^ 0)
      ans₀ ⟨0, by norm_num⟩ = some (stmt?.get hsome) := by
    change ans₀ ⟨1, Nat.lt_of_lt_of_eq (Nat.lt_succ_self 1) hlen.symm⟩ = _
    exact hans.trans (Option.some_get hsome).symm
  have hres := hag hsplit
  dsimp only [RoundShapeRule.toShape, dynRoundRule] at hres ⊢
  exact hres.trans (Option.some_get hsome)

@[expose]
def dynTicTrue : SharedTpIC 2 (RoundCm (ZMod 2) (ZMod 2) 1) :=
  SharedTpIC.full (by omega : 1 ≤ 2) fun _ ↦ (fun _ ↦ 1, 1)

@[expose]
def dynTicFalse : SharedTpIC 2 (RoundCm (ZMod 2) (ZMod 2) 1) :=
  SharedTpIC.full (by omega : 1 ≤ 2) fun _ ↦ (fun _ ↦ 0, 0)

/-- Concrete shape-dependent `SharedMultiExtractor.Admissible` witness on repeated identical
commitments: changing the round-1 plain message or statement IV dynamically flips `hasTree` and
`depth` at position `1` while keeping `prefix_eq` and extracting `some 1` rather than `⊥`. -/
theorem sharedMultiExtract_dynamic_nondegenerate :
    let enc := zmod2QueryEncoding
    let role : Fin 2 → Bool := fun _ ↦ true
    let me := SharedMerkle.multiExtract (plainLen := 1) enc role dynRoundRule
    let H : ZMod 2 × ZMod 2 × ZMod 2 → ZMod 2 := fun x ↦ if x.1 = 1 then x.2.1 else x.2.1 * x.2.2
    let D : Database (ZMod 2 × ZMod 2 × ZMod 2) (ZMod 2) := fun x ↦ some (H x)
    me.Admissible ∧
      (me.extract dynTicTrue D ⟨1, by decide⟩).1 = (true, ⟨2, by decide⟩) ∧
      (me.extract dynTicFalse D ⟨1, by decide⟩).1 = (false, ⟨1, by decide⟩) ∧
      ((me.extract dynTicTrue D ⟨0, by decide⟩).1 = (true, ⟨0, by decide⟩) ∧
        ((UnsaltedMerkle.extract enc true 0 (dynTicTrue.2 ⟨0, by decide⟩).2 D).1
          ⟨0, by decide⟩) = some 1) := by
  dsimp only
  refine ⟨SharedMerkle.multiExtract_admissible _ _ dynRoundRule, rfl, rfl, rfl, ?_⟩
  simp only [dynTicTrue, UnsaltedMerkle.extract, UnsaltedMerkle.extLeaf]
  decide

/-- Boundary cases `t = 0` and `t = 1` of `sharedMerkleErrors`. -/
theorem sharedMerkleErrors_boundary (N kc dmax : ℕ) (wVC wME wRec : ℝ≥0∞) :
    (sharedMerkleErrors N kc dmax).online 0 wVC wME wRec = 0 ∧
    (sharedMerkleErrors N kc dmax).online 1 wVC wME wRec = 0 ∧
    (sharedMerkleErrors N kc dmax).extract 0 wVC wME 0 = 0 ∧
    (sharedMerkleErrors N kc dmax).offline 0 wVC wME 0 = 0 := by
  simp [sharedMerkleErrors, SaltedMerkle.extractErrorBound, SaltedMerkle.merkleOfflineError]

/-- At `N = 10000, kc = 6, t = 2, wVC = 2`, the sharp online bound is strictly in `(0, 1)`,
strictly below the CDHZ constant bound, and grows strictly when `kc` moves from `0` to `6`. -/
theorem sharedMerkleErrors_nontrivial_and_scales :
    0 < (sharedMerkleErrors 10000 6 2).online 2 2 0 0 ∧
    (sharedMerkleErrors 10000 6 2).online 2 2 0 0 < 1 ∧
    (sharedMerkleErrors 10000 0 2).online 2 2 0 0 <
      (sharedMerkleErrors 10000 6 2).online 2 2 0 0 ∧
    sharedMerkleErrors 10000 6 2 ≤ sharedMerkleErrorsCDHZ 10000 6 2 := by
  refine ⟨?_, ?_, ?_, sharedMerkleErrors_le_cdhz (by norm_num) 6 2⟩
  · simp only [sharedMerkleErrors, Nat.reduceSub]
    refine lt_min (by norm_num) (ENNReal.div_pos ?_ (by norm_num))
    norm_num
  · simp only [sharedMerkleErrors, Nat.reduceSub]
    refine min_lt_iff.mpr (Or.inr (ennrealDivLtOne (by norm_num) (by norm_num) ?_))
    norm_num
  · simp only [sharedMerkleErrors, Nat.reduceSub]
    calc min 1 (24 * ((0 : ℕ) + 2 : ℝ≥0∞) * min 2 ↑2 * ↑(1 : ℕ) ^ 2 / 10000)
        ≤ (96 : ℝ≥0∞) / 10000 := by
          have hnum : 24 * ((0 : ℕ) + 2 : ℝ≥0∞) * min 2 ↑2 * ↑(1 : ℕ) ^ 2 / 10000 =
              (96 : ℝ≥0∞) / 10000 := by norm_num
          rw [← hnum]
          exact min_le_right _ _
      _ < min 1 (24 * ((6 : ℕ) + 2 : ℝ≥0∞) * min 2 ↑2 * ↑(1 : ℕ) ^ 2 / 10000) := by
          have hnum : 24 * ((6 : ℕ) + 2 : ℝ≥0∞) * min 2 ↑2 * ↑(1 : ℕ) ^ 2 / 10000 =
              (384 : ℝ≥0∞) / 10000 := by norm_num
          rw [hnum]
          refine lt_min (ennrealDivLtOne (by norm_num) (by norm_num) (by norm_num)) ?_
          exact ENNReal.div_lt_div_right (c := (10000 : ℝ≥0∞)) (by norm_num) (by norm_num)
            (by norm_num)

end SharedMerkleSanity

/-! ## Section 2: QRPM, Commutator Slack, `kc` Scaling, and Multi-Block Sponge (Q1) -/

section QRPMSanity

/-- Non-monotone database labelling on `PermDatabase Bool`: `true` iff `D` maps `false` to
`true`. -/
def piBoolHalf (D : PermDatabase Bool) : Bool :=
  decide (D.apply false = some true)

/-- Non-monotone size-1 database labelling on `PermDatabase (Fin 3)` (`false` at size 0, `true`
at size 1, `false` at size 2). -/
def piSizeEqOne (D : PermDatabase (Fin 3)) : Bool :=
  decide (D.size = 1)

theorem permDatabase_basic_sanity :
    let D0 : PermDatabase Bool := PermDatabase.empty
    let D1 : PermDatabase Bool :=
      D0.insert false true (fun _ _ hx ↦ by cases hx)
    D0.size = 0 ∧ D1.size = 1 ∧ D1.symm.apply true = some false ∧
      D1.symm.apply false = none ∧ D1.symm.symm = D1 := by
  dsimp only
  refine ⟨PermDatabase.size_empty, ?_, ?_, ?_, PermDatabase.symm_symm _⟩
  · rw [PermDatabase.size_insert_of_eq_none (PermDatabase.empty_apply false),
      PermDatabase.size_empty]
  · rw [PermDatabase.symm_apply_eq_some_iff]
    rfl
  · rw [PermDatabase.symm_apply_eq_none_iff]
    intro x
    cases x <;> simp [PermDatabase.apply, PermDatabase.insert, PermDatabase.empty]

/-- Non-vacuity of two-sided `PermDatabase.instability`: `0` at `t = 0`, strictly between `0` and
`1` at `t = 1` (`= 1 / 2`) for `piBoolHalf`, and positive for the non-monotone `piSizeEqOne`. -/
theorem permInstability_nontrivial :
    PermDatabase.instability piBoolHalf 0 = 0 ∧
    PermDatabase.instability piBoolHalf 1 = 1 / 2 ∧
    0 < PermDatabase.instability piSizeEqOne 2 ∧
    PermDatabase.instability piSizeEqOne 2 ≤ 1 := by
  have hempty : (PermDatabase.empty : PermDatabase Bool).size < 1 := by
    simp [PermDatabase.size_empty]
  have hcardEmpty : Fintype.card (PermDatabase.empty : PermDatabase Bool).UnusedOut = 2 := by
    classical
    have heq : (PermDatabase.empty : PermDatabase Bool).UnusedOut ≃ Bool :=
      ⟨Subtype.val, fun y ↦ ⟨y, fun x hx ↦ by cases hx⟩,
        fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
    exact (Fintype.card_congr heq).trans Fintype.card_bool
  have hflip1 : PermDatabase.forwardFlip piBoolHalf PermDatabase.empty false
      (PermDatabase.empty_apply false) = 1 / 2 := by
    classical
    unfold PermDatabase.forwardFlip
    rw [hcardEmpty]
    have hcardF : (Finset.univ.filter fun y : (PermDatabase.empty : PermDatabase Bool).UnusedOut ↦
        piBoolHalf ((PermDatabase.empty : PermDatabase Bool).insert false y.1
          fun x' _ ↦ y.2 x') ≠ piBoolHalf PermDatabase.empty).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨⟨true, fun x hx ↦ by cases hx⟩, ?_⟩
      ext ⟨y, hy⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Finset.mem_singleton,
        Subtype.mk.injEq]
      cases y <;> simp [piBoolHalf, PermDatabase.apply, PermDatabase.insert, PermDatabase.empty]
    convert congrArg (fun a : ℕ ↦ (a : ℝ≥0∞) / 2) hcardF
    norm_num [one_div]
  have hleHalf : ∀ (ψ : PermDatabase Bool → Bool),
      (∀ (x : Bool) (hx : (PermDatabase.empty : PermDatabase Bool).1 x = none),
        (Finset.univ.filter fun y : (PermDatabase.empty : PermDatabase Bool).UnusedOut ↦
          ψ ((PermDatabase.empty : PermDatabase Bool).insert x y.1 fun x' _ ↦ y.2 x') ≠
            ψ PermDatabase.empty).card ≤ 1) →
      PermDatabase.oneSidedInstability ψ 1 ≤ 1 / 2 := by
    intro ψ hψ
    refine iSup_le fun D ↦ iSup_le fun hD ↦ iSup_le fun x ↦ iSup_le fun hx ↦ ?_
    have hD0 : D = PermDatabase.empty := by
      have hs : D.size = 0 := Nat.lt_one_iff.mp hD
      apply Subtype.ext
      funext z
      change D.apply z = (PermDatabase.empty : PermDatabase Bool).apply z
      rw [PermDatabase.empty_apply]
      by_contra hne
      cases hz : D.1 z with
      | none => exact hne hz
      | some y =>
        have hlt := PermDatabase.size_erase_add_one hz
        omega
    subst hD0
    unfold PermDatabase.forwardFlip
    rw [hcardEmpty]
    exact ENNReal.div_le_div_right (by exact_mod_cast hψ x hx) _
  have hInstHalf : PermDatabase.instability piBoolHalf 1 = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · refine max_le (hleHalf piBoolHalf fun x _ ↦ ?_)
        (hleHalf (fun D ↦ piBoolHalf D.symm) fun x _ ↦ ?_)
      · classical
        cases x
        · have hsub : (Finset.univ.filter fun y :
              (PermDatabase.empty : PermDatabase Bool).UnusedOut ↦
              piBoolHalf ((PermDatabase.empty : PermDatabase Bool).insert false y.1
                fun x' _ ↦ y.2 x') ≠ piBoolHalf PermDatabase.empty) ⊆
              {⟨true, fun x' hx' ↦ by cases hx'⟩} := by
            intro ⟨y, hy⟩ hy'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Finset.mem_singleton,
              Subtype.mk.injEq] at hy' ⊢
            cases y
            · simp [piBoolHalf, PermDatabase.apply, PermDatabase.insert, PermDatabase.empty] at hy'
            · rfl
          exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
        · have hle0 : (Finset.univ.filter fun y :
              (PermDatabase.empty : PermDatabase Bool).UnusedOut ↦
              piBoolHalf ((PermDatabase.empty : PermDatabase Bool).insert true y.1
                fun x' _ ↦ y.2 x') ≠ piBoolHalf PermDatabase.empty).card ≤ 0 := by
            rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro ⟨y, _⟩ _ hne
            apply hne
            simp [piBoolHalf, PermDatabase.apply, PermDatabase.insert, PermDatabase.empty]
          exact le_trans hle0 (by norm_num)
      · classical
        cases x
        · have hle0 : (Finset.univ.filter fun y :
              (PermDatabase.empty : PermDatabase Bool).UnusedOut ↦
              piBoolHalf ((PermDatabase.empty : PermDatabase Bool).insert false y.1
                fun x' _ ↦ y.2 x').symm ≠
                piBoolHalf (PermDatabase.empty : PermDatabase Bool).symm).card ≤ 0 := by
            rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro ⟨y, hy⟩ _ hne
            apply hne
            rw [PermDatabase.symm_empty]
            have hneTrue : ((PermDatabase.empty : PermDatabase Bool).insert false y
                fun x' _ ↦ hy x').symm.apply false ≠ some true := by
              intro hsome
              rw [PermDatabase.symm_apply_eq_some_iff] at hsome
              simp [PermDatabase.apply, PermDatabase.insert, PermDatabase.empty] at hsome
            unfold piBoolHalf
            simp only [PermDatabase.empty_apply]
            have hfalse : decide (((PermDatabase.empty : PermDatabase Bool).insert false y
                fun x' _ ↦ hy x').symm.apply false = some true) = false :=
              decide_eq_false hneTrue
            rw [hfalse]
            decide
          exact le_trans hle0 (by norm_num)
        · have hsub : (Finset.univ.filter fun y :
              (PermDatabase.empty : PermDatabase Bool).UnusedOut ↦
              piBoolHalf ((PermDatabase.empty : PermDatabase Bool).insert true y.1
                fun x' _ ↦ y.2 x').symm ≠
                piBoolHalf (PermDatabase.empty : PermDatabase Bool).symm) ⊆
              {⟨false, fun x' hx' ↦ by cases hx'⟩} := by
            intro ⟨y, hy⟩ hy'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Finset.mem_singleton,
              Subtype.mk.injEq] at hy' ⊢
            rw [PermDatabase.symm_empty] at hy'
            cases y
            · rfl
            · exfalso
              apply hy'
              have hneTrue : ((PermDatabase.empty : PermDatabase Bool).insert true true
                  fun x' _ ↦ hy x').symm.apply false ≠ some true := by
                intro hsome
                rw [PermDatabase.symm_apply_eq_some_iff] at hsome
                simp [PermDatabase.apply, PermDatabase.insert, PermDatabase.empty] at hsome
              unfold piBoolHalf
              simp only [PermDatabase.empty_apply]
              have hfalse : decide (((PermDatabase.empty : PermDatabase Bool).insert true true
                  fun x' _ ↦ hy x').symm.apply false = some true) = false :=
                decide_eq_false hneTrue
              rw [hfalse]
              decide
          rw [PermDatabase.symm_empty] at hsub
          exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
    · exact le_trans hflip1.ge (le_trans (le_iSup_of_le PermDatabase.empty <|
        le_iSup_of_le hempty <| le_iSup_of_le false <|
          le_iSup_of_le (PermDatabase.empty_apply false) le_rfl) (le_max_left _ _))
  refine ⟨PermDatabase.instability_zero _, hInstHalf, ?_, PermDatabase.instability_le_one _ _⟩
  classical
  have he3 : (PermDatabase.empty : PermDatabase (Fin 3)).size < 2 := by
    simp [PermDatabase.size_empty]
  have hpos3 : 0 < PermDatabase.forwardFlip piSizeEqOne PermDatabase.empty (0 : Fin 3)
      (PermDatabase.empty_apply 0) := by
    unfold PermDatabase.forwardFlip
    have : Nonempty (PermDatabase.empty : PermDatabase (Fin 3)).UnusedOut :=
      PermDatabase.nonempty_unusedOut_of_exists_none ⟨0, PermDatabase.empty_apply 0⟩
    rw [ENNReal.div_pos_iff]
    refine ⟨?_, ENNReal.natCast_ne_top _⟩
    have hy0 : ∀ x' : Fin 3, (PermDatabase.empty : PermDatabase (Fin 3)).1 x' ≠ some 0 :=
      fun x' hx' ↦ by cases hx'
    have hne : ((Finset.univ.filter fun y : (PermDatabase.empty : PermDatabase (Fin 3)).UnusedOut ↦
        piSizeEqOne ((PermDatabase.empty : PermDatabase (Fin 3)).insert (0 : Fin 3) y.1
          fun x' _ ↦ y.2 x') ≠ piSizeEqOne PermDatabase.empty)).Nonempty := by
      refine ⟨⟨0, hy0⟩, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hsz : ((PermDatabase.empty : PermDatabase (Fin 3)).insert (0 : Fin 3) 0
          fun x' _ ↦ hy0 x').size = 1 := by
        rw [PermDatabase.size_insert_of_eq_none (PermDatabase.empty_apply 0),
          PermDatabase.size_empty]
      simp [piSizeEqOne, hsz, PermDatabase.size_empty]
    exact Nat.cast_ne_zero.mpr (by convert (Finset.Nonempty.card_pos hne).ne')
  exact lt_of_lt_of_le hpos3 (le_trans (le_iSup_of_le PermDatabase.empty <|
    le_iSup_of_le he3 <| le_iSup_of_le (0 : Fin 3) <|
      le_iSup_of_le (PermDatabase.empty_apply 0) le_rfl) (le_max_left _ _))

/-- Q1a slack vanishes as `|S| → ∞`, stays strictly `< 1` at `|S| = 2 ^ 20`, and no choice of
`c₁, c₂ > 0` can make the commutator bound trivially `≥ 4` across all `S`. -/
theorem permCommutatorSlack_nonvacuous :
    Filter.Tendsto (fun N : ℕ ↦ permCommutatorSlack 1 N 10) Filter.atTop (nhds 0) ∧
    permCommutatorSlack 1 (2 ^ 20) 10 < 1 ∧
    ∀ c₁ c₂ : ℝ, 0 < c₁ → 0 < c₂ →
      ∃ (N : ℕ) (_hN : NeZero N),
        c₁ * (PermDatabase.instability (fun _ : PermDatabase (ZMod N) ↦ ()) 0).toReal +
          permCommutatorSlack c₂ N 0 < 1 := by
  refine ⟨tendsto_permCommutatorSlack_zero 1 10, ?_, ?_⟩
  · unfold permCommutatorSlack
    norm_num
  · intro c₁ c₂ _ hc₂
    obtain ⟨N, hNgt⟩ := exists_nat_gt c₂
    let M := max N 2
    have hMne : NeZero M := ⟨by omega⟩
    refine ⟨M, hMne, ?_⟩
    have hinst : (PermDatabase.instability (fun _ : PermDatabase (ZMod M) ↦ ())
        0).toReal = 0 := by
      simp
    have hNpos : (0 : ℝ) < (M : ℕ) := by exact_mod_cast (by omega : 0 < M)
    have hc2lt : c₂ < (M : ℕ) := lt_of_lt_of_le hNgt (by exact_mod_cast le_max_left N 2)
    rw [hinst, mul_zero, zero_add]
    unfold permCommutatorSlack
    simp only [zero_add, Nat.cast_one, one_pow, one_div]
    rw [← div_eq_mul_inv, div_lt_one hNpos]
    exact hc2lt

/-- Two-sided CM26 oracle unitarity, flip symmetry, database-growth bound `≤ 1`,
and `cmDigestReadProjector` completeness on `S = ZMod 2 × ZMod 2`. -/
theorem cm26_oracle_and_read_sanity :
    ((cpPermOracle (ZMod 2)).U .forward ∈
      unitaryGroup ((ZMod 2 × ZMod 2) × PermDatabase (ZMod 2)) ℂ) ∧
    ((cpPermOracle (ZMod 2)).U .inverse ∈
      unitaryGroup ((ZMod 2 × ZMod 2) × PermDatabase (ZMod 2)) ℂ) ∧
    (((1 : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ) ⊗ₖ permFlip (ZMod 2)) *
        cpPermInverse (ZMod 2) *
        ((1 : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ) ⊗ₖ permFlip (ZMod 2)) =
      cpPermForward (ZMod 2)) ∧
    (∀ p a a', (cpPermOracle (ZMod 2)).U p a a' ≠ 0 → a.2.size ≤ a'.2.size + 1) ∧
    (∑ d : Option (ZMod 2), cmDigestReadProjector (ZMod 2 × ZMod 2) Prod.fst (0, 0) d = 1) := by
  refine ⟨cpPermForward_mem_unitaryGroup (ZMod 2), cpPermInverse_mem_unitaryGroup (ZMod 2),
    cpPermOracle_conj_flip_inverse_eq_forward (ZMod 2),
    fun p _ _ h ↦ size_le_of_cpPermOracle_apply_ne_zero p h,
    cmDigestReadProjector_complete (ZMod 2 × ZMod 2) Prod.fst (0, 0)⟩

/-- Zero-query QRPM guessing probability equals `1 / 16 < 1`, and compressed permutation runtime
agrees with `qrpmEvalDist` at `q = 0`. -/
theorem qrpm_zero_query_nonvacuous :
    let S := Fin 4 → ZMod 2
    let x : QuantumComp LocalSig.instruments.{0} (qrpmSpec S) (fun _ ↦ Unit) (QReg.of Unit) :=
      QuantumComp.pure ()
    (compressedPermRuntime S).evalDist .instruments x (SubState.basis ()) =
      qrpmEvalDist .instruments x (SubState.basis ()) ∧
    qrpmEvalDistMap .instruments x (SubState.basis ())
      (fun φ _ ↦ (0 : S) = φ 0) {True} = (16 : ℝ≥0∞)⁻¹ ∧
    (16 : ℝ≥0∞)⁻¹ < 1 := by
  dsimp only
  have hx : (QuantumComp.pure () :
      QuantumComp LocalSig.instruments.{0} (qrpmSpec (Fin 4 → ZMod 2))
        (fun _ ↦ Unit) (QReg.of Unit)).IsQueryBound 0 :=
    QuantumComp.isQueryBound_pure _ _
  have hl : (QuantumComp.pure () :
      QuantumComp LocalSig.instruments.{0} (qrpmSpec (Fin 4 → ZMod 2))
        (fun _ ↦ Unit) (QReg.of Unit)).Lossless .instruments :=
    QuantumComp.lossless_pure _
  have htr : (SubState.basis () : SubState Unit).matrix.trace = 1 :=
    SubState.trace_basis ()
  refine ⟨compressedPermRuntime_evalDist_eq_qrpmEvalDist_of_isQueryBound_zero .instruments hx _,
    ?_, by norm_num⟩
  simpa [Fintype.card_fun] using
    qrpmEvalDistMap_guess_zero_of_trace_eq_one .instruments hx hl
      (fun _ ↦ (0 : Fin 4 → ZMod 2)) (fun _ ↦ 0) htr

/-- `cm26SimError` vanishes at `q = 0`, stays strictly below `1` for realistic domain sizes,
and safely saturates to `1` when queries exceed half the domain. -/
theorem cm26SimError_sanity :
    cm26SimError 1000000 0 = 0 ∧
    cm26SimError 1000000 5 < 1 ∧
    cm26SimError 10 20 = 1 := by
  refine ⟨cm26SimError_zero _, ?_, ?_⟩
  · unfold cm26SimError
    rw [ite_eq_left (by norm_num)]
    refine min_lt_iff.mpr (Or.inr ?_)
    rw [ENNReal.ofReal_lt_one]
    have hs : (999 : ℝ) ≤ Real.sqrt ((1000000 : ℝ) - (5 : ℕ) + 1) := by
      refine Real.le_sqrt_of_sq_le ?_
      norm_num
    have h1 : 120 * ((5 : ℕ) : ℝ) / Real.sqrt ((1000000 : ℝ) - (5 : ℕ) + 1) ≤ 600 / 999 := by
      calc 120 * ((5 : ℕ) : ℝ) / Real.sqrt ((1000000 : ℝ) - (5 : ℕ) + 1)
          = 600 / Real.sqrt ((1000000 : ℝ) - (5 : ℕ) + 1) := by norm_num
        _ ≤ 600 / 999 := by gcongr
    have h2 : (((5 * (5 + 1) : ℕ) : ℝ)) / ((1000000 : ℝ) - 2 * (5 : ℕ) + 1) ≤
        30 / 999991 := by
      norm_num
    linarith
  · simp [cm26SimError]

/-- `permMerkleErrors` stays strictly `< 1` at `NS = 2^20, Ncap = 2^10, Ndig = 2^10, kc = 6`
and grows strictly with `kc` (`kc = 0 < kc = 6`) in both `com` and `online`. -/
theorem permMerkleErrors_nontrivial_and_scales_with_kc :
    let e0 := permMerkleErrors (2 ^ 20) (2 ^ 10) (2 ^ 10) 0 1 1 1 1 1 1
    let e6 := permMerkleErrors (2 ^ 20) (2 ^ 10) (2 ^ 10) 6 1 1 1 1 1 1
    e6.com 2 < 1 ∧ e6.extract 2 2 0 1 < 1 ∧ e6.offline 2 2 0 4 < 1 ∧
      e6.online 2 2 0 0 < 1 ∧ e0.com 2 < e6.com 2 ∧ e0.online 2 2 0 0 < e6.online 2 2 0 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [permMerkleErrors]
    norm_num
    exact ennrealDivLtOne (by norm_num) (by norm_num) (by norm_num)
  · dsimp only [permMerkleErrors]
    norm_num
    exact ennrealDivLtOne (by norm_num) (by norm_num) (by norm_num)
  · dsimp only [permMerkleErrors]
    norm_num
    rw [← ENNReal.add_div]
    exact ennrealDivLtOne (by norm_num) (by norm_num) (by norm_num)
  · dsimp only [permMerkleErrors]
    norm_num
    exact ennrealDivLtOne (by norm_num) (by norm_num) (by norm_num)
  · calc (permMerkleErrors (2 ^ 20) (2 ^ 10) (2 ^ 10) 0 1 1 1 1 1 1).com 2
        ≤ (4 : ℝ≥0∞) / 1024 := by
          simp only [permMerkleErrors, Nat.reducePow, Nat.cast_ofNat, ENNReal.ofReal_one]
          norm_num
      _ < (permMerkleErrors (2 ^ 20) (2 ^ 10) (2 ^ 10) 6 1 1 1 1 1 1).com 2 := by
          simp only [permMerkleErrors, Nat.reducePow, Nat.cast_ofNat, ENNReal.ofReal_one]
          norm_num
          exact ⟨lt_of_lt_of_le
              (ennrealDivLtOne (a := 4) (b := 1024) (by norm_num) (by norm_num) (by norm_num))
              (by norm_num),
            ENNReal.div_lt_div_right (a := 4) (b := 10) (c := 1024)
              (by norm_num) (by norm_num) (by norm_num)⟩
  · calc (permMerkleErrors (2 ^ 20) (2 ^ 10) (2 ^ 10) 0 1 1 1 1 1 1).online 2 2 0 0
        ≤ (16 : ℝ≥0∞) / 1024 := by
          simp only [permMerkleErrors, Nat.reducePow, Nat.cast_ofNat, ENNReal.ofReal_one]
          rw [min_self (2 : ℝ≥0∞)]
          norm_num
      _ < (permMerkleErrors (2 ^ 20) (2 ^ 10) (2 ^ 10) 6 1 1 1 1 1 1).online 2 2 0 0 := by
          simp only [permMerkleErrors, Nat.reducePow, Nat.cast_ofNat, ENNReal.ofReal_one]
          rw [min_self (2 : ℝ≥0∞)]
          norm_num
          exact ⟨ennrealDivLtOne (a := 16) (b := 1024) (by norm_num) (by norm_num) (by norm_num),
            ENNReal.div_lt_div_right (a := 16) (b := 64) (c := 1024)
              (by norm_num) (by norm_num) (by norm_num)⟩

/-- Dynamic `PermRoundShapeRule` witness matching `dynRoundRule` over `PermDatabase`. -/
@[expose]
def permDynRule :
    PermRoundShapeRule (ZMod 2 × ZMod 2 × ZMod 2) (ZMod 2) (ZMod 2) (ZMod 2) 2 1 2 where
  hasTree := dynRoundRule.hasTree
  depth := dynRoundRule.depth
  depth_le := dynRoundRule.depth_le
  hasTree0_indep := dynRoundRule.hasTree0_indep
  depth0_indep := dynRoundRule.depth0_indep
  ivExtract cm₀ D :=
    (UnsaltedMerkle.extract zmod2QueryEncoding true 0 cm₀.2 (digestTable Prod.fst D)).1
      ⟨0, by norm_num⟩

theorem permDynRule_ivSound :
    PermRoundIVSound zmod2QueryEncoding (fun _ ↦ true) Prod.fst permDynRule dynIVValid := by
  intro hk D hcf stmt? cm₀ ans₀ pf₀ hiv hchk
  change dynIVValid hk stmt? cm₀ (true, ⟨0, by decide⟩) ans₀ = true at hiv
  dsimp only [dynIVValid] at hiv
  rw [dite_eq_left rfl] at hiv
  simp only [decide_eq_true_eq] at hiv
  obtain ⟨hsome, hans⟩ := hiv
  change roundCheckOn zmod2QueryEncoding (fun _ ↦ true) ⟨0, hk⟩
      (true, ⟨0, by decide⟩) (digestTable Prod.fst D) cm₀ ans₀ pf₀ = true at hchk
  dsimp only [roundCheckOn] at hchk
  rw [dite_eq_left rfl] at hchk
  simp only [Bool.and_eq_true] at hchk
  have hbind := UnsaltedMerkle.extract_binding zmod2QueryEncoding true hcf hchk.2
  have hag := hbind.1 ⟨0, by norm_num⟩ (stmt?.get hsome)
  have hlen :
      roundLenOf 1 (permDynRule.toShapedRule.atFull stmt? (fun _ ↦ cm₀) ⟨0, hk⟩) = 2 := rfl
  have hsplit : DetVectorCommitment.splitRight (ℓ₁ := 1) (ℓ₂ := 2 ^ 0)
      ans₀ ⟨0, by norm_num⟩ = some (stmt?.get hsome) := by
    change ans₀ ⟨1, Nat.lt_of_lt_of_eq (Nat.lt_succ_self 1) hlen.symm⟩ = _
    exact hans.trans (Option.some_get hsome).symm
  have hres := hag hsplit
  dsimp only [PermRoundShapeRule.toShape, permDynRule] at hres ⊢
  exact hres.trans (Option.some_get hsome)

theorem permMultiExtract_dynamic_nondegenerate :
    let me := permMerkleMultiExtract zmod2QueryEncoding (fun _ ↦ true) Prod.fst permDynRule
    me.Admissible :=
  permMerkleMultiExtract_admissible _ _ _ _

/-- Concrete 4-edge collision-free sparse `PermDatabase` over `ZMod 4 × ZMod 4`:
`(1, 0) ↦ (2, 1)`, `(2, 1) ↦ (1, 2)`, `(2, 2) ↦ (0, 3)`, `(1, 3) ↦ (3, 0)`,
modeling a 4-block level-0 leaf (`len = 4`) with distinct digests and capacities. -/
def toySpongeDb4 : PermDatabase (ZMod 4 × ZMod 4) :=
  let d0 : PermDatabase (ZMod 4 × ZMod 4) := PermDatabase.empty
  let d1 := d0.insert (1, 0) (2, 1) (fun _ _ h ↦ by simp [d0, PermDatabase.empty] at h)
  let d2 := d1.insert (2, 1) (1, 2) (fun x hx h ↦ by
    simp only [d1, PermDatabase.insert, Function.update_apply, d0, PermDatabase.empty] at h
    split_ifs at h with h1
    · cases h
    · cases h)
  let d3 := d2.insert (2, 2) (0, 3) (fun x hx h ↦ by
    simp only [d2, d1, PermDatabase.insert, Function.update_apply, d0, PermDatabase.empty] at h
    repeat split_ifs at h
    all_goals cases h)
  d3.insert (1, 3) (3, 0) (fun x hx h ↦ by
    simp only [d3, d2, d1, PermDatabase.insert, Function.update_apply, d0, PermDatabase.empty] at h
    repeat split_ifs at h
    all_goals cases h)

/-- Explicit 2-block sparse database (`len = 2`, 256 B deeper leaf shape) over `ZMod 4 × ZMod 4`. -/
def toySpongeDb2 : PermDatabase (ZMod 4 × ZMod 4) :=
  let d0 : PermDatabase (ZMod 4 × ZMod 4) := PermDatabase.empty
  let d1 := d0.insert (1, 0) (2, 1) (fun _ _ h ↦ by simp [d0, PermDatabase.empty] at h)
  d1.insert (3, 1) (0, 2) (fun x hx h ↦ by
    simp only [d1, PermDatabase.insert, Function.update_apply, d0, PermDatabase.empty] at h
    split_ifs at h <;> cases h)

private theorem toySpongeDb2_apply (z : ZMod 4 × ZMod 4) :
    toySpongeDb2.1 z =
      if z = (3, 1) then some (0, 2)
      else if z = (1, 0) then some (2, 1)
      else none := by
  rcases z with ⟨a, b⟩
  dsimp only [toySpongeDb2, PermDatabase.insert, PermDatabase.empty, Database.empty]
  simp only [Function.update_apply]
  fin_cases a <;> fin_cases b <;> decide

private theorem toySpongeDb4_apply (z : ZMod 4 × ZMod 4) :
    toySpongeDb4.1 z =
      if z = (1, 3) then some (3, 0)
      else if z = (2, 2) then some (0, 3)
      else if z = (2, 1) then some (1, 2)
      else if z = (1, 0) then some (2, 1)
      else none := by
  rcases z with ⟨a, b⟩
  dsimp only [toySpongeDb4, PermDatabase.insert, PermDatabase.empty, Database.empty]
  simp only [Function.update_apply]
  fin_cases a <;> fin_cases b <;> decide

/-- Concrete capacity-chained multi-block sponge extraction over `ZMod 4 × ZMod 4`
(`dig = Prod.fst`): both a 2-block chain (`[1, 1]`, target digest `0`) and a 4-block chain
(`[1, 0, 1, 1]`, target digest `3`) extract the exact absorbed block list and verify via
`spongeDatabaseStates_of_spongeExtractBlocks`. -/
theorem toySponge_two_and_four_block_roundtrip :
    let split : (ZMod 4 × ZMod 4) ≃ ZMod 4 × ZMod 4 := Equiv.refl _
    spongeExtractBlocks split Prod.fst toySpongeDb2 (0, 0) 2 0 = some [1, 1] ∧
    spongeExtractBlocks split Prod.fst toySpongeDb4 (0, 0) 4 3 = some [1, 0, 1, 1] ∧
    (spongeDatabaseStates split toySpongeDb2 [1, 1] (0, 0)).isSome ∧
    (spongeDatabaseStates split toySpongeDb4 [1, 0, 1, 1] (0, 0)).isSome := by
  classical
  dsimp only
  have h2 : spongeExtractBlocks (Equiv.refl _) Prod.fst toySpongeDb2 (0, 0) 2 0 = some [1, 1] := by
    have hxLast : spongePickPre (fun z : ZMod 4 × ZMod 4 ↦
        ∃ y, toySpongeDb2.1 z = some y ∧ y.1 = 0) = some (3, 1) := by
      refine spongePickPre_eq_some_of_unique
        ⟨(0, 2), by rw [toySpongeDb2_apply]; decide, rfl⟩ fun z ⟨y, hy, hy1⟩ ↦ ?_
      rw [toySpongeDb2_apply] at hy
      rcases z with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> (revert y hy hy1; decide)
    have hxPrev : spongePickPre (fun z : ZMod 4 × ZMod 4 ↦
        ∃ y, toySpongeDb2.1 z = some y ∧ y.2 = 1) = some (1, 0) := by
      refine spongePickPre_eq_some_of_unique
        ⟨(2, 1), by rw [toySpongeDb2_apply]; decide, rfl⟩ fun z ⟨y, hy, hy2⟩ ↦ ?_
      rw [toySpongeDb2_apply] at hy
      rcases z with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> (revert y hy hy2; decide)
    have hy10 : toySpongeDb2.1 (1, 0) = some (2, 1) := by rw [toySpongeDb2_apply]; decide
    change (spongePickPre _).bind (spongeExtractAux (Equiv.refl _) toySpongeDb2 (0, 0) 1) =
      some [1, 1]
    rw [hxLast, Option.bind_some]
    unfold spongeExtractAux
    simp only [Equiv.refl_apply, Option.bind_eq_bind, Option.pure_def, hxPrev, Option.bind_some,
      hy10]
    simp only [spongeExtractAux]
    decide
  have h4 : spongeExtractBlocks (Equiv.refl _) Prod.fst toySpongeDb4 (0, 0) 4 3 =
      some [1, 0, 1, 1] := by
    have hf3 : spongePickPre (fun z : ZMod 4 × ZMod 4 ↦
        ∃ y, toySpongeDb4.1 z = some y ∧ y.1 = 3) = some (1, 3) := by
      refine spongePickPre_eq_some_of_unique
        ⟨(3, 0), by rw [toySpongeDb4_apply]; decide, rfl⟩ fun z ⟨y, hy, hy1⟩ ↦ ?_
      rw [toySpongeDb4_apply] at hy
      rcases z with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> (revert y hy hy1; decide)
    have hc3 : spongePickPre (fun z : ZMod 4 × ZMod 4 ↦
        ∃ y, toySpongeDb4.1 z = some y ∧ y.2 = 3) = some (2, 2) := by
      refine spongePickPre_eq_some_of_unique
        ⟨(0, 3), by rw [toySpongeDb4_apply]; decide, rfl⟩ fun z ⟨y, hy, hy2⟩ ↦ ?_
      rw [toySpongeDb4_apply] at hy
      rcases z with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> (revert y hy hy2; decide)
    have hc2 : spongePickPre (fun z : ZMod 4 × ZMod 4 ↦
        ∃ y, toySpongeDb4.1 z = some y ∧ y.2 = 2) = some (2, 1) := by
      refine spongePickPre_eq_some_of_unique
        ⟨(1, 2), by rw [toySpongeDb4_apply]; decide, rfl⟩ fun z ⟨y, hy, hy2⟩ ↦ ?_
      rw [toySpongeDb4_apply] at hy
      rcases z with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> (revert y hy hy2; decide)
    have hc1 : spongePickPre (fun z : ZMod 4 × ZMod 4 ↦
        ∃ y, toySpongeDb4.1 z = some y ∧ y.2 = 1) = some (1, 0) := by
      refine spongePickPre_eq_some_of_unique
        ⟨(2, 1), by rw [toySpongeDb4_apply]; decide, rfl⟩ fun z ⟨y, hy, hy2⟩ ↦ ?_
      rw [toySpongeDb4_apply] at hy
      rcases z with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> (revert y hy hy2; decide)
    have hy22 : toySpongeDb4.1 (2, 2) = some (0, 3) := by rw [toySpongeDb4_apply]; decide
    have hy21 : toySpongeDb4.1 (2, 1) = some (1, 2) := by rw [toySpongeDb4_apply]; decide
    have hy10 : toySpongeDb4.1 (1, 0) = some (2, 1) := by rw [toySpongeDb4_apply]; decide
    change (spongePickPre _).bind (spongeExtractAux (Equiv.refl _) toySpongeDb4 (0, 0) 3) =
      some [1, 0, 1, 1]
    rw [hf3, Option.bind_some]
    unfold spongeExtractAux
    simp only [Equiv.refl_apply, Option.bind_eq_bind, Option.pure_def]
    rw [hc3, Option.bind_some, hy22, Option.bind_some]
    unfold spongeExtractAux
    simp only [Equiv.refl_apply, Option.bind_eq_bind, Option.pure_def]
    rw [hc2, Option.bind_some, hy21, Option.bind_some]
    unfold spongeExtractAux
    simp only [Equiv.refl_apply, Option.bind_eq_bind, Option.pure_def]
    rw [hc1, Option.bind_some, hy10, Option.bind_some]
    simp only [spongeExtractAux]
    decide
  have hs2 := (spongeDatabaseStates_of_spongeExtractBlocks (Equiv.refl _) Prod.fst toySpongeDb2
    (0, 0) h2).2.2
  have hs4 := (spongeDatabaseStates_of_spongeExtractBlocks (Equiv.refl _) Prod.fst toySpongeDb4
    (0, 0) h4).2.2
  rcases hs2 with ⟨t2, _, ht2, _⟩
  rcases hs4 with ⟨t4, _, ht4, _⟩
  exact ⟨h2, h4, by simp [ht2], by simp [ht4]⟩

/-- Multi-block sponge binding/extraction error stays strictly below `1` at Keccak-256 scale
(`NS = 2^1600`, `Ncap = 2^512`, `Ndig = 2^256`, `t = 2^58`) across `Lmax = 2` (256 B deeper leaves),
`Lmax = 4` (512 B level-0 leaves), and `Lmax = 500000` (`~4.9e5` statement-IV sponge calls). -/
theorem permSpongeError_nontrivial_keccak_sizes :
    permSpongeError (2 ^ 1600) (2 ^ 512) (2 ^ 256) 2 1 1 (2 ^ 58) < 1 ∧
    permSpongeError (2 ^ 1600) (2 ^ 512) (2 ^ 256) 4 1 1 (2 ^ 58) < 1 ∧
    permSpongeError (2 ^ 1600) (2 ^ 512) (2 ^ 256) 500000 1 1 (2 ^ 58) < 1 := by
  have hbound : ∀ Lmax : ℕ, Lmax ≤ 500000 →
      permSpongeError (2 ^ 1600) (2 ^ 512) (2 ^ 256) Lmax 1 1 (2 ^ 58) < 1 := by
    intro Lmax hL
    let T := 2 ^ 58 + 2 * Lmax
    have hT : T < 2 ^ 59 := by dsimp [T]; omega
    unfold permSpongeError
    refine min_lt_iff.mpr (Or.inr ?_)
    have hquarter : (1 : ℝ≥0∞) / 4 = ENNReal.ofReal ((1 : ℝ) / 4) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one]
      norm_num
    have h1 : ENNReal.ofReal 1 * ((T ^ 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) < (1 : ℝ≥0∞) / 4 := by
      have hnat : T ^ 2 * 4 < 2 ^ 256 := by
        calc T ^ 2 * 4 < (2 ^ 59) ^ 2 * 4 := by gcongr
          _ = 2 ^ 120 := by norm_num
          _ < 2 ^ 256 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
      have hreal : ((T ^ 2 : ℕ) : ℝ) / ((2 ^ 256 : ℕ) : ℝ) < (1 : ℝ) / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num), one_mul]
        exact_mod_cast hnat
      have hpos : (0 : ℝ) < ((2 ^ 256 : ℕ) : ℝ) := by positivity
      calc ENNReal.ofReal 1 * ((T ^ 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)
          = ENNReal.ofReal (((T ^ 2 : ℕ) : ℝ) / ((2 ^ 256 : ℕ) : ℝ)) := by
              rw [ENNReal.ofReal_one, one_mul, ENNReal.ofReal_div_of_pos hpos,
                ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
        _ < ENNReal.ofReal ((1 : ℝ) / 4) := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hreal
        _ = (1 : ℝ≥0∞) / 4 := hquarter.symm
    have h2 : ENNReal.ofReal 1 * ((T ^ 3 : ℕ) : ℝ≥0∞) / (2 ^ 512 : ℕ) < (1 : ℝ≥0∞) / 4 := by
      have hreal : ((T ^ 3 : ℕ) : ℝ) / ((2 ^ 512 : ℕ) : ℝ) < (1 : ℝ) / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num), one_mul]
        have hlt1 : ((T ^ 3 : ℕ) : ℝ) * 4 < (2 : ℝ) ^ 179 := by
          have hnat : T ^ 3 * 4 < (2 ^ 59) ^ 3 * 4 :=
            Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hT (by norm_num)) (by norm_num)
          have hpow1 : (((2 ^ 59) ^ 3 * 4 : ℕ) : ℝ) = (2 : ℝ) ^ 179 := by norm_num
          calc ((T ^ 3 : ℕ) : ℝ) * 4 = ((T ^ 3 * 4 : ℕ) : ℝ) := by push_cast; rfl
            _ < (((2 ^ 59) ^ 3 * 4 : ℕ) : ℝ) := by exact_mod_cast hnat
            _ = (2 : ℝ) ^ 179 := hpow1
        have h512 : ((2 ^ 512 : ℕ) : ℝ) = (2 : ℝ) ^ 512 := by
          rw [Nat.cast_pow]
          simp only [Nat.cast_ofNat]
        rw [h512]
        exact lt_trans hlt1 (pow_lt_pow_right₀ (by norm_num) (by norm_num))
      have hpos : (0 : ℝ) < ((2 ^ 512 : ℕ) : ℝ) := by positivity
      calc ENNReal.ofReal 1 * ((T ^ 3 : ℕ) : ℝ≥0∞) / (2 ^ 512 : ℕ)
          = ENNReal.ofReal (((T ^ 3 : ℕ) : ℝ) / ((2 ^ 512 : ℕ) : ℝ)) := by
              rw [ENNReal.ofReal_one, one_mul, ENNReal.ofReal_div_of_pos hpos,
                ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
        _ < ENNReal.ofReal ((1 : ℝ) / 4) := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hreal
        _ = (1 : ℝ≥0∞) / 4 := hquarter.symm
    have h3 : cm26SimError (2 ^ 1600) (2 * T) < (1 : ℝ≥0∞) / 4 := by
      unfold cm26SimError
      have h1600 : ((2 ^ 1600 : ℕ) : ℝ) = (2 : ℝ) ^ 1600 := by
        rw [Nat.cast_pow]
        simp only [Nat.cast_ofNat]
      have hq : 2 * T < 2 ^ 60 := by omega
      have hqR : ((2 * T : ℕ) : ℝ) < (2 : ℝ) ^ 60 := by exact_mod_cast hq
      have hle1600 : 2 * (2 * T) ≤ 2 ^ 1600 := by
        have hleR : ((2 * (2 * T) : ℕ) : ℝ) ≤ ((2 ^ 1600 : ℕ) : ℝ) := by
          rw [h1600]
          calc ((2 * (2 * T) : ℕ) : ℝ) = 2 * ((2 * T : ℕ) : ℝ) := by push_cast; rfl
            _ ≤ 2 * (2 : ℝ) ^ 60 := by linarith
            _ = (2 : ℝ) ^ 61 := by rw [← pow_succ']
            _ ≤ (2 : ℝ) ^ 1600 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        exact_mod_cast hleR
      split_ifs
      refine min_lt_iff.mpr (Or.inr ?_)
      have hrad : ((2 : ℝ) ^ 799) ^ 2 ≤ ((2 ^ 1600 : ℕ) : ℝ) - ((2 * T : ℕ) : ℝ) + 1 := by
        have h1' : (2 : ℝ) ^ 60 ≤ (2 : ℝ) ^ 1599 :=
          pow_le_pow_right₀ (by norm_num) (by norm_num)
        have h2' : (2 : ℝ) ^ 1598 ≤ (2 : ℝ) ^ 1599 :=
          pow_le_pow_right₀ (by norm_num) (by norm_num)
        have h3' : (2 : ℝ) ^ 1600 = 2 * (2 : ℝ) ^ 1599 := by rw [← pow_succ']
        have hpow1598 : (2 : ℝ) ^ 1598 ≤ (2 : ℝ) ^ 1600 - (2 : ℝ) ^ 60 := by
          calc (2 : ℝ) ^ 1598 ≤ (2 : ℝ) ^ 1599 := h2'
            _ = 2 * (2 : ℝ) ^ 1599 - (2 : ℝ) ^ 1599 := by
                rw [two_mul, add_sub_cancel_right]
            _ ≤ (2 : ℝ) ^ 1600 - (2 : ℝ) ^ 60 := by rw [← h3']; exact sub_le_sub_left h1' _
        rw [h1600]
        calc ((2 : ℝ) ^ 799) ^ 2 = (2 : ℝ) ^ 1598 := by rw [← pow_mul]
          _ ≤ (2 : ℝ) ^ 1600 - (2 : ℝ) ^ 60 := hpow1598
          _ ≤ (2 : ℝ) ^ 1600 - ((2 * T : ℕ) : ℝ) + 1 := by linarith
      have hsqrt : (2 : ℝ) ^ 799 ≤ Real.sqrt (((2 ^ 1600 : ℕ) : ℝ) - ((2 * T : ℕ) : ℝ) + 1) :=
        Real.le_sqrt_of_sq_le hrad
      have ht1 : 120 * ((2 * T : ℕ) : ℝ) /
          Real.sqrt (((2 ^ 1600 : ℕ) : ℝ) - ((2 * T : ℕ) : ℝ) + 1) < (1 : ℝ) / 8 := by
        have hnum : 120 * ((2 * T : ℕ) : ℝ) < (2 : ℝ) ^ 67 := by
          calc 120 * ((2 * T : ℕ) : ℝ) ≤ 120 * (2 : ℝ) ^ 60 := by gcongr
            _ < (2 : ℝ) ^ 7 * (2 : ℝ) ^ 60 := by norm_num
            _ = (2 : ℝ) ^ 67 := by rw [← pow_add]
        have hpow : (2 : ℝ) ^ 67 * 8 < (2 : ℝ) ^ 799 := by
          calc (2 : ℝ) ^ 67 * 8 = (2 : ℝ) ^ 67 * (2 : ℝ) ^ 3 := by norm_num
            _ = (2 : ℝ) ^ 70 := by rw [← pow_add]
            _ < (2 : ℝ) ^ 799 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
        calc 120 * ((2 * T : ℕ) : ℝ) /
              Real.sqrt (((2 ^ 1600 : ℕ) : ℝ) - ((2 * T : ℕ) : ℝ) + 1)
            ≤ 120 * ((2 * T : ℕ) : ℝ) / (2 : ℝ) ^ 799 := by gcongr
          _ < (2 : ℝ) ^ 67 / (2 : ℝ) ^ 799 := by gcongr
          _ < (1 : ℝ) / 8 := by
              rw [div_lt_div_iff₀ (by positivity) (by norm_num), one_mul]
              exact hpow
      have hden : (2 : ℝ) ^ 1599 ≤ ((2 ^ 1600 : ℕ) : ℝ) - 2 * ((2 * T : ℕ) : ℝ) + 1 := by
        have h1' : 2 * (2 : ℝ) ^ 60 ≤ (2 : ℝ) ^ 1599 := by
          calc 2 * (2 : ℝ) ^ 60 = (2 : ℝ) ^ 61 := by rw [← pow_succ']
            _ ≤ (2 : ℝ) ^ 1599 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        have h3' : (2 : ℝ) ^ 1600 = 2 * (2 : ℝ) ^ 1599 := by rw [← pow_succ']
        rw [h1600]
        calc (2 : ℝ) ^ 1599 = 2 * (2 : ℝ) ^ 1599 - (2 : ℝ) ^ 1599 := by
              rw [two_mul, add_sub_cancel_right]
          _ ≤ (2 : ℝ) ^ 1600 - 2 * (2 : ℝ) ^ 60 := by rw [← h3']; exact sub_le_sub_left h1' _
          _ ≤ (2 : ℝ) ^ 1600 - 2 * ((2 * T : ℕ) : ℝ) + 1 := by linarith
      have ht2 : (((2 * T * (2 * T + 1) : ℕ) : ℝ)) /
          (((2 ^ 1600 : ℕ) : ℝ) - 2 * ((2 * T : ℕ) : ℝ) + 1) < (1 : ℝ) / 8 := by
        have hmul : 2 * T * (2 * T + 1) ≤ 2 ^ 121 :=
          calc 2 * T * (2 * T + 1) ≤ 2 ^ 60 * 2 ^ 61 := Nat.mul_le_mul hq.le (by omega)
            _ = 2 ^ 121 := by norm_num
        have hmulR : (((2 * T * (2 * T + 1) : ℕ) : ℝ)) ≤ (2 : ℝ) ^ 121 := by exact_mod_cast hmul
        have hpow : (2 : ℝ) ^ 121 * 8 < (2 : ℝ) ^ 1599 := by
          calc (2 : ℝ) ^ 121 * 8 = (2 : ℝ) ^ 121 * (2 : ℝ) ^ 3 := by norm_num
            _ = (2 : ℝ) ^ 124 := by rw [← pow_add]
            _ < (2 : ℝ) ^ 1599 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
        calc (((2 * T * (2 * T + 1) : ℕ) : ℝ)) /
              (((2 ^ 1600 : ℕ) : ℝ) - 2 * ((2 * T : ℕ) : ℝ) + 1)
            ≤ (2 : ℝ) ^ 121 / (2 : ℝ) ^ 1599 := by gcongr
          _ < (1 : ℝ) / 8 := by
              rw [div_lt_div_iff₀ (by positivity) (by norm_num), one_mul]
              exact hpow
      have hr : 120 * ((2 * T : ℕ) : ℝ) /
            Real.sqrt (((2 ^ 1600 : ℕ) : ℝ) - ((2 * T : ℕ) : ℝ) + 1) +
          (((2 * T * (2 * T + 1) : ℕ) : ℝ)) /
            (((2 ^ 1600 : ℕ) : ℝ) - 2 * ((2 * T : ℕ) : ℝ) + 1) < (1 : ℝ) / 4 := by
        linarith
      calc ENNReal.ofReal
            (120 * ((2 * T : ℕ) : ℝ) /
              Real.sqrt (((2 ^ 1600 : ℕ) : ℝ) - ((2 * T : ℕ) : ℝ) + 1) +
            (((2 * T * (2 * T + 1) : ℕ) : ℝ)) /
              (((2 ^ 1600 : ℕ) : ℝ) - 2 * ((2 * T : ℕ) : ℝ) + 1))
          < ENNReal.ofReal ((1 : ℝ) / 4) := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hr
        _ = (1 : ℝ≥0∞) / 4 := hquarter.symm
    change ENNReal.ofReal 1 * ((T ^ 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
        ENNReal.ofReal 1 * ((T ^ 3 : ℕ) : ℝ≥0∞) / (2 ^ 512 : ℕ) +
        cm26SimError (2 ^ 1600) (2 * T) < 1
    calc ENNReal.ofReal 1 * ((T ^ 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
          ENNReal.ofReal 1 * ((T ^ 3 : ℕ) : ℝ≥0∞) / (2 ^ 512 : ℕ) +
          cm26SimError (2 ^ 1600) (2 * T)
        < (1 : ℝ≥0∞) / 4 + (1 : ℝ≥0∞) / 4 + (1 : ℝ≥0∞) / 4 := by gcongr
      _ = (3 : ℝ≥0∞) / 4 := by
          rw [← ENNReal.add_div, ← ENNReal.add_div]
          norm_num
      _ < 1 := ennrealDivLtOne (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hbound 2 (by norm_num), hbound 4 (by norm_num), hbound 500000 (by norm_num)⟩

end QRPMSanity

/-! ## Section 3: Unified-State Duplex Chain, QROM & QRPM State Restoration (Q2) -/

section Q2Sanity

/-- Concrete non-identity permutation on `ZMod 2 × ZMod 2`. -/
def toyDuplexPerm : Equiv.Perm (ZMod 2 × ZMod 2) where
  toFun p := (p.1 + p.2 + 1, p.1 + 1)
  invFun q := (q.2 + 1, q.1 + q.2)
  left_inv p := by
    rcases p with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> decide
  right_inv q := by
    rcases q with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> decide

theorem toyDuplexChain_three_links :
    duplexChain (Equiv.refl (ZMod 2 × ZMod 2)) toyDuplexPerm 3 (1, 0) =
      [(0, 0), (1, 1), (0, 1)] ∧
    duplexDatabaseChain (Equiv.refl (ZMod 2 × ZMod 2))
      (PermDatabase.ofPerm toyDuplexPerm) 3 (1, 0) = some [(0, 0), (1, 1), (0, 1)] := by
  rw [duplexDatabaseChain_ofPerm]
  refine ⟨by decide, by decide⟩

/-- Concrete inhabited `DuplexGrindingProtocol` over `S = Rate × Cap` with splitting `split`,
parameterized by rate bit-width `rBits ≥ 2`, capacity bit-width `cBits ≥ 1`, and chain length
`m ≥ 1`, with nontrivial `BadStmt := (· = true)`, multiple nonces `Fin 2`, nonzero start blocks,
and escape+grind bound `1 / 2 ^ rBits`. -/
@[expose]
def toyDuplexProtocol (rBits cBits m : ℕ) (hr : 2 ≤ rBits) (hc : 1 ≤ cBits) (hm : 1 ≤ m) :
    DuplexGrindingProtocol ((Fin rBits → ZMod 2) × (Fin cBits → ZMod 2))
      (Fin rBits → ZMod 2) (Fin cBits → ZMod 2) Bool 1 0 where
  split := Equiv.refl _
  chainLen _ := m
  chainLen_pos _ := hm
  Msg _ := Unit
  Nonce _ := Fin 2
  Chal _ := Fin rBits → ZMod 2
  FinalMsg := Unit
  chalFintype _ := inferInstance
  chalDecidableEq _ := inferInstance
  minChalSize := 2 ^ rBits
  minChalSize_pos := pow_pos (by norm_num) rBits
  card_chal_ge _ := by simp
  Context
    | 0 => Bool
    | 1 => Bool × (Fin rBits → ZMod 2)
  statement
    | 0, b => b
    | 1, bc => bc.1
  initialContext b := b
  extend i := match i with | ⟨0, _⟩ => fun b _ c ↦ (b, c)
  statement_initial _ := rfl
  statement_extend i := match i with | ⟨0, _⟩ => fun _ _ _ ↦ rfl
  BadStmt b := b = true
  doomed
    | 0, b => b = true
    | 1, bc => bc.1 = true ∧ bc.2 ≠ 0
  seedBlock b := (fun _ ↦ 1, fun j ↦ if b && (j : ℕ) = 0 then 1 else 0)
  seedRate_ne_zero b h := by
    have h0 := congrFun h ⟨0, by omega⟩
    simp at h0
  seedBlock_injective b₁ b₂ h := by
    have h0 := congrFun (congrArg Prod.snd h) ⟨0, hc⟩
    cases b₁ <;> cases b₂ <;> simp_all
  absorbGroup _ _ _ n :=
    ([], fun j ↦ if (j : ℕ) = 0 then 1 else if (j : ℕ) = 1 then n.1 else 0)
  startRate_ne_zero _ _ _ n h := by
    have h0 := congrFun h ⟨0, by omega⟩
    simp at h0
  absorbGroup_injective _ _ p₁ p₂ h := by
    rcases p₁ with ⟨⟨⟩, n₁⟩
    rcases p₂ with ⟨⟨⟩, n₂⟩
    have h1 := congrFun (congrArg Prod.snd h) ⟨1, hr⟩
    fin_cases n₁ <;> fin_cases n₂ <;> simp_all
  absorbGroup_length_le _ _ _ _ := by simp
  extractChallenge _ ys := (ys ⟨0, hm⟩).1
  grindOk _ _ y := decide (y.1 ⟨0, by omega⟩ = 0)
  verify bc _ := decide (bc.2 = 0)
  initial_doomed _ h := h
  accept_not_doomed bc _ _ hva hd := by
    simp only [decide_eq_true_eq] at hva
    exact hd.2 hva

theorem toyDuplexProtocol_rbr_escape_bounded (rBits cBits m : ℕ)
    (hr : 2 ≤ rBits) (hc : 1 ≤ cBits) (hm : 1 ≤ m) :
    (toyDuplexProtocol rBits cBits m hr hc hm).IsRBREscapeBounded
      ((2 ^ rBits : ℝ≥0∞)⁻¹) := by
  intro i ctx hctx msg nonce
  fin_cases i
  classical
  let proj : (Fin m → (Fin rBits → ZMod 2) × (Fin cBits → ZMod 2)) →
      (Fin rBits → ZMod 2) := fun ys ↦ (ys ⟨0, hm⟩).1
  have hsub :
      (Finset.univ.filter fun ys : Fin m → (Fin rBits → ZMod 2) × (Fin cBits → ZMod 2) ↦
        (toyDuplexProtocol rBits cBits m hr hc hm).grindOk 0 nonce (ys ⟨0, hm⟩) = true ∧
          ¬ (toyDuplexProtocol rBits cBits m hr hc hm).doomed 1
            ((toyDuplexProtocol rBits cBits m hr hc hm).extend 0 ctx msg
              ((toyDuplexProtocol rBits cBits m hr hc hm).extractChallenge 0 ys))) ⊆
      Finset.univ.filter fun ys ↦ proj ys = 0 := by
    intro ys hys
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hys ⊢
    dsimp only [toyDuplexProtocol] at hys
    have hc : ctx = true := hctx
    simp only [hc, true_and, not_not] at hys
    exact hys.2
  have hfiber :
      (Finset.univ.filter fun ys : Fin m → (Fin rBits → ZMod 2) × (Fin cBits → ZMod 2) ↦
        proj ys = 0).card * 2 ^ rBits =
      Fintype.card (Fin m → (Fin rBits → ZMod 2) × (Fin cBits → ZMod 2)) := by
    let e := Equiv.piSplitAt ⟨0, hm⟩
      (fun _ : Fin m ↦ (Fin rBits → ZMod 2) × (Fin cBits → ZMod 2))
    have hcard :
        (Finset.univ.filter fun ys : Fin m → (Fin rBits → ZMod 2) × (Fin cBits → ZMod 2) ↦
          proj ys = 0).card =
        Fintype.card ((Fin cBits → ZMod 2) ×
          ({j : Fin m // j ≠ ⟨0, hm⟩} → (Fin rBits → ZMod 2) × (Fin cBits → ZMod 2))) := by
      refine Finset.card_bij
        (fun ys _ ↦ ((ys ⟨0, hm⟩).2, fun j ↦ ys j.1))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun ys₁ hys₁ ys₂ hys₂ heq ↦ ?_)
        (fun b _ ↦ ?_)
      · funext j
        by_cases hj : j = ⟨0, hm⟩
        · subst hj
          have hp₁ := (Finset.mem_filter.mp hys₁).2
          have hp₂ := (Finset.mem_filter.mp hys₂).2
          exact Prod.ext (hp₁.trans hp₂.symm) (congrArg Prod.fst heq)
        · exact congrFun (congrArg Prod.snd heq) ⟨j, hj⟩
      · refine ⟨fun j ↦ if hj : j = ⟨0, hm⟩ then (0, b.1) else b.2 ⟨j, hj⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [proj]⟩, ?_⟩
        refine Prod.ext (by simp) ?_
        funext j
        dsimp only
        rw [dite_eq_right j.2]
    rw [hcard, Fintype.card_prod]
    calc Fintype.card (Fin cBits → ZMod 2) *
            Fintype.card ({j : Fin m // j ≠ ⟨0, hm⟩} →
              (Fin rBits → ZMod 2) × (Fin cBits → ZMod 2)) * 2 ^ rBits
        = 2 ^ rBits * (Fintype.card (Fin cBits → ZMod 2) *
            Fintype.card ({j : Fin m // j ≠ ⟨0, hm⟩} →
              (Fin rBits → ZMod 2) × (Fin cBits → ZMod 2))) := by ring
      _ = Fintype.card (Fin m → (Fin rBits → ZMod 2) × (Fin cBits → ZMod 2)) := by
            have htot := Fintype.card_congr e
            simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card] at htot ⊢
            rw [htot]
            ring
  have hle : ((Finset.univ.filter fun ys : Fin m → (Fin rBits → ZMod 2) × (Fin cBits → ZMod 2) ↦
      proj ys = 0).card : ℝ≥0∞) /
      Fintype.card (Fin m → (Fin rBits → ZMod 2) × (Fin cBits → ZMod 2)) ≤
        (2 ^ rBits : ℝ≥0∞)⁻¹ := by
    rw [← hfiber, Nat.cast_mul]
    refine ENNReal.div_le_of_le_mul ?_
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_left_comm, ENNReal.inv_mul_cancel
      (pow_ne_zero rBits (by norm_num)) (ENNReal.pow_ne_top (by norm_num)), mul_one]
  exact le_trans (ENNReal.div_le_div_right (by exact_mod_cast Finset.card_le_card hsub) _) hle

/-- In `toyDuplexProtocol`, changing squeeze chain length from `m = 1` to `m = 45` changes
`verifierCallCount` while keeping the leading `(t + k + 1)(t + k) ε*` term identical, and at
`rBits = 11, cBits = 11` (`N = 2^22`), both QRPM `stateRestorationError` and QROM
`qromStateRestorationError` are strictly below `1`. Furthermore `duplexStateRestorationVerify`
accepts a concrete constant (non-bijective) transition function `fun _ ↦ 0` for QROM sanity. -/
theorem duplex_chain_length_invariance_and_nontrivial :
    let P1 := toyDuplexProtocol 11 11 1 (by omega) (by omega) le_rfl
    let P45 := toyDuplexProtocol 11 11 45 (by omega) (by omega) (by omega)
    let fZero : (Fin 11 → ZMod 2) × (Fin 11 → ZMod 2) →
        (Fin 11 → ZMod 2) × (Fin 11 → ZMod 2) := fun _ ↦ 0
    P1.verifierCallCount = 2 ∧
    P45.verifierCallCount = 46 ∧
    P1.stateRestorationError 1 1 1 ((2 ^ 11 : ℝ≥0∞)⁻¹) 0 < 1 ∧
    P1.qromStateRestorationError 1 1 1 ((2 ^ 11 : ℝ≥0∞)⁻¹) 0 < 1 ∧
    P1.duplexStateRestorationVerify fZero
      ⟨true, (fun _ ↦ ((), (0 : Fin 2))), ()⟩ = true ∧
    (duplexChainQComp (Equiv.refl (ZMod 2 × ZMod 2)) 3 (1, 0)).Lossless .instruments ∧
    (duplexChainQComp (Equiv.refl (ZMod 2 × ZMod 2)) 3 (1, 0)).IsTotalQueryBound 3 := by
  dsimp only
  have hsr :
      (toyDuplexProtocol 11 11 1 (by omega) (by omega) le_rfl).stateRestorationError
        1 1 1 ((2 ^ 11 : ℝ≥0∞)⁻¹) 0 < 1 := by
    unfold DuplexGrindingProtocol.stateRestorationError
    refine min_lt_iff.mpr (Or.inr ?_)
    have hcm : cm26SimError (Fintype.card ((Fin 11 → ZMod 2) × (Fin 11 → ZMod 2)))
        (2 * (0 + (toyDuplexProtocol 11 11 1 (by omega) (by omega) le_rfl).verifierCallCount)) ≤
        ENNReal.ofReal (480 / 2040 + 20 / 4194297) := by
      have hcard : Fintype.card ((Fin 11 → ZMod 2) × (Fin 11 → ZMod 2)) = 4194304 := by
        simp [Fintype.card_prod]
      have hvc :
          (toyDuplexProtocol 11 11 1 (by omega) (by omega) le_rfl).verifierCallCount = 2 := by
        simp [DuplexGrindingProtocol.verifierCallCount, toyDuplexProtocol]
      rw [hcard, hvc]
      unfold cm26SimError
      rw [ite_eq_left (by norm_num)]
      refine le_trans (min_le_right _ _) (ENNReal.ofReal_le_ofReal ?_)
      have hs : (2040 : ℝ) ≤ Real.sqrt ((4194304 : ℝ) - (4 : ℕ) + 1) := by
        refine Real.le_sqrt_of_sq_le ?_
        norm_num
      have h1 : 120 * ((4 : ℕ) : ℝ) / Real.sqrt ((4194304 : ℝ) - (4 : ℕ) + 1) ≤ 480 / 2040 := by
        calc 120 * ((4 : ℕ) : ℝ) / Real.sqrt ((4194304 : ℝ) - (4 : ℕ) + 1)
            = 480 / Real.sqrt ((4194304 : ℝ) - (4 : ℕ) + 1) := by norm_num
          _ ≤ 480 / 2040 := by gcongr
      have h2 : (((4 * (4 + 1) : ℕ) : ℝ)) / ((4194304 : ℝ) - 2 * (4 : ℕ) + 1) ≤
          20 / 4194297 := by
        norm_num
      exact add_le_add h1 h2
    have hcap : Fintype.card (Fin 11 → ZMod 2) = 2048 := by simp
    have hvc : (toyDuplexProtocol 11 11 1 (by omega) (by omega) le_rfl).verifierCallCount = 2 := by
      simp [DuplexGrindingProtocol.verifierCallCount, toyDuplexProtocol]
    have hmin : (toyDuplexProtocol 11 11 1 (by omega) (by omega) le_rfl).minChalSize = 2048 := rfl
    have ht1 : ENNReal.ofReal 1 * (0 + 1 + 1 : ℕ) * (0 + 1 : ℕ) * (2 ^ 11 : ℝ≥0∞)⁻¹ =
        (2 : ℝ≥0∞) / 2048 := by
      norm_num [div_eq_mul_inv]
    have ht2 : ENNReal.ofReal 1 * ((0 + 1 + 1) * 1 : ℕ) /
        (toyDuplexProtocol 11 11 1 (by omega) (by omega) le_rfl).minChalSize =
        (2 : ℝ≥0∞) / 2048 := by
      rw [hmin]
      norm_num
    have ht3 : ENNReal.ofReal 1 *
        ((0 + (toyDuplexProtocol 11 11 1 (by omega) (by omega)
          le_rfl).verifierCallCount) ^ 3 : ℕ) /
        Fintype.card (Fin 11 → ZMod 2) = (8 : ℝ≥0∞) / 2048 := by
      rw [hvc, hcap]
      norm_num
    calc ENNReal.ofReal 1 * (0 + 1 + 1 : ℕ) * (0 + 1 : ℕ) * (2 ^ 11 : ℝ≥0∞)⁻¹ +
          ENNReal.ofReal 1 * ((0 + 1 + 1) * 1 : ℕ) /
            (toyDuplexProtocol 11 11 1 (by omega) (by omega) le_rfl).minChalSize +
          ENNReal.ofReal 1 *
            ((0 + (toyDuplexProtocol 11 11 1 (by omega) (by omega)
              le_rfl).verifierCallCount) ^ 3 : ℕ) /
            Fintype.card (Fin 11 → ZMod 2) +
          cm26SimError (Fintype.card ((Fin 11 → ZMod 2) × (Fin 11 → ZMod 2)))
            (2 * (0 +
              (toyDuplexProtocol 11 11 1 (by omega) (by omega) le_rfl).verifierCallCount))
        ≤ (2 : ℝ≥0∞) / 2048 + (2 : ℝ≥0∞) / 2048 + (8 : ℝ≥0∞) / 2048 +
            ENNReal.ofReal (480 / 2040 + 20 / 4194297) := by
              rw [ht1, ht2, ht3]
              exact add_le_add le_rfl hcm
      _ < 1 := by
            have h12 : (2 : ℝ≥0∞) / 2048 + (2 : ℝ≥0∞) / 2048 + (8 : ℝ≥0∞) / 2048 =
                ENNReal.ofReal (12 / 2048) := by
              have hadd : (2 : ℝ≥0∞) / 2048 + (2 : ℝ≥0∞) / 2048 + (8 : ℝ≥0∞) / 2048 =
                  (12 : ℝ≥0∞) / 2048 := by
                rw [← ENNReal.add_div, ← ENNReal.add_div]
                norm_num
              rw [hadd, show (12 : ℝ≥0∞) = ENNReal.ofReal 12 by norm_num,
                show (2048 : ℝ≥0∞) = ENNReal.ofReal 2048 by norm_num,
                ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2048)]
            rw [h12, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_lt_one]
            norm_num
  refine ⟨by simp [DuplexGrindingProtocol.verifierCallCount, toyDuplexProtocol],
    by simp [DuplexGrindingProtocol.verifierCallCount, toyDuplexProtocol], hsr,
    lt_of_le_of_lt
      (DuplexGrindingProtocol.qromStateRestorationError_le_stateRestorationError _ _ _ _ _ _) hsr,
    ?_, lossless_duplexChainQComp _ 3 (1, 0), isTotalQueryBound_duplexChainQComp _ 3 (1, 0)⟩
  · simp [DuplexGrindingProtocol.duplexStateRestorationVerify,
      DuplexGrindingProtocol.replayRounds, DuplexGrindingProtocol.replayRoundsAux,
      toyDuplexProtocol]

/-- Unified-state composition sanity: one bitstring state `S := Fin 8 → ZMod 2` simultaneously
carries TWO distinct rate/capacity splits (`splitKeccak : S ≃ (Fin 5 → ZMod 2) × (Fin 3 → ZMod 2)`
for Q1b sponge absorption and `splitDuplex : S ≃ (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2)` for Q2
duplex state restoration), mirroring `1088/512` and `1024/576` over `qrpmSpec S`. -/
theorem unifiedState_two_splits_sanity :
    let S := Fin 8 → ZMod 2
    let splitKeccak : S ≃ (Fin 5 → ZMod 2) × (Fin 3 → ZMod 2) :=
      { toFun := fun s ↦ (fun i ↦ s (Fin.castAdd 3 i), fun i ↦ s (Fin.natAdd 5 i))
        invFun := fun p i ↦ if hi : i.1 < 5 then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - 5, by omega⟩
        left_inv := fun s ↦ by
          funext i
          dsimp only
          split_ifs with hi
          · rfl
          · congr 1
            ext
            simp only [Fin.val_natAdd]
            omega
        right_inv := fun p ↦ by
          refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
          · simp [Fin.castAdd]
          · simp only [Fin.val_natAdd]
            split_ifs with h
            · omega
            · exact congrArg p.2 (Fin.ext (by dsimp; omega)) }
    let splitDuplex : S ≃ (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) :=
      { toFun := fun s ↦ (fun i ↦ s (Fin.castAdd 4 i), fun i ↦ s (Fin.natAdd 4 i))
        invFun := fun p i ↦ if hi : i.1 < 4 then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - 4, by omega⟩
        left_inv := fun s ↦ by
          funext i
          dsimp only
          split_ifs with hi
          · rfl
          · congr 1
            ext
            simp only [Fin.val_natAdd]
            omega
        right_inv := fun p ↦ by
          refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
          · simp [Fin.castAdd]
          · simp only [Fin.val_natAdd]
            split_ifs with h
            · omega
            · exact congrArg p.2 (Fin.ext (by dsimp; omega)) }
    (spongeAbsorbBlocks splitKeccak id [fun _ ↦ 1] (0, 0)).1 = (fun _ ↦ 1) ∧
    (duplexChain splitDuplex id 2 (0 : S)).length = 2 ∧
    Fintype.card S = 256 := by
  dsimp only
  refine ⟨?_, duplexChain_length _ _ _ _, by simp⟩
  funext i
  simp [spongeAbsorbBlocks, spongeAbsorbStep]

end Q2Sanity

end VCVioTest.QRPMAndSharedMerkle

