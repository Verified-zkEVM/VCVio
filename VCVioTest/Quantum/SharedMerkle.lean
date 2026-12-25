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

/-!
# Shared Merkle interface examples

Adapt the shared examples from `QRPMAndSharedMerkle` independently of the permutation modules.
Check mixed rounds, a metadata-dependent tree depth, repeated roots and small query budgets.
-/

public section

open Quantum VectorCommitment SharedMerkle Matrix OracleSpec BinaryTree
  MerkleTreeHashing
open scoped ENNReal Kronecker

namespace VCVioTest.SharedMerkleSanity

/-- Local linear order on `ZMod 2` (matching `VCVioTest.SaltedMerkle`). -/
local instance : LinearOrder (ZMod 2) := inferInstanceAs (LinearOrder (Fin 2))

private theorem ennrealDivLtOne {a b : ℝ≥0∞} (hb0 : b ≠ 0) (hb : b ≠ ⊤) (h : a < b) :
    a / b < 1 := by
  rw [ENNReal.div_lt_iff (Or.inl hb0) (Or.inl hb), one_mul]
  exact h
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
def dynRoundRuleWith (f : Fintype (ZMod 2)) :
    RoundShapeRule 2 1 2 (ZMod 2 × ZMod 2 × ZMod 2) (ZMod 2) (ZMod 2) (ZMod 2) where
  hasTree _stmt? i pre _plain :=
    if _ : i.1 = 0 then true else decide ((pre ⟨0, by omega⟩).1 0 = 1)
  depth stmt? i _pre _plain :=
    if _ : i.1 = 0 then 0 else if stmt? = some 1 then 2 else 1
  depth_le stmt? i _pre _plain _ := by
    split_ifs <;> omega
  hasTree0_indep _ _ _ _ _ := rfl
  depth0_indep _ _ _ _ _ := rfl
  ivExtract cm₀ D :=
    let := f
    (UnsaltedMerkle.extract zmod2QueryEncoding true 0 cm₀.2 D).1 ⟨0, by norm_num⟩

/-- Obtain the finite enumeration through a proof of finiteness to avoid work at import. -/
@[expose]
noncomputable def dynRoundRule := dynRoundRuleWith (Fintype.ofFinite (ZMod 2))

private theorem dynRoundRule_eq : dynRoundRule = dynRoundRuleWith inferInstance :=
  congrArg dynRoundRuleWith (Subsingleton.elim _ _)

/-- Statement-IV validity checker for `dynRoundRule`: requires `stmt? = some b` matching the IV
leaf at position `1` (`plainLen`). -/
@[expose]
def dynIVValid (_hk : 1 ≤ 2) (stmt? : Option (ZMod 2)) (_cm₀ : RoundCm (ZMod 2) (ZMod 2) 1)
    (σ₀ : RoundShape 2) (ans₀ : PartialVec (roundLenOf 1 σ₀) (ZMod 2)) : Bool :=
  if hσ : σ₀ = (true, ⟨0, by decide⟩) then
    decide (stmt?.isSome ∧ ans₀ ⟨1, by rw [hσ]; decide⟩ = stmt?)
  else false

/-- `dynRoundRule` satisfies `RoundIVSound` via `UnsaltedMerkle.extract_binding`.
-/
theorem dynRoundRule_ivSound :
    RoundIVSound zmod2QueryEncoding (fun _ ↦ true) dynRoundRule dynIVValid := by
  rw [dynRoundRule_eq]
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
      roundLenOf 1 ((dynRoundRuleWith inferInstance).toShapedRule.atFull
        stmt? (fun _ ↦ cm₀) ⟨0, hk⟩) = 2 := rfl
  have hsplit : DetVectorCommitment.splitRight (ℓ₁ := 1) (ℓ₂ := 2 ^ 0)
      ans₀ ⟨0, by norm_num⟩ = some (stmt?.get hsome) := by
    change ans₀ ⟨1, Nat.lt_of_lt_of_eq (Nat.lt_succ_self 1) hlen.symm⟩ = _
    exact hans.trans (Option.some_get hsome).symm
  have hres := hag hsplit
  dsimp only [RoundShapeRule.toShape, dynRoundRuleWith] at hres ⊢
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
  rw [dynRoundRule_eq]
  dsimp only
  refine ⟨SharedMerkle.multiExtract_admissible _ _ (dynRoundRuleWith inferInstance),
    rfl, rfl, rfl, ?_⟩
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

end VCVioTest.SharedMerkleSanity
