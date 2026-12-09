/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import VCVio.CryptoFoundations.MerkleTree.Salted.Extraction
public import VCVio.Quantum.VC.Merkle.Offline
public import VCVio.CryptoFoundations.MerkleTree.Unsalted.Defs
public import VCVio.CryptoFoundations.VectorCommitment.Identity
public import VCVio.Quantum.VC.Merkle.MultiExtractable
public import VCVio.Quantum.VC.SharedOracle

/-!
# Shared-oracle multi-extractability for unsalted Merkle and identity commitments (O4)

This module instantiates `Quantum.SharedIsMultiExtractableWith` for mixed plain-message (`Id`)
and unsalted Merkle (`Id × MT`) vector commitments sharing a single compressed oracle
`sharedCompressedVCOracle X Y` without commitment oracle indices.

In Aria Naraghi's post-quantum soundness analysis of leanVM
(https://ethresear.ch/t/26382, §5; https://github.com/aryaethn/leanvm-pq-soundness,
Lemmas O1 and O4):

* Plain-scalar rounds use `Id`, contributing `0` Merkle roots to the shared database.
* Merkle-bearing rounds use `Id × MT` (or pure `MT` when `plainLen = 0`) over one shared hash
  oracle `X →ₒ Y`, without per-tree domain indices or leaf salts.
* Because each recorded commitment tuple puts at most `k_c` roots into the single shared
  database `Database X Y`, online extraction grows by a factor `(k_c + 2) / 3` relative to the
  separate-oracle bound `240 w_VC t^2 / N` (yielding `80 (k_c + 2) w_VC t^2 / N` in CDHZ
  constants, or `24 (k_c + 2) min w_VC t (t - 1)^2 / N` with VCVio's sharp `24` constant), while
  `sim`, `extract`, and `offline` keep their bounds and `com` replaces `2 t + 1` with `k_c + 2 t`.

## Target statement and status

* `SharedMerkle.shared_isMultiExtractableWith`: **open target statement (left as `sorry`)** for
  the shared-oracle multi-extractability theorem (`Lemma O4` in `leanvm-pq-soundness`).
* All supporting definitions, `SharedMultiExtractor.Admissible`, `sharedMerkleErrors_monotone`,
  and `sharedMerkleErrors_le_cdhz` are completely proved with no `sorry`.
-/

public section

open Quantum OracleSpec Convexity BinaryTree
open scoped ENNReal

namespace SharedMerkle

section Family

variable {X Y LeafRole Msg : Type} {k : ℕ} (plainLen : ℕ) (hasTree : Fin k → Bool)
  (d : Fin k → ℕ)

/-- Uniform commitment type across a mixed `Id` / `Id × MT` round family: plain message vector
together with an optional Merkle root (`some rt` when `hasTree i = true`, `none` otherwise). -/
abbrev RoundCm (Msg Y : Type) (plainLen : ℕ) :=
  (Fin plainLen → Msg) × Option Y

/-- Per-position message length: `plainLen + 2 ^ (d i)` for Merkle rounds and `plainLen` for
plain-only rounds. -/
@[expose]
def roundLen (i : Fin k) : ℕ :=
  if hasTree i then plainLen + 2 ^ d i else plainLen

/-- Per-position trapdoor type. -/
@[expose]
def RoundTd (Y : Type) (d : Fin k → ℕ) (hasTree : Fin k → Bool) (i : Fin k) : Type :=
  if hasTree i then Unit × UnsaltedMerkle.Td Y (d i) else Unit

/-- Per-position opening proof type. -/
@[expose]
def RoundPf (Y : Type) (d : Fin k → ℕ) (hasTree : Fin k → Bool) (i : Fin k) : Type :=
  if hasTree i then Unit × UnsaltedMerkle.Pf Y (d i) else Unit

noncomputable instance [Fintype Y] (i : Fin k) : Fintype (RoundTd Y d hasTree i) := by
  unfold RoundTd
  split_ifs <;> infer_instance

noncomputable instance (i : Fin k) : DecidableEq (RoundTd Y d hasTree i) :=
  Classical.decEq _

instance [DecidableEq Y] (i : Fin k) : DecidableEq (RoundPf Y d hasTree i) := by
  unfold RoundPf
  split_ifs <;> infer_instance

/-- Default bottom trapdoor at position `i`. -/
@[expose]
def roundTdBot (i : Fin k) : RoundTd Y d hasTree i := by
  unfold RoundTd
  split_ifs
  · exact ((), UnsaltedMerkle.tdBot)
  · exact ()

/-- Combine the plain-message identity scheme and (when `hasTree i = true`) the unsalted Merkle
scheme into a uniform `VectorCommitment` interface at position `i`. -/
@[expose]
def roundScheme [DecidableEq X] [DecidableEq Y] [DecidableEq Msg]
    (enc : MerkleTreeHashing.QueryEncoding X LeafRole Unit Msg Y) (role : Fin k → LeafRole)
    (i : Fin k) :
    DetVectorCommitment X Y Msg (RoundCm Msg Y plainLen)
      (RoundTd Y d hasTree i) (RoundPf Y d hasTree i) (roundLen plainLen hasTree d i) := by
  unfold roundLen RoundTd RoundPf
  split_ifs with ht
  · let raw := (VectorCommitment.identityVC X Y Msg plainLen).appendNonadaptive
      (VectorCommitment.identityNonadaptiveCheck (X := X) (Y := Y) (Msg := Msg) (ℓ := plainLen))
      (UnsaltedMerkle.nonadaptiveCheck enc (role i) (d i))
    exact {
      commit := fun m ↦ do
        let z ← raw.commit m
        pure ((z.1.1, some z.1.2), z.2)
      opening := raw.opening
      check := fun cm ans pf ↦ match cm.2 with
        | none => pure false
        | some rt => raw.check (cm.1, rt) ans pf }
  · let raw := VectorCommitment.identityVC X Y Msg plainLen
    exact {
      commit := fun m ↦ do
        let z ← raw.commit m
        pure ((z.1, none), z.2)
      opening := raw.opening
      check := fun cm ans pf ↦ match cm.2 with
        | some _ => pure false
        | none => raw.check cm.1 ans pf }

/-- Shared-oracle multi-extractor for the mixed `Id` / `Id × MT` family over a single database
`Database X Y` (Definition 7.3' of `leanvm-pq-soundness`, copying plain commitments and extracting
Merkle subtrees from `some rt`). -/
@[expose]
def multiExtract [LinearOrder Y] [Fintype Y] [LinearOrder Msg] [Fintype Msg]
    (enc : MerkleTreeHashing.QueryEncoding X LeafRole Unit Msg Y) (role : Fin k → LeafRole) :
    SharedMultiExtractor k (RoundCm Msg Y plainLen)
      (DmOf (roundLen plainLen hasTree d) Msg (RoundTd Y d hasTree)) (Database X Y) where
  extract tic D i := by
    let j : Fin k := Fin.castLE tic.1.len_le i
    change PartialVec (roundLen plainLen hasTree d j) Msg × RoundTd Y d hasTree j
    unfold roundLen RoundTd
    split_ifs with ht
    · cases hrt : (tic.2 i).2 with
      | none =>
        exact (fun _ ↦ none, ((), UnsaltedMerkle.tdBot))
      | some rt =>
        let ext := UnsaltedMerkle.extract enc (role j) (d j) rt D
        let m : PartialVec (plainLen + 2 ^ d j) Msg :=
          Fin.addCases (fun a ↦ some ((tic.2 i).1 a)) ext.1
        exact (m, ((), ext.2))
    · exact (fun a ↦ some ((tic.2 i).1 a), ())

/-- The shared-oracle Merkle multi-extractor is admissible in the un-indexed sense of
`SharedMultiExtractor.Admissible` (prefix consistency holds without any distinctness guard). -/
theorem multiExtract_admissible [LinearOrder Y] [Fintype Y] [LinearOrder Msg] [Fintype Msg]
    (enc : MerkleTreeHashing.QueryEncoding X LeafRole Unit Msg Y) (role : Fin k → LeafRole) :
    (multiExtract plainLen hasTree d enc role).Admissible where
  prefix_eq _tic _D _j' _h _i := rfl

end Family

/-! ## Error functions and CDHZ comparison -/

section Errors

/-- Finite-query shared-oracle Merkle errors using VCVio's sharp `24` commutator constant and
`kc` roots per commitment tuple (`Lemma O4` with sharp VCVio constants). -/
@[expose]
noncomputable def sharedMerkleErrors (N kc dmax : ℕ) : MEErrors where
  sim := fun _ ↦ 0
  com := fun t ↦ min 4 (24 * min 1 ((kc + 2 * t : ℝ≥0∞) / N))
  extract := fun _ _ _ n ↦ SaltedMerkle.extractErrorBound (Y := Fin N) (2 ^ dmax) n
  offline := fun t wVC _ qs ↦ SaltedMerkle.merkleOfflineError N dmax t wVC qs
  online := fun t wVC _ _ ↦ min 1 (24 * (kc + 2 : ℝ≥0∞) * min wVC t * (t - 1 : ℕ) ^ 2 / N)

/-- Literal CDHZ-constant shared-oracle Merkle errors from `leanvm-pq-soundness` Lemma O4:
`com = 80(kc + 2t + 2)/N`, `extract = 8 n 2^dmax / N`,
`offline = 160 wVC t^2 / N + 16 qs (dmax + 1) / N`,
`online = 80 (kc + 2) min wVC t t^2 / N`. -/
@[expose]
noncomputable def sharedMerkleErrorsCDHZ (N kc dmax : ℕ) : MEErrors where
  sim := fun _ ↦ 0
  com := fun t ↦ min 4 (80 * (kc + 2 * t + 2 : ℝ≥0∞) / N)
  extract := fun _ _ _ n ↦ min 1 (8 * (n * (2 ^ dmax) : ℕ) / (N : ℝ≥0∞))
  offline := fun t wVC _ qs ↦
    min 1 ((160 * wVC * t ^ 2 + 16 * (qs * (dmax + 1) : ℕ)) / N)
  online := fun t wVC _ _ ↦ min 1 (80 * (kc + 2 : ℝ≥0∞) * min wVC t * t ^ 2 / N)

/-- Monotonicity of the sharp shared-oracle error bundle (`MEErrors.Monotone`). -/
theorem sharedMerkleErrors_monotone (N kc dmax : ℕ) :
    (sharedMerkleErrors N kc dmax).Monotone := by
  refine ⟨fun _ _ _ ↦ le_rfl, ?_, ?_, ?_⟩
  · intro a b hab
    simp only [sharedMerkleErrors]
    gcongr
  · intro a b hab
    rcases hab with ⟨ht, hw, _, hq⟩
    simp only [sharedMerkleErrors, SaltedMerkle.merkleOfflineError]
    gcongr
  · intro a b hab
    rcases hab with ⟨ht, hw, _, _⟩
    simp only [sharedMerkleErrors]
    gcongr

private theorem one_sub_pow_le_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    1 - (1 - x) ^ m ≤ (m : ℝ) * x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have hxm : (1 - x) ^ m ≤ 1 := pow_le_one₀ h1x (sub_le_self _ hx0)
    calc 1 - (1 - x) ^ (m + 1)
        = (1 - (1 - x) ^ m) + (1 - x) ^ m * x := by ring
      _ ≤ (m : ℝ) * x + 1 * x := by gcongr
      _ = ((m + 1 : ℕ) : ℝ) * x := by push_cast; ring

/-- The sharp shared-oracle Merkle error bundle is everywhere bounded above by the literal
CDHZ-constant bundle of `leanvm-pq-soundness` Lemma O4. -/
theorem sharedMerkleErrors_le_cdhz {N : ℕ} (hN : 0 < N) (kc dmax : ℕ) :
    sharedMerkleErrors N kc dmax ≤ sharedMerkleErrorsCDHZ N kc dmax := by
  rw [MEErrors.le_def]
  refine ⟨le_rfl, ?_, ?_, ?_, ?_⟩
  · intro t
    simp only [sharedMerkleErrors, sharedMerkleErrorsCDHZ]
    refine min_le_min le_rfl ?_
    calc 24 * min 1 ((kc + 2 * t : ℝ≥0∞) / N)
        ≤ 24 * ((kc + 2 * t : ℝ≥0∞) / N) := by gcongr; exact min_le_right _ _
      _ ≤ 80 * ((kc + 2 * t + 2 : ℝ≥0∞) / N) :=
          mul_le_mul (by norm_num) (ENNReal.div_le_div_right le_self_add _) bot_le bot_le
      _ = 80 * (kc + 2 * t + 2 : ℝ≥0∞) / N := (mul_div_assoc _ _ _).symm
  · intro t wVC wME n
    simp only [sharedMerkleErrors, sharedMerkleErrorsCDHZ, SaltedMerkle.extractErrorBound,
      Fintype.card_fin]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hinv0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hNpos.le
    have hinv1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
    refine le_min ?_ ?_
    · rw [ENNReal.ofReal_le_one]
      exact sub_le_self _ (pow_nonneg (sub_nonneg.mpr hinv1) _)
    · have hreal : 1 - (1 - (N : ℝ)⁻¹) ^ (2 * n * (2 * 2 ^ dmax - 1)) ≤
          ((8 * (n * 2 ^ dmax) : ℕ) : ℝ) / N := by
        refine (one_sub_pow_le_mul hinv0 hinv1 _).trans ?_
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_right ?_ hinv0
        have hmul : 2 * n * (2 * 2 ^ dmax - 1) ≤ 8 * (n * 2 ^ dmax) := by
          calc 2 * n * (2 * 2 ^ dmax - 1)
              ≤ 2 * n * (2 * 2 ^ dmax) := Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
            _ = 4 * (n * 2 ^ dmax) := by ring
            _ ≤ 8 * (n * 2 ^ dmax) := by omega
        exact_mod_cast hmul
      refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
      rw [ENNReal.ofReal_div_of_pos hNpos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      simp [Nat.cast_mul, Nat.cast_pow]
  · intro t wVC wME qs
    simp only [sharedMerkleErrors, sharedMerkleErrorsCDHZ, SaltedMerkle.merkleOfflineError]
    refine min_le_min le_rfl ?_
    have h1 : 2 * min (24 * (t : ℝ≥0∞) * min wVC t * (t - 1 : ℕ))
        ((7 * (t : ℝ≥0∞) + 5) * t * min wVC t / 4) ≤ 160 * wVC * t ^ 2 := by
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp
      · have ht1 : (1 : ℝ≥0∞) ≤ (t : ℝ≥0∞) := by exact_mod_cast ht
        have hw : min wVC (t : ℝ≥0∞) ≤ wVC := min_le_left _ _
        calc 2 * min (24 * (t : ℝ≥0∞) * min wVC t * (t - 1 : ℕ))
              ((7 * (t : ℝ≥0∞) + 5) * t * min wVC t / 4)
            ≤ 2 * ((7 * (t : ℝ≥0∞) + 5) * t * min wVC t / 4) := by
                gcongr; exact min_le_right _ _
          _ ≤ 2 * ((7 * (t : ℝ≥0∞) + 5 * t) * t * wVC / 4) := by
                have h5 : (5 : ℝ≥0∞) ≤ 5 * t := by
                  calc (5 : ℝ≥0∞) = 5 * 1 := (mul_one 5).symm
                    _ ≤ 5 * t := by gcongr
                gcongr
          _ = 6 * wVC * t ^ 2 := by
                have h24 : (24 : ℝ≥0∞) / 4 = 6 := by
                  rw [show (24 : ℝ≥0∞) = 6 * 4 by norm_num, ENNReal.mul_div_cancel_right]
                  · norm_num
                  · norm_num
                rw [show 7 * (t : ℝ≥0∞) + 5 * t = 12 * t by ring]
                rw [show 2 * ((12 * (t : ℝ≥0∞)) * t * wVC / 4) =
                    ((24 : ℝ≥0∞) / 4) * (wVC * t ^ 2) by
                  simp only [div_eq_mul_inv]; ring]
                rw [h24]
                ring
          _ ≤ 160 * wVC * t ^ 2 := by gcongr; norm_num
    exact ENNReal.div_le_div_right
      (add_le_add h1 (mul_le_mul_of_nonneg_right (by norm_num) bot_le)) _
  · intro t wVC wME wRec
    simp only [sharedMerkleErrors, sharedMerkleErrorsCDHZ]
    refine min_le_min le_rfl ?_
    gcongr
    · norm_num
    · exact Nat.sub_le t 1

end Errors

/-! ## Open target statement (O4) -/

universe v w

open scoped Classical in
/-- **Target (O4): post-quantum multi-extractability of shared-oracle unsalted Merkle and
identity commitments.**

Stated over one shared compressed oracle `sharedCompressedVCOracle X Y` with un-indexed
`SharedTpIC` tuples and `SharedMultiExtractor.Admissible` (CDHZ Definition 7.3' / `Lemma O4` of
`https://ethresear.ch/t/26382` and `https://github.com/aryaethn/leanvm-pq-soundness`), where at
most `kc` positions of the round family carry a Merkle tree (`hasTree i = true`). -/
theorem shared_isMultiExtractableWith
    {X Y LeafRole Msg Z : Type} {k plainLen kc dmax : ℕ}
    [Fintype X] [DecidableEq X] [Fintype Y] [LinearOrder Y] [AddCommGroup Y]
    [Fintype Msg] [LinearOrder Msg] [Fintype Z] [DecidableEq Z] [AddGroup Z]
    (enc : MerkleTreeHashing.QueryEncoding X LeafRole Unit Msg Y)
    (hasTree : Fin k → Bool) (role : Fin k → LeafRole) (d : Fin k → ℕ)
    (hkc : (Finset.univ.filter fun i : Fin k ↦ hasTree i = true).card ≤ kc)
    (hd : ∀ i, hasTree i = true → d i ≤ dmax)
    (code : TpDCode k (DmOf (roundLen plainLen hasTree d) Msg (RoundTd Y d hasTree)) Z) :
    SharedIsMultiExtractableWith.{v, w}
      (fun i ↦ (roundScheme plainLen hasTree d enc role i).toVectorCommitment)
      (sharedCompressedVCOracle X Y) (multiExtract plainLen hasTree d enc role) code
      (StdSimplex.barycenter : StdSimplex ℝ (X → Y))
      (fun H ↦ (sharedRomVCOracle X Y H).mixedRuntime)
      (sharedMerkleErrors (Fintype.card Y) kc dmax) := by
  sorry

end SharedMerkle
