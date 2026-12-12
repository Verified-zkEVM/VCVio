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

This module instantiates `Quantum.ShapedIsMultiExtractableWith` for mixed plain-message (`Id`)
and unsalted Merkle (`Id × MT`) vector commitments sharing a single compressed oracle
`sharedCompressedVCOracle X Y` without commitment oracle indices, with **shape-dependent**
tree indicators `hasTree` and depths `d` determined by data absorbed before each root (step `(j)`
of `Lemma O4`).

In Aria Naraghi's post-quantum soundness analysis of leanVM
(`https://ethresear.ch/t/26382`, §5; `https://github.com/aryaethn/leanvm-pq-soundness`,
Lemmas O1 and O4, and `l10-report.md`):

* Plain-scalar rounds use `Id`, contributing `0` Merkle roots to the shared database.
* Merkle-bearing rounds use `Id × MT` (or pure `MT` when `plainLen = 0`) over one shared hash
  oracle `X →ₒ Y`, without per-tree domain indices or leaf salts.
* **Shape-dependent tree patterns (`O4` step `(j)`):** In leanVM, the prover announces eight
  sizes in the first round, and each WHIR tree's depth and tree pattern (`3` to `6` trees across
  the `60` allowed shapes) follow from those scalars, the bytecode length committed by the IV at
  position `0`, and constants — all fixed before the tree root is absorbed. Here `RoundShapeRule`
  lets `hasTree` and `depth` at position `i` depend on `(stmt?, strictPrefix, curPlain)` while
  preserving `SharedMultiExtractor.Admissible.prefix_eq` and keeping error bounds dependent only on
  `kc` and `dmax`.
* **Statement IV counting (`kc` vs `kc + 1`):** If the statement-IV commitment shares the same
  hash oracle and input-length class as the Merkle trees, `kc` must count it as well (`kc + 1`);
  in Aria's two-oracle draft it sits on its own input-length class.
* **Offline saltless binding (`sharedMerkleErrors.offline`):** `SaltedMerkle.merkleOfflineError`
  transfers intact without leaf salts because offline binding comes from collision-freeness in
  the shared database and checked-batch distances rather than salt randomness.

## Target statement and status

* `SharedMerkle.shared_isMultiExtractableWith`: **open target statement (left as `sorry`)** for
  the shape-dependent shared-oracle multi-extractability theorem (`Lemma O4`).
* All supporting definitions, `SharedMerkle.multiExtract_admissible`,
  `SharedMerkle.sharedMerkleErrors_monotone`, and `SharedMerkle.sharedMerkleErrors_le_cdhz` are
  completely proved with no `sorry`.
-/

public section

open Quantum OracleSpec Convexity BinaryTree
open scoped ENNReal

namespace SharedMerkle

section Family

variable {X Y LeafRole Msg Stmt : Type} {k plainLen dmax : ℕ}

/-- Uniform commitment type across a mixed `Id` / `Id × MT` round family: plain message vector
together with a digest slot `Y` (`0` is used when no tree is present at that round). -/
abbrev RoundCm (Msg Y : Type) (plainLen : ℕ) :=
  (Fin plainLen → Msg) × Y

/-- Runtime shape `(hasTree, depth)` at a round, bounded by `dmax`. -/
abbrev RoundShape (dmax : ℕ) : Type :=
  Bool × Fin (dmax + 1)

/-- Per-shape message length: `plainLen + 2 ^ σ.2.1` when `σ.1 = true`, and `plainLen` when
`σ.1 = false`. -/
@[expose]
def roundLenOf (plainLen : ℕ) (σ : RoundShape dmax) : ℕ :=
  if σ.1 then plainLen + 2 ^ σ.2.1 else plainLen

/-- Per-shape trapdoor type. -/
@[expose]
def RoundTd (Y : Type) (σ : RoundShape dmax) : Type :=
  if σ.1 then Unit × UnsaltedMerkle.Td Y σ.2.1 else Unit

/-- Per-shape opening proof type. -/
@[expose]
def RoundPf (Y : Type) (σ : RoundShape dmax) : Type :=
  if σ.1 then Unit × UnsaltedMerkle.Pf Y σ.2.1 else Unit

noncomputable instance [Fintype Y] (σ : RoundShape dmax) : Fintype (RoundTd Y σ) := by
  unfold RoundTd
  split_ifs <;> infer_instance

noncomputable instance (σ : RoundShape dmax) : DecidableEq (RoundTd Y σ) :=
  Classical.decEq _

instance [DecidableEq Y] (σ : RoundShape dmax) : DecidableEq (RoundPf Y σ) := by
  unfold RoundPf
  split_ifs <;> infer_instance

/-- Default bottom trapdoor for shape `σ`. -/
@[expose]
def roundTdBot (σ : RoundShape dmax) : RoundTd Y σ := by
  unfold RoundTd
  split_ifs
  · exact ((), UnsaltedMerkle.tdBot)
  · exact ()

/-- Deterministic plain-or-Merkle vector commitment at round `i` and shape `σ`. -/
@[expose]
def roundSchemeAt [Zero Y] [DecidableEq X] [DecidableEq Y] [DecidableEq Msg]
    (enc : MerkleTreeHashing.QueryEncoding X LeafRole Unit Msg Y) (role : Fin k → LeafRole)
    (i : Fin k) (σ : RoundShape dmax) :
    DetVectorCommitment X Y Msg (RoundCm Msg Y plainLen)
      (RoundTd Y σ) (RoundPf Y σ) (roundLenOf plainLen σ) := by
  unfold roundLenOf RoundTd RoundPf
  split_ifs with ht
  · let raw := (VectorCommitment.identityVC X Y Msg plainLen).appendNonadaptive
      (VectorCommitment.identityNonadaptiveCheck (X := X) (Y := Y) (Msg := Msg) (ℓ := plainLen))
      (UnsaltedMerkle.nonadaptiveCheck enc (role i) σ.2.1)
    exact {
      commit := raw.commit
      opening := raw.opening
      check := raw.check }
  · let raw := VectorCommitment.identityVC X Y Msg plainLen
    exact {
      commit := fun m ↦ do
        let z ← raw.commit m
        pure ((z.1, 0), z.2)
      opening := raw.opening
      check := fun cm ans pf ↦ raw.check cm.1 ans pf }

/-- Shape-indexed family of `k` mixed `Id` / `Id × MT` schemes over the shared oracle `X →ₒ Y`.
-/
@[expose]
noncomputable def roundShapedFamily (k plainLen dmax : ℕ) [Zero Y] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] [DecidableEq Msg]
    (enc : MerkleTreeHashing.QueryEncoding X LeafRole Unit Msg Y) (role : Fin k → LeafRole) :
    ShapedVCFamily k X Y Msg (RoundCm Msg Y plainLen) (RoundShape dmax) where
  len _ σ := roundLenOf plainLen σ
  Td _ σ := RoundTd Y σ
  Pf _ σ := RoundPf Y σ
  tdFintype _ _ := inferInstance
  tdDecidableEq _ _ := inferInstance
  pfDecidableEq _ _ := inferInstance
  vc i σ := (roundSchemeAt enc role i σ).toVectorCommitment

/-- Classical table check matching `roundSchemeAt enc role i σ` against a partial table `D`. -/
@[expose]
def roundCheckOn [DecidableEq X] [DecidableEq Y] [DecidableEq Msg]
    (enc : MerkleTreeHashing.QueryEncoding X LeafRole Unit Msg Y) (role : Fin k → LeafRole)
    (i : Fin k) (σ : RoundShape dmax) (D : X → Option Y) (cm : RoundCm Msg Y plainLen)
    (ans : PartialVec (roundLenOf plainLen σ) Msg) (pf : RoundPf Y σ) : Bool := by
  unfold roundLenOf at ans
  unfold RoundPf at pf
  split_ifs at ans pf with ht
  · exact decide (PartialVec.Agrees (fun a ↦ some (cm.1 a)) (DetVectorCommitment.splitLeft ans)) &&
      UnsaltedMerkle.checkOn enc (role i) σ.2.1 D cm.2 (DetVectorCommitment.splitRight ans) pf.2
  · exact decide (PartialVec.Agrees (fun a ↦ some (cm.1 a)) ans)

/-- Shape-dependent schedule for `O4` step `(j)`: `hasTree` and `depth` at position `i` depend
only on statement metadata `Option Stmt` (recovered from position `0` in the database by
`ivExtract`), strictly earlier commitments `pre`, and the current round's plain message.
Position `0` is independent of `stmt?` itself so IV extraction and checking are non-circular. -/
structure RoundShapeRule (k plainLen dmax : ℕ) (X Y Msg Stmt : Type) where
  /-- Whether round `i` carries a Merkle root. -/
  hasTree : Option Stmt → (i : Fin k) → (Fin i.1 → RoundCm Msg Y plainLen) →
    (Fin plainLen → Msg) → Bool
  /-- Tree depth at round `i` when `hasTree = true`. -/
  depth : Option Stmt → (i : Fin k) → (Fin i.1 → RoundCm Msg Y plainLen) →
    (Fin plainLen → Msg) → ℕ
  /-- Every active tree depth is bounded by `dmax`. -/
  depth_le : ∀ stmt? i pre plain, hasTree stmt? i pre plain = true →
    depth stmt? i pre plain ≤ dmax
  /-- Position `0`'s tree presence does not depend on `stmt?`. -/
  hasTree0_indep : ∀ (hk : 0 < k) s₁ s₂ pre plain,
    hasTree s₁ ⟨0, hk⟩ pre plain = hasTree s₂ ⟨0, hk⟩ pre plain
  /-- Position `0`'s depth does not depend on `stmt?`. -/
  depth0_indep : ∀ (hk : 0 < k) s₁ s₂ pre plain,
    depth s₁ ⟨0, hk⟩ pre plain = depth s₂ ⟨0, hk⟩ pre plain
  /-- Extract statement metadata from the first commitment `cm₀` in database `D`. -/
  ivExtract : RoundCm Msg Y plainLen → Database X Y → Option Stmt

namespace RoundShapeRule

/-- Convert a `RoundShapeRule` into a bounded `RoundShape dmax` choice, clamping `depth` safely
below `dmax` via `Fin (dmax + 1)`. -/
@[expose]
def toShape (rule : RoundShapeRule k plainLen dmax X Y Msg Stmt) (stmt? : Option Stmt)
    (i : Fin k) (pre : Fin i.1 → RoundCm Msg Y plainLen) (plain : Fin plainLen → Msg) :
    RoundShape dmax :=
  let ht := rule.hasTree stmt? i pre plain
  let d := min (rule.depth stmt? i pre plain) dmax
  (ht, ⟨d, Nat.lt_succ_of_le (min_le_right _ _)⟩)

/-- Forgetful projection to `Quantum.ShapedRule`. -/
@[expose]
def toShapedRule (rule : RoundShapeRule k plainLen dmax X Y Msg Stmt) :
    ShapedRule k (RoundCm Msg Y plainLen) (Fin plainLen → Msg) Stmt (RoundShape dmax) where
  plainOf := Prod.fst
  shapeAt := rule.toShape

theorem toShape_depth_eq {rule : RoundShapeRule k plainLen dmax X Y Msg Stmt}
    {stmt? : Option Stmt} {i : Fin k} {pre : Fin i.1 → RoundCm Msg Y plainLen}
    {plain : Fin plainLen → Msg} (ht : rule.hasTree stmt? i pre plain = true) :
    (rule.toShape stmt? i pre plain).2.1 = rule.depth stmt? i pre plain :=
  min_eq_left (rule.depth_le stmt? i pre plain ht)

end RoundShapeRule

/-- Soundness contract tying `ivValid` in offline checks to `rule.ivExtract` on any
collision-free database `D`: whenever position `0` is accepted in `D` and `ivValid` accepts
`stmt?`, `rule.ivExtract cm₀ D` recovers `stmt?`. -/
@[expose]
def RoundIVSound [DecidableEq X] [DecidableEq Y] [DecidableEq Msg]
    (enc : MerkleTreeHashing.QueryEncoding X LeafRole Unit Msg Y) (role : Fin k → LeafRole)
    (rule : RoundShapeRule k plainLen dmax X Y Msg Stmt)
    (ivValid : ∀ (_hk : 1 ≤ k) (_stmt? : Option Stmt) (_cm₀ : RoundCm Msg Y plainLen)
      (σ₀ : RoundShape dmax), PartialVec (roundLenOf plainLen σ₀) Msg → Bool) : Prop :=
  ∀ (hk : 1 ≤ k) (D : Database X Y), D ∈ UnsaltedMerkle.collisionFree →
    ∀ (stmt? : Option Stmt) (cm₀ : RoundCm Msg Y plainLen)
      (ans₀ : PartialVec (roundLenOf plainLen
        (rule.toShapedRule.atFull stmt? (fun _ ↦ cm₀) ⟨0, hk⟩)) Msg)
      (pf₀ : RoundPf Y (rule.toShapedRule.atFull stmt? (fun _ ↦ cm₀) ⟨0, hk⟩)),
      ivValid hk stmt? cm₀ (rule.toShapedRule.atFull stmt? (fun _ ↦ cm₀) ⟨0, hk⟩) ans₀ = true →
      roundCheckOn enc role ⟨0, hk⟩ _ D cm₀ ans₀ pf₀ = true →
      rule.ivExtract cm₀ D = stmt?

/-- Shape-dependent shared-oracle multi-extractor for the mixed `Id` / `Id × MT` family over a
single database `Database X Y` (CDHZ Def. 7.3' + `O4` step `(j)`): recovers statement metadata from
`tic`'s position `0` and `D`, determines `(hasTree, d)` from `(stmt?, strictPrefix, curPlain)`, and
extracts plain scalars and Merkle subtrees at that shape. -/
@[expose]
def multiExtract [Zero Y] [LinearOrder Y] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [LinearOrder Msg] [Fintype Msg] [DecidableEq Msg]
    (enc : MerkleTreeHashing.QueryEncoding X LeafRole Unit Msg Y) (role : Fin k → LeafRole)
    (rule : RoundShapeRule k plainLen dmax X Y Msg Stmt) :
    SharedMultiExtractor k (RoundCm Msg Y plainLen)
      (ShapedDm (roundShapedFamily (Y := Y) (Msg := Msg) k plainLen dmax enc role))
      (Database X Y) where
  extract tic D i := by
    let j : Fin k := Fin.castLE tic.1.len_le i
    let stmt? := rule.ivExtract (tic.2 ⟨0, tic.1.len_pos⟩) D
    let σ := rule.toShapedRule.atTuple stmt? tic i
    refine ⟨σ, ?_⟩
    change PartialVec (roundLenOf plainLen σ) Msg × RoundTd Y σ
    unfold roundLenOf RoundTd
    split_ifs with ht
    · let ext := UnsaltedMerkle.extract enc (role j) σ.2.1 (tic.2 i).2 D
      let m : PartialVec (plainLen + 2 ^ σ.2.1) Msg :=
        Fin.addCases (fun a ↦ some ((tic.2 i).1 a)) ext.1
      exact (m, ((), ext.2))
    · exact (fun a ↦ some ((tic.2 i).1 a), ())

/-- The shape-dependent shared-oracle Merkle multi-extractor satisfies
`SharedMultiExtractor.Admissible` (`prefix_eq`), because `stmt?`, the strict prior prefix, and the
current round's plain message are invariant under taking prefixes. -/
theorem multiExtract_admissible [Zero Y] [LinearOrder Y] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [LinearOrder Msg] [Fintype Msg] [DecidableEq Msg] {Stmt : Type}
    (enc : MerkleTreeHashing.QueryEncoding X LeafRole Unit Msg Y) (role : Fin k → LeafRole)
    (rule : RoundShapeRule k plainLen dmax X Y Msg Stmt) :
    (multiExtract enc role rule).Admissible where
  prefix_eq _tic _D _j' _h _i := rfl

end Family

/-! ## Error functions and CDHZ comparison -/

section Errors

/-- Finite-query shared-oracle Merkle errors using VCVio's sharp `24` commutator constant and
`kc` roots per commitment tuple (`Lemma O4` with sharp VCVio constants). When the statement-IV
commitment shares the hash oracle and length class with the trees, instantiate `kc` with `kc + 1`.

Notice `offline` reuses `SaltedMerkle.merkleOfflineError`: its derivation bounds collision
probability in the shared database plus checked-batch distances without using leaf salts, so
binding transfers verbatim to unsalted trees. -/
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
/-- **Target (O4): post-quantum multi-extractability of shape-dependent shared-oracle unsalted
Merkle and identity commitments.**

Stated over one shared compressed oracle `sharedCompressedVCOracle X Y` with un-indexed
`SharedTpIC` tuples and `SharedMultiExtractor.Admissible` (CDHZ Definition 7.3' / `Lemma O4` step
`(j)`), where `rule` computes each round's tree presence and depth solely from data absorbed before
that root (`stmt?`, prior commitment prefix, and current plain scalars), with at most `kc` active
trees per tuple and depths bounded by `dmax`. If the statement IV sits on the same oracle class as
the Merkle trees, `kc` should count it (`kc + 1`). -/
theorem shared_isMultiExtractableWith
    {X Y LeafRole Msg Stmt Z : Type} {k plainLen kc dmax : ℕ}
    [Fintype X] [DecidableEq X] [Fintype Y] [LinearOrder Y] [AddCommGroup Y]
    [Fintype Msg] [LinearOrder Msg] [DecidableEq Msg]
    [Fintype Z] [DecidableEq Z] [AddGroup Z]
    (enc : MerkleTreeHashing.QueryEncoding X LeafRole Unit Msg Y)
    (role : Fin k → LeafRole)
    (rule : RoundShapeRule k plainLen dmax X Y Msg Stmt)
    (ivValid : ∀ (hk : 1 ≤ k) (stmt? : Option Stmt) (cm₀ : RoundCm Msg Y plainLen)
      (σ₀ : RoundShape dmax), PartialVec (roundLenOf plainLen σ₀) Msg → Bool)
    (_hiv : RoundIVSound enc role rule ivValid)
    (_hkc : ∀ (stmt? : Option Stmt) (cm : Fin k → RoundCm Msg Y plainLen),
      (Finset.univ.filter fun i : Fin k ↦
        (rule.toShapedRule.atFull stmt? cm i).1 = true).card ≤ kc)
    (code : TpDCode k (ShapedDm (roundShapedFamily (Y := Y) (Msg := Msg) k plainLen dmax
      enc role)) Z) :
    ShapedIsMultiExtractableWith.{v, w}
      (roundShapedFamily (Y := Y) (Msg := Msg) k plainLen dmax enc role)
      rule.toShapedRule
      (fun hk c ↦ ivValid hk c.stmt? (c.cm ⟨0, hk⟩)
        (rule.toShapedRule.atFull c.stmt? c.cm ⟨0, hk⟩) (c.ans ⟨0, hk⟩))
      (sharedCompressedVCOracle X Y) (multiExtract enc role rule) code
      (StdSimplex.barycenter : StdSimplex ℝ (X → Y))
      (fun H ↦ (sharedRomVCOracle X Y H).mixedRuntime)
      (sharedMerkleErrors (Fintype.card Y) kc dmax) := by
  sorry

end SharedMerkle
