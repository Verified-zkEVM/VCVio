/-
Copyright (c) 2026 VCVio Contributors, Quang Dao, Shared Merkle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors, Quang Dao, Shared Merkle contributors
-/

module

public import VCVio.Quantum.VC.Merkle.Shared.Stability

/-!
# Validity and binding of shaped Merkle openings

At the selected shape each generated opening passes. On a collision-free database an
accepted full opening fixes the relevant contents and proof data. Counting vertices as in
`SaltedMerkle` bounds the lengths of the unsalted authentication logs.
-/

public section

section

/-! Deterministic parts of P3 and P4. The projection equation for the actual extractor
is definitional. The data expression below is factored from SharedMultiExtractable.lean,
VCVio contributors, Apache 2.0. -/
open Quantum OracleSpec MerkleTreeHashing DetVectorCommitment
namespace SharedMerkle.Localized

variable {X Y LeafRole Msg Stmt : Type} {k plainLen dmax : ℕ}
  [Zero Y] [LinearOrder Y] [Fintype Y] [DecidableEq X] [LinearOrder Msg] [Fintype Msg]
  (enc : QueryEncoding X LeafRole Unit Msg Y) (role : Fin k → LeafRole)
  (rule : RoundShapeRule k plainLen dmax X Y Msg Stmt)

omit [LinearOrder Msg] [Fintype Msg] in
theorem split_dom {l m : ℕ} (ans : PartialVec (l + m) Msg) :
    splitSetRight (ℓ₁ := l) (ℓ₂ := m) ans.dom =
      PartialVec.dom (splitRight (ℓ₁ := l) (ℓ₂ := m) ans) := by
  ext i
  simp [splitSetRight, splitRight, PartialVec.mem_dom]

theorem valid_at (i : Fin k) (cm : RoundCm Msg Y plainLen)
    (D : Database X Y) (σ : RoundShape dmax) :
    let d := dataAt enc role i cm D σ
    roundCheckOn enc role i σ D cm d.1
      ((roundSchemeAt enc role i σ).opening d.1.dom d.2) = true := by
  rcases σ with ⟨flag, depth⟩
  cases flag
  · change decide (PartialVec.Agrees (fun a => some (cm.1 a)) (fun a => some (cm.1 a))) = true
    exact decide_eq_true (fun _ _ h => h)
  · let e := UnsaltedMerkle.extract enc (role i) depth.val cm.2 D
    let m : PartialVec (plainLen + 2 ^ depth.val) Msg :=
      Fin.addCases (fun a => some (cm.1 a)) e.1
    change (decide (PartialVec.Agrees (fun a => some (cm.1 a)) (splitLeft m)) &&
      UnsaltedMerkle.checkOn enc (role i) depth.val D cm.2
        (splitRight m) (UnsaltedMerkle.opening _ (splitSetRight m.dom) e.2)) = true
    have hr : splitRight (ℓ₁ := plainLen) m = e.1 := by
      funext j
      simp [splitRight, m]
    rw [Bool.and_eq_true, split_dom, hr]
    refine ⟨decide_eq_true ?_, UnsaltedMerkle.extract_valid enc (role i) _ _ _⟩
    intro a b h
    simpa [splitLeft, m] using h

theorem binding_at (i : Fin k) (cm : RoundCm Msg Y plainLen)
    (D : Database X Y) (hD : D ∈ UnsaltedMerkle.collisionFree) (σ : RoundShape dmax)
    (ans : PartialVec (roundLenOf plainLen σ) Msg) (pf : RoundPf Y σ)
    (hc : roundCheckOn enc role i σ D cm ans pf = true) :
    let d := dataAt enc role i cm D σ
    PartialVec.Agrees d.1 ans ∧
      (roundSchemeAt enc role i σ).opening ans.dom d.2 = pf := by
  rcases σ with ⟨flag, depth⟩
  cases flag
  · exact ⟨of_decide_eq_true hc, rfl⟩
  · change PartialVec (plainLen + 2 ^ depth.val) Msg at ans
    change Unit × UnsaltedMerkle.Pf Y depth.val at pf
    change (decide (PartialVec.Agrees (fun a => some (cm.1 a)) (splitLeft ans)) &&
      UnsaltedMerkle.checkOn enc (role i) depth.val D cm.2 (splitRight ans) pf.2) = true at hc
    rw [Bool.and_eq_true] at hc
    obtain ⟨hl, hr⟩ := hc
    have hleft := of_decide_eq_true hl
    obtain ⟨ha, hpf⟩ := UnsaltedMerkle.extract_binding enc (role i) hD hr
    let e := UnsaltedMerkle.extract enc (role i) depth.val cm.2 D
    constructor
    · change PartialVec.Agrees (Fin.addCases (fun a => some (cm.1 a)) e.1) ans
      intro j
      induction j using Fin.addCases with
      | left a => simpa [splitLeft] using hleft a
      | right a => simpa [splitRight, e] using ha a
    · change ((), UnsaltedMerkle.opening depth.val (splitSetRight ans.dom) e.2) = pf
      rw [split_dom, hpf]

theorem extract_valid (tic : SharedTpIC k (RoundCm Msg Y plainLen))
    (D : Database X Y) (a : Fin tic.1.len) :
    let d := (multiExtract enc role rule).extract tic D a
    let i := Fin.castLE tic.1.len_le a
    roundCheckOn enc role i d.1 D (tic.2 a) d.2.1
      ((roundSchemeAt enc role i d.1).opening d.2.1.dom d.2.2) = true :=
  valid_at enc role _ _ _ (rule.toShapedRule.atTuple
    (rule.ivExtract (tic.2 ⟨0, tic.1.len_pos⟩) D) tic a)

theorem full_binding (hk : 1 ≤ k) (D : Database X Y)
    (hD : D ∈ UnsaltedMerkle.collisionFree)
    (ivValid : ∀ (_hk : 1 ≤ k) (_s : Option Stmt) (_cm : RoundCm Msg Y plainLen)
      (σ : RoundShape dmax), PartialVec (roundLenOf plainLen σ) Msg → Bool)
    (hiv : RoundIVSound enc role rule ivValid)
    (s : Option Stmt) (cm : Fin k → RoundCm Msg Y plainLen)
    (ans : ∀ i, PartialVec (roundLenOf plainLen (rule.toShapedRule.atFull s cm i)) Msg)
    (pf : ∀ i, RoundPf Y (rule.toShapedRule.atFull s cm i))
    (hv : ivValid hk s (cm ⟨0, hk⟩) (rule.toShapedRule.atFull s cm ⟨0, hk⟩) (ans ⟨0, hk⟩) = true)
    (hc : ∀ i, roundCheckOn enc role i _ D (cm i) (ans i) (pf i) = true) (i : Fin k) :
    ∃ (m : PartialVec (roundLenOf plainLen (rule.toShapedRule.atFull s cm i)) Msg)
      (td : RoundTd Y (rule.toShapedRule.atFull s cm i)),
      (multiExtract enc role (localizeIV enc rule)).extract (SharedTpIC.full hk cm) D i =
        ⟨rule.toShapedRule.atFull s cm i, m, td⟩ ∧
      PartialVec.Agrees m (ans i) ∧
      (roundSchemeAt enc role i (rule.toShapedRule.atFull s cm i)).opening
        (ans i).dom td = pf i := by
  let z : Fin k := ⟨0, hk⟩
  have hz : rule.toShapedRule.atFull s (fun _ => cm z) z =
      rule.toShapedRule.atFull s cm z := by
    have he : strictPrefixFull (fun _ => cm z) z = strictPrefixFull cm z :=
      funext fun j => Fin.elim0 j
    rw [ShapedRule.atFull, ShapedRule.atFull, he]
  have hv' := localizeIV_sound enc rule role ivValid hiv hk D hD s (cm z)
  rw [localizeIV_toShapedRule, hz] at hv'
  have hm := hv' _ _ hv (hc z)
  let d := dataAt enc role i (cm i) D (rule.toShapedRule.atFull s cm i)
  refine ⟨d.1, d.2, ?_, binding_at enc role i (cm i) D hD _ _ _ (hc i)⟩
  change (⟨rule.toShapedRule.atFull ((localizeIV enc rule).ivExtract (cm z) D) cm i,
      dataAt enc role i (cm i) D
        (rule.toShapedRule.atFull ((localizeIV enc rule).ivExtract (cm z) D) cm i)⟩ :
    ShapedDm (roundShapedFamily k plainLen dmax enc role) i) = _
  rw [hm]
  rfl

end SharedMerkle.Localized
end

section

open OracleSpec BinaryTree MerkleTreeHashing DetVectorCommitment
namespace SharedMerkle.Localized

variable {X Y LeafRole Msg : Type} {k plainLen dmax : ℕ}
  [DecidableEq X] [DecidableEq Y] (enc : QueryEncoding X LeafRole Unit Msg Y)

open UnsaltedMerkle in
theorem vertex_budget (r : LeafRole) {d : ℕ} (rt : Y)
    (ans : PartialVec (2 ^ d) Msg) (Q : Finset (Fin (2 ^ d))) (td : Td Y d)
    (log : QueryLog (X →ₒ Y)) (h : pairs enc r d rt ans (opening d Q td) = some log) :
    log.length ≤ 2 * 2 ^ d - 1 := by
  let inputs : SkeletonLeafIndex (Skeleton.perfect d) → Option X := fun i =>
    (ans ((SkeletonLeafIndex.perfectEquiv d).symm i)).map (enc.leaf r)
  have hsub : ∀ q ∈ log, q ∈ treeLog (enc.node ()) td inputs rt := by
    unfold pairs at h
    split_ifs at h
    cases h
    intro q hq
    rw [List.mem_dedup, List.mem_flatMap] at hq
    obtain ⟨i, _, hq⟩ := hq
    cases ha : ans i <;> cases hp : opening d Q td i <;>
      simp only [ha, hp, entryLog, List.not_mem_nil] at hq
    rename_i a pp
    exact pathLog_subset_treeLog (enc.node ()) td inputs rt _ _ (path_of_opening_eq_some hp)
      (leaf := enc.leaf r a) (by simp [inputs, ha]) q
      (by simpa only [leafLog, List.mem_rotate] using hq)
  have hn : log.Nodup := by
    unfold pairs at h
    split_ifs at h
    cases h
    exact List.nodup_dedup _
  calc log.length = log.toFinset.card := (List.toFinset_card_of_nodup hn).symm
       _ ≤ (treeLog (enc.node ()) td inputs rt).toFinset.card :=
         Finset.card_le_card (by
           intro q hq
           exact List.mem_toFinset.mpr (hsub q (List.mem_toFinset.mp hq)))
       _ ≤ (treeLog (enc.node ()) td inputs rt).length := List.toFinset_card_le _
       _ ≤ 2 * 2 ^ d - 1 := by
         simpa using length_treeLog_le (enc.node ()) td inputs rt

variable [DecidableEq Msg] (role : Fin k → LeafRole) (i : Fin k)
    (σ : RoundShape dmax) (cm : RoundCm Msg Y plainLen)
    (ans : PartialVec (roundLenOf plainLen σ) Msg) (pf : RoundPf Y σ)

/-- Query log of the selected round, when the plain portion agrees. -/
def roundPairs : Option (QueryLog (X →ₒ Y)) := by
  unfold roundLenOf at ans
  unfold RoundPf at pf
  split_ifs at ans pf with ht
  · exact if PartialVec.Agrees (fun a => some (cm.1 a)) (splitLeft ans) then
      UnsaltedMerkle.pairs enc (role i) σ.2.1 cm.2 (splitRight ans) pf.2 else none
  · exact if PartialVec.Agrees (fun a => some (cm.1 a)) ans then some [] else none

theorem table_log (D : X → Option Y) :
    roundCheckOn enc role i σ D cm ans pf =
      (roundPairs enc role i σ cm ans pf).elim false (QueryLog.agreesWith (.ofFn D)) := by
  rcases σ with ⟨flag, depth⟩
  cases flag
  · change PartialVec plainLen Msg at ans
    change decide (PartialVec.Agrees (fun a => some (cm.1 a)) ans) =
      (if PartialVec.Agrees (fun a => some (cm.1 a)) ans then some [] else none).elim
        false (QueryLog.agreesWith (.ofFn D))
    split_ifs with h <;> simp [h, QueryLog.agreesWith]
  · change PartialVec (plainLen + 2 ^ depth.val) Msg at ans
    by_cases h : PartialVec.Agrees (fun a => some (cm.1 a)) (splitLeft ans)
    · simp [roundCheckOn, roundPairs, UnsaltedMerkle.checkOn, h]
    · simp [roundCheckOn, roundPairs, h]

variable [Zero Y]

theorem oracle_log :
    (roundSchemeAt enc role i σ).check cm ans pf =
      (roundPairs enc role i σ cm ans pf).elim (pure false) QueryLog.recheck := by
  rcases σ with ⟨flag, depth⟩
  cases flag
  · change PartialVec plainLen Msg at ans
    let A := PartialVec.Agrees (fun a => some (cm.1 a)) ans
    let : Decidable A := inferInstanceAs (Decidable
      (PartialVec.Agrees (fun a => some (cm.1 a)) ans))
    change (pure (decide A) : OracleComp (X →ₒ Y) Bool) =
      (if A then some [] else none).elim (pure false) QueryLog.recheck
    split_ifs with h <;> simp [h, QueryLog.recheck]
  · change PartialVec (plainLen + 2 ^ depth.val) Msg at ans
    change Unit × UnsaltedMerkle.Pf Y depth.val at pf
    let A := PartialVec.Agrees (fun a => some (cm.1 a)) (splitLeft ans)
    let : Decidable A := inferInstanceAs (Decidable
      (PartialVec.Agrees (fun a => some (cm.1 a)) (splitLeft ans)))
    let L := UnsaltedMerkle.pairs enc (role i) depth.val cm.2 (splitRight ans) pf.2
    change ((if A then some ([] : QueryLog (X →ₒ Y)) else none).bind fun l =>
      L.bind fun m => some (l ++ m)).elim (pure false) QueryLog.recheck =
      (if A then L else none).elim (pure false) QueryLog.recheck
    split_ifs <;> cases L <;> rfl

omit [Zero Y] in
theorem offline_budget (log : QueryLog (X →ₒ Y))
    (h : roundPairs enc role i σ cm ans pf = some log) :
    log.length ≤ ans.dom.card * (dmax + 1) := by
  rcases σ with ⟨flag, depth⟩
  cases flag
  · change PartialVec plainLen Msg at ans
    change (if PartialVec.Agrees (fun a => some (cm.1 a)) ans then some []
      else none) = some log at h
    split_ifs at h
    cases h
    simp
  · change PartialVec (plainLen + 2 ^ depth.val) Msg at ans
    change Unit × UnsaltedMerkle.Pf Y depth.val at pf
    change (if PartialVec.Agrees (fun a => some (cm.1 a)) (splitLeft ans) then
      UnsaltedMerkle.pairs enc (role i) depth.val cm.2 (splitRight ans) pf.2
        else none) = some log at h
    split_ifs at h
    exact (UnsaltedMerkle.length_pairs_le enc (role i) _ _ _ _ h).trans
      (Nat.mul_le_mul (card_dom_splitRight_le ans)
        (Nat.succ_le_succ (Nat.le_of_lt_succ depth.isLt)))

theorem generated_budget (td : RoundTd Y σ) (log : QueryLog (X →ₒ Y))
    (h : roundPairs enc role i σ cm ans ((roundSchemeAt enc role i σ).opening ans.dom td) =
      some log) :
    log.length ≤ 2 * 2 ^ dmax - 1 := by
  rcases σ with ⟨flag, depth⟩
  cases flag
  · change PartialVec plainLen Msg at ans
    change (if PartialVec.Agrees (fun a => some (cm.1 a)) ans then some []
      else none) = some log at h
    split_ifs at h
    cases h
    simp
  · change PartialVec (plainLen + 2 ^ depth.val) Msg at ans
    change Unit × UnsaltedMerkle.Td Y depth.val at td
    change (if PartialVec.Agrees (fun a => some (cm.1 a)) (splitLeft ans) then
      UnsaltedMerkle.pairs enc (role i) depth.val cm.2 (splitRight ans)
        (UnsaltedMerkle.opening _ (splitSetRight ans.dom) td.2) else none) = some log at h
    split_ifs at h
    refine (vertex_budget enc (role i) _ _ _ _ _ h).trans ?_
    have hd := Nat.le_of_lt_succ depth.isLt
    gcongr

end SharedMerkle.Localized
end
