/-
Copyright (c) 2026 Shared Merkle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shared Merkle contributors
-/

module

public import VCVio.Quantum.VC.Merkle.SharedMultiExtractable
public import VCVio.Quantum.VC.Merkle.Shared.Locality

/-!
# Localizing the statement decoder

Only position zero determines the input to the metadata decoder. Keep the complete inverse
fibers of labels reachable from its root when it has a tree. Otherwise use the empty table.
Every query on an accepted first path survives this restriction, so the original IV contract
continues to apply. The public shape function is unchanged.
-/

public section

section

/-! View restriction for the actual shared unsalted verification log. -/

open Quantum OracleSpec BinaryTree MerkleTreeHashing MerkleTreeExtractor SharedMerkle.Locality

namespace SharedMerkle

variable {X Y LeafRole Msg Stmt : Type} {k plainLen dmax : ℕ}
  (enc : QueryEncoding X LeafRole Unit Msg Y)
  (rule : RoundShapeRule k plainLen dmax X Y Msg Stmt)

/-- Decode a node as its two children. Inputs outside the node image have none. -/
@[expose]
noncomputable def nodeChildren (x : X) : List Y :=
  ((RoleDecoder.ofInjective (enc.node ()) (enc.node_injective ())).decode x).elim []
    (fun p => [p.1, p.2])

theorem nodeChildren_length (x : X) : (nodeChildren enc x).length ≤ 2 := by
  unfold nodeChildren
  cases (RoleDecoder.ofInjective (enc.node ()) (enc.node_injective ())).decode x <;> simp

theorem nodeChildren_node (p : Y × Y) : nodeChildren enc (enc.node () p) = [p.1, p.2] := by
  unfold nodeChildren
  rw [RoleDecoder.decode_encode]
  rfl

/-- Only an active tree at position zero can supply the initial root. -/
@[expose]
def ivRoots (cm : RoundCm Msg Y plainLen) : List Y :=
  if hk : 0 < k then
    if rule.hasTree none ⟨0, hk⟩ Fin.elim0 cm.1 then [cm.2] else []
  else []

/-- Run the supplied decoder on the view from the IV root, keeping the public rule. -/
@[expose]
noncomputable def localizeIV : RoundShapeRule k plainLen dmax X Y Msg Stmt :=
  { rule with ivExtract := fun cm D =>
      rule.ivExtract cm (view (nodeChildren enc) (ivRoots rule cm) D) }

/-- The shape policy on supplied metadata is definitionally unchanged. -/
theorem localizeIV_toShapedRule : (localizeIV enc rule).toShapedRule = rule.toShapedRule := rfl

theorem ivRoots_eq (hk : 0 < k) (s : Option Stmt)
    (pre : Fin 0 → RoundCm Msg Y plainLen) (cm : RoundCm Msg Y plainLen) :
    ivRoots rule cm = if rule.hasTree s ⟨0, hk⟩ pre cm.1 then [cm.2] else [] := by
  have hpre : (Fin.elim0 : Fin 0 → RoundCm Msg Y plainLen) = pre :=
    funext fun i => Fin.elim0 i
  rw [ivRoots, dite_eq_left hk, hpre, rule.hasTree0_indep hk none s]

variable {D : Database X Y} {r : List Y}

/-- Restricting to a reachable root preserves every matching path query. -/
theorem path_kept (leaf : X) {sk : Skeleton} (i : SkeletonLeafIndex sk) (rt : Y)
    (p : List.Vector (Y × Y) i.depth) (hr : Reach (nodeChildren enc) r D rt)
    (h : ∀ q ∈ pathLog (enc.node ()) leaf i rt p, D q.1 = some q.2) :
    ∀ q ∈ pathLog (enc.node ()) leaf i rt p,
      view (nodeChildren enc) r D q.1 = some q.2 := by
  induction i generalizing rt with
  | ofLeaf =>
    simp only [pathLog, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true] at h ⊢
    exact view_spec.mpr ⟨h, hr⟩
  | ofLeft i ih =>
    simp only [pathLog, List.forall_mem_cons] at h ⊢
    refine ⟨view_spec.mpr ⟨h.1, hr⟩, ih _ _ (follow hr h.1 ?_) h.2⟩
    simp [nodeChildren_node]
  | ofRight i ih =>
    simp only [pathLog, List.forall_mem_cons] at h ⊢
    refine ⟨view_spec.mpr ⟨h.1, hr⟩, ih _ _ (follow hr h.1 ?_) h.2⟩
    simp [nodeChildren_node]

section Checks
variable [DecidableEq X] [DecidableEq Y]

theorem check_kept (role : LeafRole) {d : ℕ} {rt : Y} {ans : PartialVec (2 ^ d) Msg}
    {pf : UnsaltedMerkle.Pf Y d} (hr : Reach (nodeChildren enc) r D rt)
    (h : UnsaltedMerkle.checkOn enc role d D rt ans pf = true) :
    UnsaltedMerkle.checkOn enc role d (view (nodeChildren enc) r D) rt ans pf = true := by
  obtain ⟨hd, hl⟩ := UnsaltedMerkle.leafLog_sub_of_checkOn enc role h
  unfold UnsaltedMerkle.checkOn UnsaltedMerkle.pairs
  rw [ite_eq_left hd, Option.elim_some, QueryLog.agreesWith_eq_true_iff]
  intro q hq
  rw [List.mem_dedup, List.mem_flatMap] at hq
  obtain ⟨i, _, hi⟩ := hq
  cases ha : ans i with
  | none => simp [ha, UnsaltedMerkle.entryLog] at hi
  | some a =>
    cases hp : pf i with
    | none => simp [ha, hp, UnsaltedMerkle.entryLog] at hi
    | some pp =>
      have hl' := hl i a pp ha hp
      simp only [ha, hp, UnsaltedMerkle.entryLog, UnsaltedMerkle.leafLog,
        List.mem_rotate] at hi hl'
      exact path_kept enc _ _ _ _ hr hl' q hi

variable [DecidableEq Msg]

theorem round_kept (role : Fin k → LeafRole) (i : Fin k)
    (cm : RoundCm Msg Y plainLen) (σ : RoundShape dmax)
    (ans : PartialVec (roundLenOf plainLen σ) Msg) (pf : RoundPf Y σ)
    (hr : σ.1 = true → Reach (nodeChildren enc) r D cm.2)
    (h : roundCheckOn enc role i σ D cm ans pf = true) :
    roundCheckOn enc role i σ (view (nodeChildren enc) r D) cm ans pf = true := by
  rcases σ with ⟨flag, depth⟩
  cases flag
  · exact h
  · change PartialVec (plainLen + 2 ^ depth.val) Msg at ans
    change (decide (PartialVec.Agrees (fun a => some (cm.1 a))
      (DetVectorCommitment.splitLeft ans)) &&
      UnsaltedMerkle.checkOn enc (role i) depth.val D cm.2
        (DetVectorCommitment.splitRight ans)
          (show Unit × UnsaltedMerkle.Pf Y depth.val from pf).2) = true at h
    rw [Bool.and_eq_true] at h
    change (decide (PartialVec.Agrees (fun a => some (cm.1 a))
      (DetVectorCommitment.splitLeft ans)) &&
      UnsaltedMerkle.checkOn enc (role i) depth.val (view (nodeChildren enc) r D) cm.2
        (DetVectorCommitment.splitRight ans)
          (show Unit × UnsaltedMerkle.Pf Y depth.val from pf).2) = true
    rw [Bool.and_eq_true]
    exact ⟨h.1, check_kept enc _ (hr rfl) h.2⟩

/-- Transfer the original IV contract using the same accepted opening on a clean subtable. -/
theorem localizeIV_sound (role : Fin k → LeafRole)
    (ivValid : ∀ (_hk : 1 ≤ k) (_s : Option Stmt) (_cm : RoundCm Msg Y plainLen)
      (σ : RoundShape dmax), PartialVec (roundLenOf plainLen σ) Msg → Bool)
    (hiv : RoundIVSound enc role rule ivValid) :
    RoundIVSound enc role (localizeIV enc rule) ivValid := by
  intro hk D hD s cm ans pf hv hc
  let R := ivRoots rule cm
  have hd : Clean D := fun _ _ _ h₁ h₂ => hD h₁ h₂
  have hf : view (nodeChildren enc) R D ∈ UnsaltedMerkle.collisionFree := by
    intro a b u h₁ h₂
    exact clean_view hd a b u h₁ h₂
  apply hiv hk _ hf s cm ans pf hv
  refine round_kept enc role _ _ _ ans pf ?_ hc
  intro ht
  apply start
  change cm.2 ∈ ivRoots rule cm
  change rule.hasTree s ⟨0, hk⟩ (strictPrefixFull (fun _ => cm) ⟨0, hk⟩) cm.1 = true at ht
  rw [ivRoots_eq rule hk s (strictPrefixFull (fun _ => cm) ⟨0, hk⟩), ite_eq_left ht]
  exact List.mem_singleton_self _

end Checks

/-- Localizing an already localized rule has no further effect. -/
theorem localizeIV_idempotent (enc : QueryEncoding X LeafRole Unit Msg Y)
    (rule : RoundShapeRule k plainLen dmax X Y Msg Stmt) :
    localizeIV enc (localizeIV enc rule) = localizeIV enc rule := by
  have he : (localizeIV enc (localizeIV enc rule)).ivExtract = (localizeIV enc rule).ivExtract := by
    funext cm D
    exact congrArg (rule.ivExtract cm) (idempotent (nodeChildren enc) (ivRoots rule cm) D)
  exact congrArg (fun f => { rule with ivExtract := f }) he

end SharedMerkle
end
