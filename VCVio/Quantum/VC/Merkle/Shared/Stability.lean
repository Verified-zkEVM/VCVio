/-
Copyright (c) 2026 Shared Merkle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shared Merkle contributors
-/

module

public import VCVio.Quantum.VC.Merkle.Shared.Decoder

/-!
# Stability of joint dependent extraction

Extend each key to a full tuple to bound the number of active roots. The same old roots
control the metadata, the shapes, the partial messages and the trapdoors after a fresh write.
The resulting instability bound charges only entries in the reachable view.
-/

public section

section

open Quantum OracleSpec BinaryTree MerkleTreeHashing MerkleTreeExtractor SharedMerkle.Locality

namespace SharedMerkle.Localized

variable {X Y LeafRole Msg Stmt : Type} {k plainLen dmax kc n : ℕ}
  (enc : QueryEncoding X LeafRole Unit Msg Y)
  (rule : RoundShapeRule k plainLen dmax X Y Msg Stmt)
  {D E : Database X Y} {R : List Y}

theorem least_stable [DecidableEq Y] {α : Type} [Fintype α] [LinearOrder α]
    (f : α → X) (u : Y) (h : ∀ x, E x = some u ↔ D x = some u) :
    leastPre f E u = leastPre f D u := by
  unfold leastPre
  apply congrArg leastOf
  ext a
  simp only [Finset.mem_filter, h]

section Tree

variable [LinearOrder Y] [Fintype Y] [LinearOrder Msg] [Fintype Msg]

/-- No uniqueness requirement on the old or new inverse fibers. -/
theorem unsalted_stable (role : LeafRole) (d : ℕ) (rt : Y)
    (hr : Reach (nodeChildren enc) R D rt)
    (hf : ∀ u, Reach (nodeChildren enc) R D u → ∀ x, E x = some u ↔ D x = some u) :
    UnsaltedMerkle.extract enc role d rt E = UnsaltedMerkle.extract enc role d rt D := by
  let S : Set Y := {u | Reach (nodeChildren enc) R D u}
  have closed : ∀ (_ : Unit) u, u ∈ S → ∀ p,
      resolvePair (enc.node ()) D u = some p → p.1 ∈ S ∧ p.2 ∈ S := by
    intro _ u hu p hp
    have hD := resolvePair_spec hp
    change Reach (nodeChildren enc) R D u at hu
    exact ⟨follow hu hD (by simp [nodeChildren_node]), follow hu hD (by simp [nodeChildren_node])⟩
  have ht : treeWith (fun _ : Unit => resolvePair (enc.node ()) E)
      (Skeleton.perfect d) (fun _ => ()) rt =
      treeWith (fun _ : Unit => resolvePair (enc.node ()) D) (Skeleton.perfect d)
        (fun _ => ()) rt := by
    apply treeWith_eq_of_eqOn _ _ S closed
    · intro _ u hu
      unfold resolvePair
      rw [least_stable _ u (hf u hu)]
    · exact hr
  have hl : ∀ i, UnsaltedMerkle.extLeaf enc role d rt E i =
      UnsaltedMerkle.extLeaf enc role d rt D i := by
    intro i
    rw [UnsaltedMerkle.extLeaf, ht, UnsaltedMerkle.extLeaf]
    unfold recoverLeaf
    exact Option.bind_congr fun u hu =>
      least_stable _ u (hf u (treeWith_get_mem _ S closed _ _ _ hr _ hu))
  simp only [UnsaltedMerkle.extract, ht, hl]

end Tree

/-- A bound on active tree positions for every full commitment tuple and metadata value. -/
abbrev Cap (kc : ℕ) : Prop :=
  ∀ (s : Option Stmt) (cm : Fin k → RoundCm Msg Y plainLen),
    (Finset.univ.filter fun i : Fin k =>
      (rule.toShapedRule.atFull s cm i).1 = true).card ≤ kc

variable (tic : SharedTpIC k (RoundCm Msg Y plainLen))

/-- Extend a nonempty prefix with copies of its first commitment. -/
@[expose]
def extend (j : Fin k) : RoundCm Msg Y plainLen :=
  if h : j.val < tic.1.len then tic.2 ⟨_, h⟩ else tic.2 ⟨0, tic.1.len_pos⟩

theorem shape_extend (s : Option Stmt) (i : Fin tic.1.len) :
    rule.toShapedRule.atFull s (extend tic) (Fin.castLE tic.1.len_le i) =
      rule.toShapedRule.atTuple s tic i := by
  have hp : strictPrefixFull (extend tic) (Fin.castLE tic.1.len_le i) =
      strictPrefix tic i := by
    funext j
    unfold strictPrefixFull strictPrefix extend
    rw [dite_eq_left (lt_trans j.2 i.2)]
  have he : extend tic (Fin.castLE tic.1.len_le i) = tic.2 i := dite_eq_left i.isLt
  rw [ShapedRule.atFull, ShapedRule.atTuple, hp, he]

theorem active_cap (hkc : Cap rule kc) (s : Option Stmt) :
    (Finset.univ.filter fun i => (rule.toShapedRule.atTuple s tic i).1 = true).card ≤ kc := by
  apply le_trans _ (hkc s (extend tic))
  apply Finset.card_le_card_of_injOn (Fin.castLE tic.1.len_le)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [shape_extend]
      exact (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact Fin.ext (congrArg (fun a : Fin k => a.val) h)

variable [LinearOrder Y]
/-- Distinct active roots for a tuple with metadata read through the localized decoder. -/
@[expose]
noncomputable def roots (D : Database X Y) : Finset Y :=
  let s := (localizeIV enc rule).ivExtract (tic.2 ⟨0, tic.1.len_pos⟩) D
  (Finset.univ.filter fun i => (rule.toShapedRule.atTuple s tic i).1 = true).image
    fun i => (tic.2 i).2

theorem ivRoots_subset (D : Database X Y) :
    ∀ y ∈ ivRoots rule (tic.2 ⟨0, tic.1.len_pos⟩), y ∈ roots enc rule tic D := by
  let z : Fin tic.1.len := ⟨0, tic.1.len_pos⟩
  let s := (localizeIV enc rule).ivExtract (tic.2 z) D
  intro y hy
  rw [ivRoots_eq rule (lt_of_lt_of_le tic.1.len_pos tic.1.len_le) s
    (strictPrefix tic z)] at hy
  split_ifs at hy with h
  · exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
      (List.mem_singleton.mp hy).symm⟩
  · contradiction

variable (tics : Fin n → SharedTpIC k (RoundCm Msg Y plainLen))

/-- Union of the root sets for a finite family of tuple keys. -/
@[expose]
noncomputable def unionRoots (D : Database X Y) : Finset Y :=
  Finset.univ.biUnion fun a => roots enc rule (tics a) D

theorem union_cap (D : Database X Y) (hkc : Cap rule kc) :
    (unionRoots enc rule tics D).card ≤ n * kc := by
  calc _ ≤ ∑ a, (roots enc rule (tics a) D).card := Finset.card_biUnion_le
       _ ≤ ∑ _a : Fin n, kc := Finset.sum_le_sum fun a _ =>
          Finset.card_image_le.trans (active_cap rule (tics a) hkc _)
       _ = _ := by simp

variable [Zero Y] [Fintype Y] [DecidableEq X] [LinearOrder Msg] [Fintype Msg]
  (role : Fin k → LeafRole)

/-- The extracted message and trapdoor at a fixed round shape. -/
@[expose]
def dataAt (i : Fin k) (cm : RoundCm Msg Y plainLen)
    (D : Database X Y) (σ : RoundShape dmax) :
    PartialVec (roundLenOf plainLen σ) Msg × RoundTd Y σ := by
  unfold roundLenOf RoundTd
  split_ifs with ht
  · let ext := UnsaltedMerkle.extract enc (role i) σ.2.1 cm.2 D
    let m : PartialVec (plainLen + 2 ^ σ.2.1) Msg :=
      Fin.addCases (fun a ↦ some (cm.1 a)) ext.1
    exact (m, ((), ext.2))
  · exact (fun a ↦ some (cm.1 a), ())

omit [Zero Y] [DecidableEq X] in
theorem data_stable (i : Fin k) (cm : RoundCm Msg Y plainLen)
    (σ : RoundShape dmax)
    (h : σ.1 = true → UnsaltedMerkle.extract enc (role i) σ.2.val cm.2 E =
        UnsaltedMerkle.extract enc (role i) σ.2.val cm.2 D) :
    dataAt enc role i cm E σ = dataAt enc role i cm D σ := by
  rcases σ with ⟨flag, depth⟩
  cases flag
  · rfl
  · let pack (e : PartialVec (2 ^ depth.val) Msg × UnsaltedMerkle.Td Y depth.val) :
        PartialVec (plainLen + 2 ^ depth.val) Msg × (Unit × UnsaltedMerkle.Td Y depth.val) :=
      (Fin.addCases (fun a => some (cm.1 a)) e.1, ((), e.2))
    exact congrArg pack (h rfl)

theorem same_slot (i : Fin tic.1.len)
    (hm : rule.ivExtract (tic.2 ⟨0, tic.1.len_pos⟩) E =
      rule.ivExtract (tic.2 ⟨0, tic.1.len_pos⟩) D)
    (h : (rule.toShapedRule.atTuple (rule.ivExtract (tic.2 ⟨0, tic.1.len_pos⟩) D) tic i).1 = true →
      ∀ (l : LeafRole) (d : Fin (dmax + 1)), UnsaltedMerkle.extract enc l d.1 (tic.2 i).2 E =
        UnsaltedMerkle.extract enc l d.1 (tic.2 i).2 D) :
    (multiExtract enc role rule).extract tic E i =
      (multiExtract enc role rule).extract tic D i := by
  let j := Fin.castLE tic.1.len_le i
  let f (s : Option Stmt) (A : Database X Y) :
      ShapedDm (roundShapedFamily k plainLen dmax enc role) j :=
    ⟨rule.toShapedRule.atTuple s tic i, dataAt enc role j (tic.2 i) A
      (rule.toShapedRule.atTuple s tic i)⟩
  change f (rule.ivExtract (tic.2 ⟨0, tic.1.len_pos⟩) E) E =
    f (rule.ivExtract (tic.2 ⟨0, tic.1.len_pos⟩) D) D
  rw [hm]
  let σ := rule.toShapedRule.atTuple (rule.ivExtract (tic.2 ⟨0, tic.1.len_pos⟩) D) tic i
  have hd := data_stable enc role (D := D) (E := E) j (tic.2 i) σ
    (fun ht => h ht _ σ.2)
  exact congrArg (fun b => (⟨σ, b⟩ : ShapedDm (roundShapedFamily k plainLen dmax enc role) j)) hd

/-- A single batch may add arbitrarily many entries. Only old reachability matters. -/
theorem multi_stable (hs : ∀ u ∈ roots enc rule tic D, u ∈ R)
    (hde : SharedMerkle.Locality.Sub D E)
    (hnew : ∀ x u, E x = some u → Reach (nodeChildren enc) R D u → D x = some u) :
    (multiExtract enc role (localizeIV enc rule)).extract tic E =
      (multiExtract enc role (localizeIV enc rule)).extract tic D := by
  let cm := tic.2 ⟨0, tic.1.len_pos⟩
  let s := (localizeIV enc rule).ivExtract cm D
  have hm : (localizeIV enc rule).ivExtract cm E = s :=
    congrArg (rule.ivExtract cm)
      (batch hde hnew (fun u hu => hs u (ivRoots_subset enc rule tic D u hu)))
  funext i
  have he : (rule.toShapedRule.atTuple s tic i).1 = true →
      ∀ (a : LeafRole) (d : ℕ), UnsaltedMerkle.extract enc a d (tic.2 i).2 E =
        UnsaltedMerkle.extract enc a d (tic.2 i).2 D := by
    intro h a d
    have hr := hs (tic.2 i).2 (Finset.mem_image.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩)
    exact unsalted_stable enc a d _ (start hr)
      (fun u hu x => ⟨fun e => hnew x u e hu, hde x u⟩)
  exact same_slot enc (localizeIV enc rule) tic role i hm (fun h l d => he h l d.1)

end SharedMerkle.Localized
end

section

/-! Joint instability for the localized extractor.
The cutoff argument follows VCVio's SaltedMerkle.instability_onlineLabel_list_le
(VCVio contributors, Apache-2.0), with one common old reachable set. -/
open Quantum OracleSpec MerkleTreeHashing SharedMerkle.Locality
open scoped ENNReal

namespace SharedMerkle.Localized

variable {X Y LeafRole Msg Stmt : Type} {k plainLen dmax kc n : ℕ}
  (enc : QueryEncoding X LeafRole Unit Msg Y)
  (rule : RoundShapeRule k plainLen dmax X Y Msg Stmt)
  [LinearOrder Y] [Zero Y] [Fintype Y] [DecidableEq X] [LinearOrder Msg] [Fintype Msg]
  (role : Fin k → LeafRole)
  (tics : Fin n → SharedTpIC k (RoundCm Msg Y plainLen))

/-- All dependent extraction outcomes for a finite family of keys on one database. -/
@[expose]
noncomputable def joint (D : Database X Y) :
    ∀ a, TpDLen k (ShapedDm (roundShapedFamily k plainLen dmax enc role)) (tics a).1 :=
  fun a => (multiExtract enc role (localizeIV enc rule)).extract (tics a) D

theorem joint_batch (D E : Database X Y) (hde : SharedMerkle.Locality.Sub D E)
    (hnew : ∀ x u, E x = some u →
      Reach (nodeChildren enc) (unionRoots enc rule tics D).toList D u → D x = some u) :
    joint enc rule role tics E = joint enc rule role tics D := by
  funext a
  apply multi_stable enc rule (tics a) role _ hde hnew
  exact fun _ hu => Finset.mem_toList.mpr (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hu⟩)

theorem joint_update (D : Database X Y) (x : X) (hx : D x = none) (u : Y)
    (hu : ¬ Reach (nodeChildren enc) (unionRoots enc rule tics D).toList D u) :
    joint enc rule role tics (Function.update D x (some u)) = joint enc rule role tics D := by
  apply joint_batch
  · intro a v ha
    by_cases h : a = x
    · subst a; simp [hx] at ha
    · rwa [Function.update_of_ne h]
  · intro a v ha hv
    by_cases h : a = x
    · subst a
      rw [Function.update_self, Option.some.injEq] at ha
      exact (hu (ha.symm ▸ hv)).elim
    · rwa [Function.update_of_ne h] at ha

section Count
variable [Fintype X]

omit [LinearOrder Y] [Zero Y] [Fintype Y] [DecidableEq X] [LinearOrder Msg] [Fintype Msg] in
theorem view_size (r : List Y) (D : Database X Y) :
    Database.size (view (nodeChildren enc) r D) ≤ D.size := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hx).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Option.isSome_iff_exists.mpr ⟨u, sub_view x u hu⟩⟩

/-- A sharper bound before replacing the reachable support by the total budget. -/
theorem changes_local (D : Database X Y) (x : X) (hx : D x = none) :
    (Finset.univ.filter fun y : Y =>
      joint enc rule role tics (Function.update D x (some y)) ≠ joint enc rule role tics D).card ≤
    (unionRoots enc rule tics D).card +
      2 * Database.size (view (nodeChildren enc) (unionRoots enc rule tics D).toList D) := by
  let R := unionRoots enc rule tics D
  let V := view (nodeChildren enc) R.toList D
  let xs := Finset.univ.filter fun a => (V a).isSome
  have cover : ∀ a u, V a = some u → a ∈ xs.toList := fun a u h =>
    Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h]⟩)
  obtain ⟨bad, _, hn, hb⟩ := exact_cover (nodeChildren_length enc) (d := D) (r := R.toList) cover
  rw [Finset.length_toList, Finset.length_toList] at hn
  refine (Finset.card_le_card (t := bad.toFinset) ?_).trans
    ((List.toFinset_card_le _).trans hn)
  intro u hu
  rw [List.mem_toFinset, hb]
  by_contra hc
  exact (Finset.mem_filter.mp hu).2 (joint_update enc rule role tics D x hx u hc)

/-- At a fresh input, at most one root budget per key and two labels per entry matter. -/
theorem changes (hkc : Cap rule kc) (D : Database X Y) (x : X) (hx : D x = none) :
    (Finset.univ.filter fun y : Y =>
      joint enc rule role tics (Function.update D x (some y)) ≠ joint enc rule role tics D).card ≤
    n * kc + 2 * D.size :=
  (changes_local enc rule role tics D x hx).trans
    (Nat.add_le_add (union_cap enc rule tics D hkc) (Nat.mul_le_mul_left _ (view_size enc _ D)))

variable [UniformAnswerMeasure (X →ₒ Y)]

omit [Fintype X] in
/-- Convert the joint exception count to the uniform oracle instability bound. -/
theorem instability [Finite X] (hkc : Cap rule kc) (s : ℕ) :
    Database.instability (joint enc rule role tics) (s + 1) ≤
      min 1 (((n * kc + 2 * s : ℕ) : ℝ≥0∞) / Fintype.card Y) := by
  let := Fintype.ofFinite X
  refine le_min (Database.instability_le_one _ _) ?_
  rw [Database.instability_eq_iSup]
  refine iSup_le fun l => iSup_le fun D => iSup_le fun hl => iSup_le fun hD =>
    iSup_le fun x => iSup_le fun hx => ?_
  subst l
  have hc := (changes enc rule role tics hkc D x hx).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ hD)) _)
  gcongr

omit [Fintype X] in
theorem encoded_instability [Finite X] {Z : Type}
    (code : TpDCode k (ShapedDm (roundShapedFamily k plainLen dmax enc role)) Z)
    (tic : SharedTpIC k (RoundCm Msg Y plainLen)) (hkc : Cap rule kc) (s : ℕ) :
    Database.instability (fun D => code.enc
      ⟨tic.1, (multiExtract enc role (localizeIV enc rule)).extract tic D⟩) (s + 1) ≤
      min 1 ((kc + 2 * s : ℝ≥0∞) / Fintype.card Y) := by
  let ts : Fin 1 → SharedTpIC k (RoundCm Msg Y plainLen) := fun _ => tic
  have h := instability enc rule role ts hkc s
  rw [one_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
  exact (Database.instability_comp_le (fun l => code.enc ⟨tic.1, l 0⟩)
    (joint enc rule role ts) (s + 1)).trans h

end Count

end SharedMerkle.Localized
end

section

open Quantum OracleSpec MerkleTreeHashing SharedMerkle.Locality Convexity
open scoped ENNReal

universe v w
namespace SharedMerkle.Localized

variable {X Y LeafRole Msg Stmt Z : Type} {k plainLen dmax kc : ℕ}

variable [Fintype X] [DecidableEq X] [Fintype Y] [LinearOrder Y] [AddCommGroup Y]
  [Fintype Msg] [LinearOrder Msg]
  (enc : QueryEncoding X LeafRole Unit Msg Y)
  (role : Fin k → LeafRole)
  (rule : RoundShapeRule k plainLen dmax X Y Msg Stmt)

omit [Fintype X] in
/-- In particular, the database cannot influence any of the plain-only shapes. -/
theorem zero_cap (hkc : Cap rule 0) (tic : SharedTpIC k (RoundCm Msg Y plainLen))
    (E : Database X Y) :
    (multiExtract enc role (localizeIV enc rule)).extract tic E =
      (multiExtract enc role (localizeIV enc rule)).extract tic Database.empty := by
  have h : (roots enc rule tic Database.empty).card ≤ 0 :=
    Finset.card_image_le.trans (active_cap rule tic hkc _)
  have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  apply multi_stable enc rule tic role (R := [])
  · simp [he]
  · intro a y h
    cases h
  · intro x u _ hr
    exact (hr (fun _ => False) (by simp) (by simp)).elim

end SharedMerkle.Localized
end
