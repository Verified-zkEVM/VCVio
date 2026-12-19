/-
Copyright (c) 2026 Shared Merkle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shared Merkle contributors
-/

module

public import VCVio.Quantum.VC.Merkle.Shared.Localized

/-!
# The localized decoder on an active IV and on plain rounds

A one-leaf first opening determines whether a second tree is active. Check that the
complete dependent extraction changes exactly for the matching root and that a valid
opening still recovers the metadata. Also test the empty initial view.
-/

public section

open DetVectorCommitment Quantum OracleSpec MerkleTreeHashing BinaryTree SharedMerkle.Locality
open SharedMerkle SharedMerkle.Localized
namespace VCVioTest.LocalizedSharedMerkle

abbrev Addr (Y : Type) := Unit ⊕ (Y × Y)
abbrev Cm (Y : Type) := RoundCm (Fin 1) Y 0

variable {Y : Type}
def x : Addr Y := Sum.inl ()

def enc : QueryEncoding (Addr Y) Unit Unit (Fin 1) Y where
  leaf _ _ := x
  node _ := Sum.inr
  node_injective _ _ _ h := Sum.inr.inj h
  leaf_injective _ _ _ _ := Subsingleton.elim _ _

def role : Fin 2 → Unit := fun _ => ()

def rule : RoundShapeRule 2 0 0 (Addr Y) Y (Fin 1) Unit where
  hasTree s i _ _ := if i.val = 0 then true else s.isSome
  depth _ _ _ _ := 0
  depth_le := by intros; exact le_rfl
  hasTree0_indep := by intros; rfl
  depth0_indep := by intros; rfl
  ivExtract _ D := if (D x).isSome then some () else none

def valid (_ : 1 ≤ 2) (s : Option Unit) (_ : Cm Y) (σ : RoundShape 0)
    (ans : PartialVec (roundLenOf 0 σ) (Fin 1)) : Bool :=
  s.isSome && decide (∃ i, (ans i).isSome = true)

def cm (r : Y) : Cm Y := (Fin.elim0, r)
def key (r : Y) : SharedTpIC 2 (Cm Y) := SharedTpIC.full (by decide) (fun _ => cm r)
def one [DecidableEq Y] (u : Y) : Database (Addr Y) Y :=
  Function.update Database.empty x (some u)

theorem clean [DecidableEq Y] (u : Y) : one u ∈ UnsaltedMerkle.collisionFree := by
  intro a b y ha hb
  by_cases h : a = x
  · by_cases g : b = x
    · exact h.trans g.symm
    · simp [one, Function.update_of_ne g, Database.empty] at hb
  · simp [one, Function.update_of_ne h, Database.empty] at ha

theorem leaf (r : Y) (i : Fin (2 ^ 0)) (a : Fin 1) (p : UnsaltedMerkle.PathProof Y 0) :
    UnsaltedMerkle.leafLog enc () r i a p = [⟨x, r⟩] := by
  rfl

/-- Every accepted IV opening reveals the single occupied leaf. -/
theorem iv [DecidableEq Y] : RoundIVSound (enc (Y := Y)) role rule valid := by
  intro hk D _ s c ans pf hv hc
  change PartialVec (0 + 2 ^ 0) (Fin 1) at ans
  change Unit × UnsaltedMerkle.Pf Y 0 at pf
  unfold valid at hv
  rw [Bool.and_eq_true] at hv
  obtain ⟨hs, hh⟩ := hv
  obtain ⟨i, hi⟩ := of_decide_eq_true hh
  let z := splitRight (ℓ₁ := 0) (ℓ₂ := 2 ^ 0) ans
  change (decide (PartialVec.Agrees (fun j => some (c.1 j)) (splitLeft ans)) &&
    UnsaltedMerkle.checkOn enc () 0 D c.2 z pf.2) = true at hc
  rw [Bool.and_eq_true] at hc
  obtain ⟨hp, hl⟩ := UnsaltedMerkle.leafLog_sub_of_checkOn enc () hc.2
  have hz : (z 0).isSome = true := by
    change Fin 1 at i
    have he : i = Fin.natAdd 0 (0 : Fin (2 ^ 0)) := Subsingleton.elim _ _
    rw [he] at hi
    exact hi
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hz
  obtain ⟨p, hp'⟩ := Option.isSome_iff_exists.mp ((hp 0).trans hz)
  have h : D x = some c.2 := hl 0 a p ha hp' ⟨x, c.2⟩ (by rw [leaf]; simp)
  cases s with
  | none => contradiction
  | some v => cases v; simp [rule, h]

@[expose]
def first : RoundShape 0 := (true, 0)
def ans : PartialVec (roundLenOf 0 first) (Fin 1) := fun _ => some 0
def pf (Y : Type) : RoundPf Y first :=
  show Unit × UnsaltedMerkle.Pf Y 0 from ((), fun _ => some ⟨List.Vector.nil⟩)

/-- A clean one-leaf database admits a valid opening for the supplied statement. -/
theorem acceptedPath [DecidableEq Y] (r : Y) :
    valid (by decide) (some ()) (cm r) first ans = true ∧
      ∀ i : Fin 2, roundCheckOn enc role i first (one r) (cm r) ans (pf Y) = true := by
  constructor
  · unfold valid
    rw [Bool.and_eq_true]
    exact ⟨rfl, decide_eq_true ⟨(0 : Fin 1), rfl⟩⟩
  intro i
  change (decide (PartialVec.Agrees (fun a => some ((cm r).1 a))
    (splitLeft (ℓ₁ := 0) (ℓ₂ := 1) ans)) &&
    UnsaltedMerkle.checkOn enc () 0 (one r) r (fun _ => some 0)
      (fun _ => some ⟨List.Vector.nil⟩)) = true
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true (fun j => Fin.elim0 j), ?_⟩
  unfold UnsaltedMerkle.checkOn UnsaltedMerkle.pairs
  rw [ite_eq_left (by intro; rfl), Option.elim_some, QueryLog.agreesWith_eq_true_iff]
  intro q hq
  rw [List.mem_dedup, List.mem_flatMap] at hq
  obtain ⟨j, _, hj⟩ := hq
  simp only [UnsaltedMerkle.entryLog, leaf, List.mem_singleton] at hj
  subst q
  change one r x = some r
  simp [one]

theorem cap (s : Option Unit) (c : Fin 2 → Cm Y) :
    (Finset.univ.filter fun i => (rule.toShapedRule.atFull s c i).1 = true).card ≤ 2 :=
  (Finset.card_filter_le _ _).trans (by simp)

variable [Fintype Y] [LinearOrder Y] [Zero Y]

/-- A fresh leaf changes the dependent extraction exactly at its expected output. -/
theorem extract_changes_iff (r u : Y) :
    (multiExtract enc role (localizeIV enc rule)).extract (key r) (one u) ≠
      (multiExtract enc role (localizeIV enc rule)).extract (key r) Database.empty ↔ u = r := by
  have h1 : (one u) x = some u := Function.update_self _ _ _
  have hb : view (nodeChildren enc) [r] (Database.empty : Database (Addr Y) Y) x = none := by
    simp [view, Database.empty]
  constructor
  · intro hne
    by_contra h
    have hr : ¬ Reach (nodeChildren enc) [r] (Database.empty : Database (Addr Y) Y) u :=
      fun hu => h (hu (fun v => v = r) (by simp) (by simp [Database.empty]))
    apply hne
    apply multi_stable enc rule (key r) role (R := [r])
    · intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact List.mem_singleton_self _
    · intro a y ha
      cases ha
    · intro a y ha hy
      by_cases he : a = x
      · subst a
        rw [h1, Option.some.injEq] at ha
        exact (hr (ha.symm ▸ hy)).elim
      · simp [one, Function.update_of_ne he, Database.empty] at ha
  · rintro rfl he
    have h := congrArg (fun d => d.1.1) (congrFun he (1 : Fin 2))
    have hh : view (nodeChildren enc) [u] (one u) x = some u :=
      view_spec.mpr ⟨h1, start (by simp)⟩
    change (if (view (nodeChildren enc) [u] (one u) x).isSome then some () else none).isSome =
      (if (view (nodeChildren enc) [u] Database.empty x).isSome then some () else none).isSome at h
    rw [hh, hb] at h
    contradiction

/-- A real accepted opening recovers the declared statement after localization. -/
example (r : Y) : (localizeIV enc rule).ivExtract (cm r) (one r) = some () := by
  obtain ⟨hv, hc⟩ := acceptedPath r
  exact localizeIV_sound enc rule role valid iv (by decide) (one r) (clean r) (some ())
    (cm r) ans (pf Y) hv (hc ⟨0, by decide⟩)

/-- With no active trees even a decoder that reads the table sees an empty database. -/
example (r u : Y) :
    let plain : RoundShapeRule 2 0 0 (Addr Y) Y (Fin 1) Unit :=
      { rule with
        hasTree := fun _ _ _ _ => false
        depth_le := fun _ _ _ _ h => by cases h
        hasTree0_indep := fun _ _ _ _ _ => rfl }
    (localizeIV enc plain).ivExtract (cm r) (one u) = none := by
  change (if (view (nodeChildren enc) [] (one u) x).isSome then some () else none) = none
  have hn (v : Y) : ¬ Reach (nodeChildren enc) [] (one u) v :=
    fun h => h (fun _ => False) (by simp) (by simp)
  simp [view, hn]

end VCVioTest.LocalizedSharedMerkle
