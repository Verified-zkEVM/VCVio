/-
Copyright (c) 2026 Shared Merkle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shared Merkle contributors
-/

module

/-!
# Reachable views of a partial database

A set of roots determines a view by following every occupied preimage to its children.
The view is stable under extensions that add no preimage of an old reachable label.
For binary nodes, a cover needs at most two labels per reachable entry in addition to the roots.
-/

public section

namespace SharedMerkle.Locality

variable {X Y C S : Type}

-- Impredicative description of reachability. It makes no finiteness
-- assumption on the ambient hash alphabet or input space.
/-- The least set containing the roots and closed under children of all preimages. -/
@[expose]
def Reach (b : X → List Y) (r : List Y) (d : X → Option Y) (y : Y) : Prop :=
  ∀ p : Y → Prop, (∀ z, z ∈ r → p z) →
    (∀ x u, d x = some u → p u → ∀ v, v ∈ b x → p v) → p y

/-- Every occupied entry of the first table has the same value in the second. -/
@[expose]
def Sub (d e : X → Option Y) : Prop :=
  ∀ x y, d x = some y → e x = some y

/-- No two distinct occupied inputs have the same output. -/
@[expose]
def Clean (d : X → Option Y) : Prop :=
  ∀ x x' y, d x = some y → d x' = some y → x = x'

/-- Keep each entry whose output is reachable, including every member of a collision. -/
@[expose]
noncomputable def view (b : X → List Y) (r : List Y) (d : X → Option Y) (x : X) :
    Option Y := by
  classical
  exact if ∃ y, d x = some y ∧ Reach b r d y then d x else none

variable {b : X → List Y} {r s : List Y} {d e : X → Option Y}
  {x : X} {y z : Y} {l : List (X × Y)}

theorem start (h : y ∈ r) : Reach b r d y :=
  fun _ hr _ => hr y h

theorem follow (h : Reach b r d y) (hd : d x = some y) (hz : z ∈ b x) :
    Reach b r d z :=
  fun p hr hc => hc x y hd (h p hr hc) z hz

theorem reach_mono (hr : ∀ u, u ∈ s → u ∈ r) (hd : Sub d e)
    (h : Reach b s d y) : Reach b r e y :=
  fun p h0 hc => h p (fun u hu => h0 u (hr u hu))
    (fun x u hx => hc x u (hd x u hx))

theorem view_spec : view b r d x = some y ↔ d x = some y ∧ Reach b r d y := by
  classical
  unfold view
  constructor
  · intro he
    split at he
    · rename_i h
      obtain ⟨u, hu, hr⟩ := h
      have hu' := Option.some.inj (hu.symm.trans he)
      exact ⟨he, hu' ▸ hr⟩
    · contradiction
  · rintro ⟨hd, hr⟩
    rw [ite_eq_left ⟨y, hd, hr⟩]
    exact hd

theorem sub_view : Sub (view b r d) d :=
  fun _ _ h => (view_spec.mp h).1

theorem clean_view (hd : Clean d) : Clean (view b r d) :=
  fun a a' u ha ha' => hd a a' u (sub_view a u ha) (sub_view a' u ha')

theorem sub_antisymm (h : Sub d e) (h' : Sub e d) : d = e := by
  funext a
  cases hd : d a with
  | some u => exact (h a u hd).symm
  | none =>
    cases he : e a with
    | none => rfl
    | some u => exact hd.symm.trans (h' a u he)

-- Any intermediate table between a view and the original has the same view.
theorem sandwich (h : Sub (view b r d) e) (h' : Sub e d) :
    view b r e = view b r d := by
  apply sub_antisymm
  · intro a u ha
    obtain ⟨hu, hr⟩ := view_spec.mp ha
    exact view_spec.mpr ⟨h' a u hu, reach_mono (fun _ h0 => h0) h' hr⟩
  · intro a u ha
    have hr := (view_spec.mp ha).2
    have hh := hr (fun z => Reach b r d z ∧ Reach b r e z)
      (fun _ hz => ⟨start hz, start hz⟩)
      (fun x y hxy hy _ hz =>
        ⟨follow hy.1 hxy hz, follow hy.2 (h x y (view_spec.mpr ⟨hxy, hy.1⟩)) hz⟩)
    exact view_spec.mpr ⟨h a u ha, hh.2⟩

theorem idempotent (b : X → List Y) (r : List Y) (d : X → Option Y) :
    view b r (view b r d) = view b r d :=
  sandwich (fun _ _ h => h) sub_view

-- Batch extension: an added edge cannot make itself reachable. Quantifying
-- over sublists lets one exception set protect many (adaptive) views.
/-- An extension preserving the old reachable fibers preserves every subview. -/
theorem batch (hde : Sub d e)
    (hnew : ∀ a u, e a = some u → Reach b r d u → d a = some u)
    (hs : ∀ u, u ∈ s → u ∈ r) :
    view b s e = view b s d := by
  have back : ∀ u, Reach b s e u → Reach b s d u := by
    intro u hu
    apply hu (Reach b s d) (fun _ hz => start hz)
    intro a v ha hv z hz
    have hv' : Reach b r d v := reach_mono hs (fun _ _ h => h) hv
    exact follow hv (hnew a v ha hv') hz
  apply sub_antisymm
  · intro a u ha
    obtain ⟨hu, he⟩ := view_spec.mp ha
    have hd := back u he
    exact view_spec.mpr ⟨hnew a u hu (reach_mono hs (fun _ _ h => h) hd), hd⟩
  · intro a u ha
    obtain ⟨hu, hd⟩ := view_spec.mp ha
    exact view_spec.mpr ⟨hde a u hu, reach_mono (fun _ h => h) hde hd⟩

theorem cover {xs : List X}
    (hx : ∀ a u, view b r d a = some u → a ∈ xs) (hy : Reach b r d y) :
    y ∈ r ++ xs.flatMap b := by
  have h := hy (fun z => Reach b r d z ∧ z ∈ r ++ xs.flatMap b)
    (fun _ hz => ⟨start hz, List.mem_append.mpr (.inl hz)⟩)
    (fun a u ha hu _ hz => ⟨follow hu.1 ha hz, List.mem_append.mpr
      (.inr (List.mem_flatMap.mpr ⟨a, hx a u (view_spec.mpr ⟨ha, hu.1⟩), hz⟩))⟩)
  exact h.2

theorem child_count (hb : ∀ a, (b a).length ≤ 2) (xs : List X) :
    (xs.flatMap b).length ≤ 2 * xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact Nat.add_le_add ih (hb a)

theorem trim (p : Y → Prop) (ys : List Y) :
    ∃ zs : List Y, zs.Nodup ∧ ∀ u, u ∈ zs ↔ u ∈ ys ∧ p u := by
  classical
  induction ys with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons a ys ih =>
    obtain ⟨zs, hn, hs⟩ := ih
    by_cases ha : p a
    · by_cases hm : a ∈ zs
      · refine ⟨zs, hn, ?_⟩
        intro u
        rw [hs u, List.mem_cons]
        exact ⟨fun h => ⟨.inr h.1, h.2⟩, fun h =>
          ⟨h.1.elim (fun e => e.symm ▸ ((hs a).mp hm).1) id, h.2⟩⟩
      · refine ⟨a :: zs, List.nodup_cons.mpr ⟨hm, hn⟩, ?_⟩
        intro u
        rw [List.mem_cons, hs u, List.mem_cons]
        constructor
        · rintro (rfl | h)
          · exact ⟨.inl rfl, ha⟩
          · exact ⟨.inr h.1, h.2⟩
        · rintro ⟨he | h, hp⟩
          · exact .inl he
          · exact .inr ⟨h, hp⟩
    · refine ⟨zs, hn, ?_⟩
      intro u
      rw [hs u, List.mem_cons]
      exact ⟨fun h => ⟨.inr h.1, h.2⟩, fun h =>
        ⟨h.1.elim (fun e => False.elim (ha (e ▸ h.2))) id, h.2⟩⟩

/-- Count distinct reachable labels using only inputs occupied in the restricted view. -/
theorem exact_cover (hb : ∀ a, (b a).length ≤ 2) {xs : List X}
    (hx : ∀ a u, view b r d a = some u → a ∈ xs) :
    ∃ bad : List Y, bad.Nodup ∧ bad.length ≤ r.length + 2 * xs.length ∧
      ∀ u, u ∈ bad ↔ Reach b r d u := by
  obtain ⟨bad, hn, hs⟩ := trim (Reach b r d) (r ++ xs.flatMap b)
  refine ⟨bad, hn, ?_, fun u => ⟨fun h => ((hs u).mp h).2,
    fun h => (hs u).mpr ⟨cover hx h, h⟩⟩⟩
  have sub : bad ⊆ r ++ xs.flatMap b := fun {u} h => ((hs u).mp h).1
  apply Nat.le_trans (hn.length_le_of_subset sub)
  rw [List.length_append]
  exact Nat.add_le_add_left (child_count hb xs) _
end SharedMerkle.Locality
