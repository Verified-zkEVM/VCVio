/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import VCVio.Quantum.Oracle.Compressed.Basic
public import VCVio.Quantum.Oracle.Compressed.Size

/-!
# Partial permutation databases and two-sided instability

A *partial permutation* on a type `S` (Carolan–Majenz, `arXiv:2609.28469`, Definition 3.4;
Aria Naraghi, `https://ethresear.ch/t/26382`, §7.3) is a partial table `D : Database S S` that
is injective on its support (`InjectiveOnSome D`), with no recorded insertion order.

This file defines:

* `Quantum.PermDatabase S`: partial permutations on `S`, supporting forward lookup, inversion
  `PermDatabase.symm`, single-entry erasure `PermDatabase.erase`, and unused-target insertion
  `PermDatabase.insert`.
* `Quantum.PermDatabase.instability`: the two-sided database instability `I_perm(π, t)` of an
  arbitrary (not necessarily monotone) labelling `π : PermDatabase S → ι`, taking the maximum
  over databases `|D| < t` of both the forward flip rate (over unused outputs `y ∉ im(D)` for
  `x ∉ dom(D)`) and the inverse flip rate (over unused inputs `x ∉ dom(D)` for `y ∉ im(D)`).
-/

public section

open scoped ENNReal

namespace Quantum

/-- Injectivity on defined entries: no two distinct inputs map to the same output. -/
@[expose]
def InjectiveOnSome {S : Type*} (D : Database S S) : Prop :=
  ∀ ⦃x₁ x₂ y : S⦄, D x₁ = some y → D x₂ = some y → x₁ = x₂

/-- A partial permutation on `S`: a partial table `Database S S` that is injective on its
defined cells, recording no insertion order (Carolan–Majenz, arXiv:2609.28469, Definition 3.4). -/
@[expose]
def PermDatabase (S : Type*) : Type _ :=
  { D : Database S S // InjectiveOnSome D }

namespace PermDatabase

section Basic

variable {S : Type*}

@[ext]
theorem ext {D₁ D₂ : PermDatabase S} (h : D₁.1 = D₂.1) : D₁ = D₂ :=
  Subtype.ext h

instance [DecidableEq S] [Fintype S] : DecidableEq (PermDatabase S) :=
  inferInstanceAs (DecidableEq { D : Database S S // InjectiveOnSome D })

instance [Finite S] : Finite (PermDatabase S) :=
  Subtype.finite

noncomputable instance instFintype [Fintype S] [DecidableEq S] : Fintype (PermDatabase S) :=
  Fintype.ofFinite _

/-- Look up an input `x : S` in the partial permutation. -/
@[expose]
def apply (D : PermDatabase S) (x : S) : Option S :=
  D.1 x

/-- Look up an input with default `0` when absent. -/
@[expose]
def lookup [Zero S] (D : PermDatabase S) (x : S) : S :=
  D.1.lookup x

@[simp]
theorem apply_eq (D : PermDatabase S) (x : S) : D.apply x = D.1 x :=
  rfl

/-- The empty partial permutation. -/
@[expose]
def empty : PermDatabase S :=
  ⟨Database.empty, fun _ _ _ h ↦ by simp [Database.empty] at h⟩

@[simp]
theorem empty_apply (x : S) : (empty : PermDatabase S).apply x = none :=
  rfl

/-- A total permutation viewed as a complete partial permutation. -/
@[expose]
def ofPerm (φ : Equiv.Perm S) : PermDatabase S :=
  ⟨Database.ofFun φ, fun _ _ _ h₁ h₂ ↦
    φ.injective (Option.some_injective _ (h₁.trans h₂.symm))⟩

@[simp]
theorem ofPerm_apply (φ : Equiv.Perm S) (x : S) : (ofPerm φ).apply x = some (φ x) :=
  rfl

/-- Number of defined `(x, y)` pairs in the partial permutation. -/
@[expose]
def size [Fintype S] (D : PermDatabase S) : ℕ :=
  D.1.size

@[simp]
theorem size_empty [Fintype S] : (empty : PermDatabase S).size = 0 :=
  Database.size_empty

theorem size_eq_zero_iff [Fintype S] {D : PermDatabase S} : D.size = 0 ↔ D = empty := by
  constructor
  · intro h
    apply Subtype.ext
    funext x
    by_contra hx
    have hx' : D.1 x ≠ none := fun h0 ↦ hx (by rw [h0]; rfl)
    have hpos : 0 < D.size := Finset.card_pos.mpr
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.mpr hx'⟩⟩
    omega
  · rintro rfl
    exact size_empty

/-- Extension order on partial permutations: `D'` contains every edge of `D`. -/
@[expose]
def Extends (D' D : PermDatabase S) : Prop :=
  ∀ x y, D.1 x = some y → D'.1 x = some y

/-- Outputs not yet in the image of `D`. -/
abbrev UnusedOut (D : PermDatabase S) :=
  { y : S // ∀ x : S, D.1 x ≠ some y }

/-- Inputs not yet in the domain of `D`. -/
abbrev UnusedIn (D : PermDatabase S) :=
  { x : S // D.1 x = none }

instance [Fintype S] [DecidableEq S] (D : PermDatabase S) : Fintype D.UnusedOut :=
  inferInstanceAs (Fintype { y : S // ∀ x : S, D.1 x ≠ some y })

instance [DecidableEq S] (D : PermDatabase S) : DecidableEq D.UnusedOut :=
  inferInstanceAs (DecidableEq { y : S // ∀ x : S, D.1 x ≠ some y })

end Basic

section Mutate

variable {S : Type*} [DecidableEq S]

/-- Remove any entry at input `x`. -/
@[expose]
def erase (x : S) (D : PermDatabase S) : PermDatabase S :=
  ⟨Function.update D.1 x none, by
    intro x₁ x₂ y h₁ h₂
    by_cases hx₁ : x₁ = x
    · simp [hx₁] at h₁
    · by_cases hx₂ : x₂ = x
      · simp [hx₂] at h₂
      · rw [Function.update_of_ne hx₁] at h₁
        rw [Function.update_of_ne hx₂] at h₂
        exact D.2 h₁ h₂⟩

@[simp]
theorem erase_apply_self (x : S) (D : PermDatabase S) : (D.erase x).1 x = none := by
  change Function.update D.1 x none x = none
  exact Function.update_self x none D.1

theorem erase_apply_of_ne {x z : S} (h : z ≠ x) (D : PermDatabase S) :
    (D.erase x).1 z = D.1 z := by
  change Function.update D.1 x none z = D.1 z
  exact Function.update_of_ne h none D.1

theorem erase_of_apply_eq_none {x : S} {D : PermDatabase S} (hx : D.1 x = none) :
    D.erase x = D := by
  ext z
  by_cases h : z = x
  · subst h; simp [hx]
  · simp [erase_apply_of_ne h]

/-- Insert `(x, y)` into `D`, provided no input other than `x` already maps to `y`. -/
@[expose]
def insert (D : PermDatabase S) (x y : S) (hy : ∀ x', x' ≠ x → D.1 x' ≠ some y) :
    PermDatabase S :=
  ⟨Function.update D.1 x (some y), by
    intro x₁ x₂ z h₁ h₂
    by_cases hx₁ : x₁ = x <;> by_cases hx₂ : x₂ = x
    · exact hx₁.trans hx₂.symm
    · subst hx₁
      simp only [Function.update_self, Option.some.injEq] at h₁
      rw [Function.update_of_ne hx₂, ← h₁] at h₂
      exact absurd h₂ (hy x₂ hx₂)
    · subst hx₂
      simp only [Function.update_self, Option.some.injEq] at h₂
      rw [Function.update_of_ne hx₁, ← h₂] at h₁
      exact absurd h₁ (hy x₁ hx₁)
    · rw [Function.update_of_ne hx₁] at h₁
      rw [Function.update_of_ne hx₂] at h₂
      exact D.2 h₁ h₂⟩

@[simp]
theorem insert_apply_self (D : PermDatabase S) (x y : S) (hy : ∀ x', x' ≠ x → D.1 x' ≠ some y) :
    (D.insert x y hy).1 x = some y := by
  change Function.update D.1 x (some y) x = some y
  exact Function.update_self x (some y) D.1

theorem insert_apply_of_ne (D : PermDatabase S) {x z : S} (y : S)
    (hy : ∀ x', x' ≠ x → D.1 x' ≠ some y) (h : z ≠ x) :
    (D.insert x y hy).1 z = D.1 z := by
  change Function.update D.1 x (some y) z = D.1 z
  exact Function.update_of_ne h (some y) D.1

theorem erase_insert {D : PermDatabase S} {x y : S} (hx : D.1 x = none)
    (hy : ∀ x', x' ≠ x → D.1 x' ≠ some y) :
    (D.insert x y hy).erase x = D := by
  ext z
  by_cases h : z = x
  · subst h; simp [hx]
  · simp [erase_apply_of_ne h, insert_apply_of_ne _ _ _ h]

theorem insert_erase_eq_self {D : PermDatabase S} {x y : S} (hxy : D.1 x = some y) :
    (D.erase x).insert x y (fun x' hx' h ↦ by
      rw [erase_apply_of_ne hx'] at h
      exact hx' (D.2 h hxy)) = D := by
  ext z
  by_cases h : z = x
  · subst h; simp [hxy]
  · simp [insert_apply_of_ne _ _ _ h, erase_apply_of_ne h]

theorem unusedOut_of_erase {D : PermDatabase S} {x y : S} (hxy : D.1 x = some y) :
    ∀ x', (D.erase x).1 x' ≠ some y := by
  intro x' hx'
  by_cases h : x' = x
  · subst h; simp at hx'
  · rw [erase_apply_of_ne h] at hx'
    exact h (D.2 hx' hxy)

theorem size_insert_of_eq_none [Fintype S] {D : PermDatabase S} {x y : S} (hx : D.1 x = none)
    (hy : ∀ x', x' ≠ x → D.1 x' ≠ some y) :
    (D.insert x y hy).size = D.size + 1 := by
  change Database.size (Function.update D.1 x (some y)) = D.1.size + 1
  rw [Database.size, Database.size,
    ← Finset.card_insert_of_notMem (s := Finset.univ.filter fun z ↦ (D.1 z).isSome)
      (a := x) (by simp [hx])]
  congr 1
  ext z
  by_cases h : z = x <;> simp [h]

theorem size_erase_add_one [Fintype S] {D : PermDatabase S} {x y : S} (hxy : D.1 x = some y) :
    (D.erase x).size + 1 = D.size := by
  have hx : (D.erase x).1 x = none := erase_apply_self x D
  have h := size_insert_of_eq_none (D := D.erase x) (x := x) (y := y) hx
    (fun x' hx' ↦ by rw [erase_apply_of_ne hx']; exact fun h' ↦ hx' (D.2 h' hxy))
  rw [insert_erase_eq_self hxy] at h
  exact h.symm

omit [DecidableEq S] in
/-- If `D` misses at least one input `x`, then `D.UnusedOut` is nonempty (because `D` maps at
most `|S| - 1` other inputs injectively). -/
theorem nonempty_unusedOut_of_exists_none [Finite S] {D : PermDatabase S}
    (hx : ∃ x : S, D.1 x = none) : Nonempty D.UnusedOut := by
  classical
  let _ := Fintype.ofFinite S
  obtain ⟨x₀, hx₀⟩ := hx
  let dom : Finset S := Finset.univ.filter fun x ↦ (D.1 x).isSome
  let im : Finset S := dom.image fun x ↦ (D.1 x).getD x₀
  have hdom_card : dom.card < Fintype.card S := by
    have hsub : dom ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
      exact ⟨x₀, Finset.mem_univ _, by simp [dom, hx₀]⟩
    simpa [Finset.card_univ] using Finset.card_lt_card hsub
  have him_card : im.card ≤ dom.card := Finset.card_image_le
  have him_lt : im.card < Fintype.card S := lt_of_le_of_lt him_card hdom_card
  have hdiff : (Finset.univ \ im).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.univ ⊆ im := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨y, hy⟩ := hdiff
  rw [Finset.mem_sdiff, Finset.mem_image] at hy
  refine ⟨⟨y, fun x hx' ↦ hy.2 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hx']⟩, ?_⟩⟩⟩
  simp [hx']

end Mutate

section Inverse

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Inverse partial lookup: find the unique `x` such that `D x = some y`, if one exists. -/
@[expose]
noncomputable def invApply (D : PermDatabase S) (y : S) : Option S :=
  open Classical in
  if h : ∃ x : S, D.1 x = some y then some h.choose else none

theorem invApply_eq_some_iff (D : PermDatabase S) (y x : S) :
    D.invApply y = some x ↔ D.1 x = some y := by
  classical
  unfold invApply
  split_ifs with h
  · constructor
    · intro hEq
      cases Option.some.inj hEq
      exact h.choose_spec
    · intro hx
      exact congrArg some (D.2 h.choose_spec hx)
  · exact ⟨(fun hEq ↦ by cases hEq), fun hx ↦ (h ⟨x, hx⟩).elim⟩

/-- The inverse partial permutation `D⁻¹` obtained by swapping inputs and outputs. -/
@[expose]
noncomputable def symm (D : PermDatabase S) : PermDatabase S where
  val := D.invApply
  property y₁ y₂ x h₁ h₂ := by
    rw [invApply_eq_some_iff] at h₁ h₂
    exact Option.some.inj (h₁.symm.trans h₂)

@[simp]
theorem symm_apply_eq_some_iff (D : PermDatabase S) (y x : S) :
    D.symm.apply y = some x ↔ D.apply x = some y :=
  invApply_eq_some_iff D y x

@[simp]
theorem symm_apply_eq_none_iff (D : PermDatabase S) (y : S) :
    D.symm.apply y = none ↔ ∀ x : S, D.apply x ≠ some y := by
  rw [Option.eq_none_iff_forall_ne_some]
  refine forall_congr' fun x ↦ ?_
  exact not_congr (symm_apply_eq_some_iff D y x)

/-- Inverting twice recovers the original partial permutation. -/
@[simp]
theorem symm_symm (D : PermDatabase S) : D.symm.symm = D := by
  apply Subtype.ext
  funext x
  change D.symm.symm.apply x = D.apply x
  cases hx : D.apply x with
  | none =>
    rw [symm_apply_eq_none_iff]
    intro y hy
    rw [symm_apply_eq_some_iff] at hy
    rw [hx] at hy
    cases hy
  | some y =>
    exact (symm_apply_eq_some_iff D.symm x y).mpr ((symm_apply_eq_some_iff D y x).mpr hx)

@[simp]
theorem symm_empty : (empty : PermDatabase S).symm = empty := by
  apply Subtype.ext
  funext y
  change (empty : PermDatabase S).symm.apply y = (empty : PermDatabase S).apply y
  rw [empty_apply, symm_apply_eq_none_iff]
  intro x h
  cases h

/-- Inversion preserves the number of defined pairs. -/
@[simp]
theorem size_symm (D : PermDatabase S) : D.symm.size = D.size := by
  classical
  unfold size Database.size
  refine Finset.card_bij (fun y hy ↦ (D.symm.1 y).get (Finset.mem_filter.mp hy).2)
    (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ h ↦ ?_) (fun x hx ↦ ?_)
  · have hy' : (D.symm.1 y).isSome := (Finset.mem_filter.mp hy).2
    have hxy : D.1 ((D.symm.1 y).get hy') = some y :=
      (symm_apply_eq_some_iff D y _).mp (Option.some_get hy').symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hxy]⟩
  · have h1 := (symm_apply_eq_some_iff D y₁ _).mp
      (Option.some_get (Finset.mem_filter.mp hy₁).2).symm
    have h2 := (symm_apply_eq_some_iff D y₂ _).mp
      (Option.some_get (Finset.mem_filter.mp hy₂).2).symm
    change D.1 _ = some y₁ at h1
    change D.1 _ = some y₂ at h2
    rw [h] at h1
    exact Option.some.inj (h1.symm.trans h2)
  · have hx' : (D.1 x).isSome := (Finset.mem_filter.mp hx).2
    let y := (D.1 x).get hx'
    have hxy : D.1 x = some y := (Option.some_get hx').symm
    have hyx : D.symm.1 y = some x := (symm_apply_eq_some_iff D y x).mpr hxy
    refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hyx]⟩, ?_⟩
    simp [hyx]

/-- Inversion as a permutation of `PermDatabase S`. -/
@[expose]
noncomputable def symmEquiv (S : Type*) [Fintype S] [DecidableEq S] :
    Equiv.Perm (PermDatabase S) where
  toFun := symm
  invFun := symm
  left_inv := symm_symm
  right_inv := symm_symm

end Inverse

/-! ## Two-sided database instability -/

section Instability

variable {S : Type} [Fintype S] [DecidableEq S] {ι : Type*}

/-- Fraction of unused outputs `y ∉ im(D)` whose insertion at `x ∉ dom(D)` changes the label
`π D`. Returns `0` when no unused output exists. -/
@[expose]
noncomputable def forwardFlip (π : PermDatabase S → ι) (D : PermDatabase S)
    (x : S) (_hx : D.1 x = none) : ℝ≥0∞ :=
  open Classical in
  ((Finset.univ.filter fun y : D.UnusedOut ↦
    π (D.insert x y.1 fun x' _ ↦ y.2 x') ≠ π D).card : ℝ≥0∞) / Fintype.card D.UnusedOut

/-- One-sided permutation instability over databases with fewer than `t` defined entries. -/
@[expose]
noncomputable def oneSidedInstability (π : PermDatabase S → ι) (t : ℕ) : ℝ≥0∞ :=
  ⨆ (D : PermDatabase S) (_ : D.size < t) (x : S) (hx : D.1 x = none),
    forwardFlip π D x hx

/-- **Two-sided permutation instability** `I_perm(π, t)` of a labelling `π : PermDatabase S → ι`
at query bound `t`: the maximum of the forward instability of `π` and the inverse instability
(equivalently, the forward instability of `π ∘ symm`). Defined for arbitrary non-monotone `π`. -/
@[expose]
noncomputable def instability (π : PermDatabase S → ι) (t : ℕ) : ℝ≥0∞ :=
  max (oneSidedInstability π t) (oneSidedInstability (fun D ↦ π D.symm) t)

theorem forwardFlip_le_one (π : PermDatabase S → ι) (D : PermDatabase S)
    (x : S) (hx : D.1 x = none) : forwardFlip π D x hx ≤ 1 := by
  classical
  unfold forwardFlip
  have : Nonempty D.UnusedOut := nonempty_unusedOut_of_exists_none ⟨x, hx⟩
  have hpos : (0 : ℝ≥0∞) < Fintype.card D.UnusedOut :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [ENNReal.div_le_iff_le_mul (.inl hpos.ne') (.inl (ENNReal.natCast_ne_top _)), one_mul]
  exact_mod_cast (Finset.card_filter_le Finset.univ _)

/-- Every two-sided instability is at most `1`. -/
theorem instability_le_one (π : PermDatabase S → ι) (t : ℕ) :
    instability π t ≤ 1 := by
  refine max_le ?_ ?_ <;>
    exact iSup_le fun D ↦ iSup_le fun _ ↦ iSup_le fun x ↦ iSup_le fun hx ↦
      forwardFlip_le_one _ D x hx

/-- Zero query bound gives zero instability. -/
@[simp]
theorem instability_zero (π : PermDatabase S → ι) : instability π 0 = 0 := by
  have h0 (ψ : PermDatabase S → ι) : oneSidedInstability ψ 0 = 0 := by
    unfold oneSidedInstability
    simp
  simp [instability, h0]

/-- Any constant labelling has zero instability. -/
@[simp]
theorem instability_const (i₀ : ι) (t : ℕ) :
    instability (fun _ : PermDatabase S ↦ i₀) t = 0 := by
  have h0 : oneSidedInstability (fun _ : PermDatabase S ↦ i₀) t = 0 := by
    unfold oneSidedInstability forwardFlip
    simp
  simp [instability, h0]

/-- Two-sided instability is invariant under database inversion. -/
theorem instability_symm (π : PermDatabase S → ι) (t : ℕ) :
    instability (fun D ↦ π D.symm) t = instability π t := by
  simp only [instability, symm_symm]
  exact max_comm _ _

/-- Coarsening a labelling does not increase its two-sided instability. -/
theorem instability_comp_le {κ : Type*} (f : ι → κ) (π : PermDatabase S → ι) (t : ℕ) :
    instability (f ∘ π) t ≤ instability π t := by
  have hone (ψ : PermDatabase S → ι) :
      oneSidedInstability (f ∘ ψ) t ≤ oneSidedInstability ψ t := by
    classical
    refine iSup_le fun D ↦ iSup_le fun hD ↦ iSup_le fun x ↦ iSup_le fun hx ↦ ?_
    refine le_trans ?_
      (le_iSup_of_le D <| le_iSup_of_le hD <| le_iSup_of_le x <| le_iSup_of_le hx le_rfl)
    unfold forwardFlip
    gcongr
    intro h
    exact congrArg f h
  exact max_le (le_trans (hone π) (le_max_left _ _))
    (le_trans (hone (fun D ↦ π D.symm)) (le_max_right _ _))

end Instability

end PermDatabase

end Quantum
