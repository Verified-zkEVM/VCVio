/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.UnionSigning
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.UnionQuery
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.UnionSigning
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.UnionQuery
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Adaptive

/-!
# Occupied cells in unsigned digest-address families

A fresh signing read retires its entire address family from the occupancy count.
A direct coherent call can increase this count by at most the incoming squared norm.
The set of addresses counted here is separate from the forgery eligibility mask.
-/

public section

open Quantum Matrix
open scoped BigOperators

namespace SLHDSA.SHAKE128s.AdaptiveFors

variable {X Y E R : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [Fintype R]

/-- Number of occupied cells in a set of raw addresses, as a diagonal weight. -/
def occupiedCount (s : Finset X) (D : Database X Y) : ℝ :=
  ∑ x ∈ s, if (D x).isSome then 1 else 0

/-- Unnormalized expectation of occupancy with a workspace-dependent address set. -/
noncomputable def occupancyMass (s : E → Finset X) (ψ : E → Database X Y → ℂ) : ℝ :=
  ∑ e, ∑ D, occupiedCount (s e) D * ‖ψ e D‖ ^ 2

private abbrev restored (a : X) (t : Rest (Y := Y) a) (u : Option Y) : Database X Y :=
  (Equiv.funSplitAt a (Option Y)).symm (u, t)

/-- Occupancy after reading an honest answer and recompressing the addressed cell.
The mask supplied here is the one in force after the signing call. -/
noncomputable def signingPostOccupancy (s : E → Finset X) (addr : E → R → X)
    (fallback : Y) (ψ : E → Database X Y → ℂ) : ℝ :=
  𝔼 r, ∑ e, let a := addr e r
            ∑ t : Rest (Y := Y) a, ∑ y, ∑ u,
              occupiedCount (s e) (restored a t u) * ‖readBranch fallback y (fibre ψ e a t) u‖ ^ 2

/-- An honest read outside the post-signing mask preserves its entire occupation expectation,
including correlations with the unmeasured database and workspace. -/
theorem signingPostOccupancy_eq [Nonempty R] [Nonempty Y] (s : E → Finset X) (addr : E → R → X)
    (outside : ∀ e r, addr e r ∉ s e) (fallback : Y) (ψ : E → Database X Y → ℂ) :
    signingPostOccupancy s addr fallback ψ = occupancyMass s ψ := by
  classical
  unfold signingPostOccupancy occupancyMass
  rw [← Fintype.expect_const (ι := R) (∑ e, ∑ D, _ * ‖ψ e D‖ ^ 2)]
  apply Finset.expect_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro e _
  let a := addr e r
  let eqv := Equiv.funSplitAt a (Option Y)
  rw [← eqv.symm.sum_comp (fun D => occupiedCount (s e) D * ‖ψ e D‖ ^ 2),
    Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro t _
  have constant (u : Option Y) :
      occupiedCount (s e) (restored a t u) = occupiedCount (s e) (restored a t none) := by
    apply Finset.sum_congr rfl
    intro x hx
    have h : x ≠ a := fun he => outside e r (he ▸ hx : a ∈ s e)
    simp [restored, Equiv.funSplitAt_symm_apply, h]
  change (∑ y, ∑ u, occupiedCount (s e) (restored a t u) * _) =
    ∑ u, occupiedCount (s e) (restored a t u) * ‖fibre ψ e a t u‖ ^ 2
  simp_rw [constant, ← Finset.mul_sum]
  exact congrArg (_ * ·) (readMass_univ fallback (fibre ψ e a t))

/-- Retiring an entire counted, injectively encoded family pays exactly the occupied
fraction of its uniform randomizer times the size of the randomizer space. -/
theorem signingPostOccupancy_add_family_eq [Nonempty R] [Nonempty Y]
    (s : E → Finset X) (addr : E → R ↪ X) (counted : ∀ e r, addr e r ∈ s e)
    (fallback : Y) (ψ : E → Database X Y → ℂ) :
    signingPostOccupancy (fun e => s e \ Finset.univ.map (addr e)) (fun e => addr e) fallback ψ +
      Fintype.card R * signingOccupiedMass (fun e => addr e) ψ = occupancyMass s ψ := by
  classical
  rw [signingPostOccupancy_eq _ _ (by simp) fallback ψ]
  unfold signingOccupiedMass
  rw [mul_div_cancel₀ _ (by positivity : (Fintype.card R : ℝ) ≠ 0)]
  unfold occupancyMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro D _
  rw [← add_mul]
  congr 1
  let family := Finset.univ.map (addr e)
  have sub : family ⊆ s e := by
    intro x hx
    obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hx
    exact counted e r
  have cardEq : ((Finset.univ.filter fun r => (D (addr e r)).isSome).card : ℝ) =
      occupiedCount family D := by simp [occupiedCount, family, Finset.sum_boole, Finset.filter_map]
  rw [cardEq]
  exact Finset.sum_sdiff sub

variable {M : Type} [DecidableEq M]

/-- Raw cells belonging to any represented frame outside the signing history. -/
noncomputable def unsignedFrameCells (addr : R × M ↪ X) (signed : Finset M) : Finset X := by
  classical
  exact Finset.univ.filter fun x => ∃ r m, m ∉ signed ∧ addr (r, m) = x

/-- Randomizer-indexed raw addresses at one frame. -/
def frameFamily (addr : R × M ↪ X) (m : M) : R ↪ X :=
  ⟨fun r => addr (r, m), fun _ _ h => congrArg Prod.fst (addr.injective h)⟩

omit [DecidableEq X] [DecidableEq M] in
/-- Every randomizer of a frame is counted precisely until its first signature. -/
theorem mem_unsignedFrameCells_iff (addr : R × M ↪ X) (signed : Finset M) (r : R) (m : M) :
    addr (r, m) ∈ unsignedFrameCells addr signed ↔ m ∉ signed := by
  classical
  simp only [unsignedFrameCells, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, n, h, eq⟩
    have hn : n = m := congrArg Prod.snd (addr.injective eq)
    exact hn ▸ h
  · exact fun h => ⟨r, m, h, rfl⟩

/-- Inserting a frame in the history retires exactly that frame's addresses, independent
of the randomizer used. This identity also holds for repeat requests. -/
theorem unsignedFrameCells_insert (addr : R × M ↪ X) (signed : Finset M) (m : M) :
    unsignedFrameCells addr (insert m signed) =
      unsignedFrameCells addr signed \ Finset.univ.map (frameFamily addr m) := by
  classical
  ext x
  by_cases hit : ∃ r, addr (r, m) = x
  · obtain ⟨r, rfl⟩ := hit
    have mem : addr (r, m) ∈ Finset.univ.map (frameFamily addr m) :=
      Finset.mem_map.mpr ⟨r, Finset.mem_univ _, rfl⟩
    simp [mem_unsignedFrameCells_iff, mem]
  · have outside : x ∉ Finset.univ.map (frameFamily addr m) := by
      intro hx
      obtain ⟨r, _, eq⟩ := Finset.mem_map.mp hx
      exact hit ⟨r, eq⟩
    simp only [Finset.mem_sdiff, outside, not_false_eq_true, and_true, unsignedFrameCells,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
    constructor
    · rintro ⟨r, n, ⟨_, hn⟩, eq⟩
      exact ⟨r, n, hn, eq⟩
    · rintro ⟨r, n, hn, eq⟩
      exact ⟨r, n, ⟨fun he => hit ⟨r, he ▸ eq⟩, hn⟩, eq⟩

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
private theorem count_update_bounds (s : Finset X) (D : Database X Y) (a : X) (u : Option Y) :
    occupiedCount (s.erase a) D ≤ occupiedCount s (Function.update D a u) ∧
      occupiedCount s (Function.update D a u) ≤ occupiedCount (s.erase a) D + 1 := by
  classical
  have unchanged : occupiedCount (s.erase a) (Function.update D a u) =
      occupiedCount (s.erase a) D := by
    exact Finset.sum_congr rfl fun x hx => by
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  by_cases h : a ∈ s
  · have split := Finset.sum_erase_add (s := s) (fun x =>
      if ((Function.update D a u) x).isSome then (1 : ℝ) else 0) h
    change occupiedCount (s.erase a) (Function.update D a u) + _ =
      occupiedCount s (Function.update D a u) at split
    rw [unchanged] at split
    rw [← split]
    split_ifs <;> constructor <;> linarith
  · rw [Finset.erase_eq_of_notMem h] at unchanged ⊢
    rw [unchanged]
    exact ⟨le_rfl, by linarith⟩

variable [AddCommGroup Y]

private theorem occupancy_phase_le (s : Finset X) (ψ : (X × AddChar Y ℂ) × Database X Y → ℂ) :
    (∑ j, occupiedCount s j.2 * ‖(phaseOracle X Y *ᵥ ψ) j‖ ^ 2) ≤
      (∑ j, occupiedCount s j.2 * ‖ψ j‖ ^ 2) + ∑ j, ‖ψ j‖ ^ 2 := by
  classical
  let eqv := phaseCellSplit (X := X) (Q := AddChar Y ℂ) (Y := Y)
  rw [← Finset.sum_add_distrib]
  rw [← eqv.symm.sum_comp (fun j => occupiedCount s j.2 * ‖(phaseOracle X Y *ᵥ ψ) j‖ ^ 2),
    ← eqv.symm.sum_comp (fun j => occupiedCount s j.2 * ‖ψ j‖ ^ 2 + ‖ψ j‖ ^ 2)]
  simp only [Fintype.sum_prod_type_right]
  apply Finset.sum_le_sum
  intro c _
  let v (u : Option Y) := ψ (eqv.symm (u, c))
  let U := phaseCell Y c.1.2
  let base := occupiedCount (s.erase c.1.1) c.emptyDatabase
  have bounds (u : Option Y) : base ≤ occupiedCount s (eqv.symm (u, c)).2 ∧
      occupiedCount s (eqv.symm (u, c)).2 ≤ base + 1 := by
    simpa only [eqv, phaseCellSplit_symm_eq_update] using
      count_update_bounds s c.emptyDatabase c.1.1 u
  have unit := conjTranspose_phaseCell_mul_self c.1.2
  have mass : ∑ i, ‖(U *ᵥ v) i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 :=
    sum_norm_mulVec_sq_eq_of_conjTranspose_mul_self unit v
  change (∑ u, occupiedCount s (eqv.symm (u, c)).2 * _) ≤ _
  simp_rw [show ∀ u, (phaseOracle X Y *ᵥ ψ) (eqv.symm (u, c)) = (U *ᵥ v) u from phase_fibre ψ c]
  calc
    _ ≤ ∑ u, (base + 1) * ‖(U *ᵥ v) u‖ ^ 2 :=
      Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (bounds u).2 (sq_nonneg _)
    _ = ∑ u, (base + 1) * ‖v u‖ ^ 2 := by simp only [← Finset.mul_sum, mass]
    _ ≤ _ := Finset.sum_le_sum fun u _ => by
      rw [add_mul, one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (bounds u).1 (sq_nonneg _)) le_rfl

/-- A direct compressed-oracle call increases occupation by at most the incoming trace,
for arbitrary coherent input and masks indexed by an untouched workspace coordinate. -/
theorem occupancy_query_le_trace (s : E → Finset X) (ψ : E → (X × Y) × Database X Y → ℂ) :
    (∑ e, ∑ j, occupiedCount (s e) j.2 * ‖(compressedOracle X Y *ᵥ ψ e) j‖ ^ 2) ≤
      (∑ e, ∑ j, occupiedCount (s e) j.2 * ‖ψ e j‖ ^ 2) + ∑ e, ∑ j, ‖ψ e j‖ ^ 2 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  have commute : phaseOracle X Y *ᵥ (queryFourier X Y *ᵥ ψ e) =
      queryFourier X Y *ᵥ (compressedOracle X Y *ᵥ ψ e) := by
    simp [phaseOracle, mulVec_mulVec, Matrix.mul_assoc, conjTranspose_queryFourier_mul]
  have nonneg (D : Database X Y) : 0 ≤ occupiedCount (s e) D :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  simpa only [commute, fourier_score _ nonneg, sum_norm_mulVec_sq_eq_of_conjTranspose_mul_self
    (conjTranspose_queryFourier_mul X Y)] using
    occupancy_phase_le (s e) (queryFourier X Y *ᵥ ψ e)

end SLHDSA.SHAKE128s.AdaptiveFors
