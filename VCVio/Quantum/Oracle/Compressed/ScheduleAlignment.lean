/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Simultaneous alignment of hidden directions

The register indexes permutations of a finite address space. A profile f
on positions induces one vector per hidden address g by evaluating f at
the position of g. Equal-energy centered profiles are interchangeable by
a single public reflection that also fixes the uniform vector.
-/

public section
namespace Quantum.ScheduleSearch
open Submodule
open scoped RealInnerProductSpace
noncomputable section

variable {N : ℕ}

/-- Amplitudes indexed by permutations. -/
abbrev Space (N : ℕ) := EuclideanSpace ℝ (Equiv.Perm (Fin N))

/-- Profile on the position of a single hidden point. -/
@[expose] def vec (f : Fin N → ℝ) (g : Fin N) : Space N := WithLp.toLp 2 fun p => f (p g)

/-- Permuting the hidden labels preserves every pairwise inner product. -/
theorem inner_vec_relabel (f b : Fin N → ℝ) (g h : Fin N) (e : Equiv.Perm (Fin N)) :
    ⟪vec f (e g), vec b (e h)⟫ = ⟪vec f g, vec b h⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Equiv.sum_comp (Equiv.mulRight e) (fun p => ⟪f (p g), b (p h)⟫)

/-- Each position occurs equally often. -/
theorem sum_profile_eq_zero (f : Fin N → ℝ) (g : Fin N) (zero : ∑ i, f i = 0) :
    ∑ p : Equiv.Perm (Fin N), f (p g) = 0 := by
  have same (h : Fin N) : ∑ p : Equiv.Perm (Fin N), f (p h) =
      ∑ p : Equiv.Perm (Fin N), f (p g) := by
    simpa using Equiv.sum_comp (Equiv.mulRight (Equiv.swap g h))
      (fun p : Equiv.Perm (Fin N) => f (p g))
  have pos : 0 < N := Nat.zero_lt_of_lt g.isLt
  have e : ∑ _ : Fin N, (∑ p : Equiv.Perm (Fin N), f (p g)) = 0 := by
    calc
      _ = ∑ h, ∑ p : Equiv.Perm (Fin N), f (p h) :=
        Finset.sum_congr rfl fun h _ => (same h).symm
      _ = 0 := by rw [Finset.sum_comm]; simp [Equiv.sum_comp, zero]
  simpa [pos.ne'] using e

/-- A centered profile orthogonal to a second profile remains orthogonal
even when the two hidden labels differ. -/
theorem cross_zero (f b : Fin N → ℝ) (g h : Fin N) (zero : ∑ i, f i = 0)
    (dot : ∑ i, b i * f i = 0) : ⟪vec f g, vec b h⟫ = 0 := by
  have diag : ⟪vec f h, vec b h⟫ = 0 := by
    simpa [PiLp.inner_apply, vec, Real.inner_apply] using
      sum_profile_eq_zero (fun i => b i * f i) h dot
  by_cases eq : g = h
  · exact eq ▸ diag
  have same (i : Fin N) (hi : i ≠ h) : ⟪vec f i, vec b h⟫ = ⟪vec f g, vec b h⟫ := by
    simpa [Equiv.swap_apply_of_ne_of_ne (Ne.symm eq) (Ne.symm hi)] using
      inner_vec_relabel f b g h (Equiv.swap g i)
  have total : ∑ i, ⟪vec f i, vec b h⟫ = 0 := by
    rw [← sum_inner, show ∑ i, vec f i = 0 from ?_, inner_zero_left]
    ext p
    simp [vec, Equiv.sum_comp, zero]
  have pos : 0 < (Finset.univ.erase h).card :=
    Finset.card_pos.mpr ⟨g, Finset.mem_erase.mpr ⟨eq, Finset.mem_univ _⟩⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h), diag, zero_add,
    Finset.sum_congr rfl (fun i hi => same i (Finset.mem_erase.mp hi).1),
    Finset.sum_const, nsmul_eq_mul] at total
  exact (mul_eq_zero.mp total).resolve_left (by positivity)

/-- The reflection flips all differences between corresponding directions. -/
@[expose] def align (f b : Fin N → ℝ) : Space N ≃ₗᵢ[ℝ] Space N :=
  (span ℝ (Set.range fun g => vec f g - vec b g))ᗮ.reflection

/-- The alignment fixes every vector orthogonal to all corresponding profile differences. -/
theorem align_fixed (f b : Fin N → ℝ) (v : Space N)
    (orth : ∀ g, ⟪vec f g - vec b g, v⟫ = 0) : align f b v = v := by
  apply reflection_mem_subspace_eq_self
  rw [mem_orthogonal]
  have h : span ℝ (Set.range fun g => vec f g - vec b g) ≤ (ℝ ∙ v)ᗮ := by
    apply span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact mem_orthogonal_singleton_iff_inner_left.mpr (orth g)
  exact fun _ hu => mem_orthogonal_singleton_iff_inner_left.mp (h hu)

/-- For centred profiles with equal squared norms, the same alignment maps each direction of the
first profile to its partner in the second. -/
theorem align_vec (f b : Fin N → ℝ) (g : Fin N)
    (hf : ∑ i, f i = 0) (hb : ∑ i, b i = 0) (energy : ∑ i, f i ^ 2 = ∑ i, b i ^ 2) :
    align f b (vec f g) = vec b g := by
  have add := align_fixed f b (vec f g + vec b g) (by
    intro i
    change ⟪vec (fun j => f j - b j) i, vec (fun j => f j + b j) g⟫ = 0
    apply cross_zero
    · rw [Finset.sum_sub_distrib, hf, hb, sub_self]
    · simp_rw [← sq_sub_sq]
      rw [Finset.sum_sub_distrib, energy, sub_self])
  have sub : align f b (vec f g - vec b g) = -(vec f g - vec b g) :=
    reflection_mem_subspace_orthogonal_precomplement_eq_neg (subset_span ⟨g,rfl⟩)
  rw [map_add] at add
  rw [map_sub] at sub
  exact sub_eq_zero.mp (by
    apply (smul_eq_zero.mp (show (2 : ℝ) • (align f b (vec f g) - vec b g) = 0 by
      rw [two_smul]
      calc
        _ = (align f b (vec f g) + align f b (vec b g)) +
            (align f b (vec f g) - align f b (vec b g)) - (vec b g + vec b g) := by abel
        _ = 0 := by rw [add, sub]; abel)).resolve_left (by norm_num))

end
end Quantum.ScheduleSearch
