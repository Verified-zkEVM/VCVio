/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Classical
import QuantumFoundations.SubInstrument.Relabel

/-!
# Deterministic basis reads on quantum ports

A port step can permute its basis and return a fixed classical label. Preparing one input
basis state and measuring its output returns a deterministic value while preserving the
held register and private memory.
-/

public section

open Quantum OracleComp OracleSpec Matrix
open scoped Kronecker

namespace Quantum.QuantumRuntime

variable {spec : QuantumOracleSpec} (R : QuantumRuntime spec) {A : QReg}

/-- On a relabelling port with a deterministic result, a framed call relabels the whole
register and returns the given result. -/
theorem queryStep_eq_relabel_bind_pure (p : spec.Port) (E : QReg) (e : A ≃ spec.In p × E)
    (perm : (spec.In p × R.D) ≃ (spec.Out p × R.D)) (r : spec.Result p)
    (h : R.step p = (SubInstrument.relabel perm).bind (fun _ => SubInstrument.pure r)) :
    R.queryStep p E e =
      (SubInstrument.relabel (((queryEquivIn e R.D).trans
        (perm.prodCongr (Equiv.refl E))).trans (queryEquivOut (spec.Out p) R.D E))).bind
          (fun _ => SubInstrument.pure r) := by
  simp only [queryStep, h, SubInstrument.frame_bind, SubInstrument.frame_pure,
    SubInstrument.frame_relabel, SubInstrument.bind_assoc, SubInstrument.pure_bind]
  rw [← SubInstrument.bind_assoc, SubInstrument.relabel_bind_relabel,
    ← SubInstrument.bind_assoc, SubInstrument.relabel_bind_relabel]

/-- A deterministic call followed by a relabelling acts by the composite basis
permutation even when the caller discards the port's classical result. -/
theorem run₂_queryBind_relabel_of_step (p : spec.Port) (E C : QReg)
    (e : A ≃ spec.In p × E) (f : spec.Out p × E ≃ C)
    (perm : (spec.In p × R.D) ≃ (spec.Out p × R.D)) (r : spec.Result p)
    (h : R.step p = (SubInstrument.relabel perm).bind (fun _ => SubInstrument.pure r)) :
    R.run₂ .instruments
      ((QuantumComp₂.query (L := LocalSig.instruments.{0}) (A := A) p E e).bind
        fun _ => QComp.act (B := C) (SubInstrument.relabel f)) =
      SubInstrument.relabel ((((queryEquivIn e R.D).trans
        (perm.prodCongr (Equiv.refl E))).trans (queryEquivOut (spec.Out p) R.D E)).trans
        (f.prodCongr (Equiv.refl R.D))) := by
  rw [R.run₂_query_bind .instruments p E e, R.queryStep_eq_relabel_bind_pure p E e perm r h]
  simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind, QuantumRuntime.run₂_act,
    SubInstrument.bind_pure, SubInstrument.frame_relabel, SubInstrument.relabel_bind_relabel]

/-- A port permutation transported by an intertwining basis change acts on the whole
caller register by the intertwining permutation and preserves the private basis state. -/
theorem framed_queryPerm_eq_of_intertwines {A I E D : Type*} (e : A ≃ I × E)
    (p : Equiv.Perm I) (g : Equiv.Perm A)
    (h : ∀ a, e (g a) = (p.prodCongr (Equiv.refl E)) (e a)) :
    ((((queryEquivIn e D).trans
        ((p.prodCongr (Equiv.refl D)).prodCongr (Equiv.refl E))).trans
        (queryEquivOut I D E)).trans (e.symm.prodCongr (Equiv.refl D))) =
      (g.prodCongr (Equiv.refl D)) := by
  apply Equiv.ext
  rintro ⟨a, d⟩
  exact Prod.ext (e.symm_apply_eq.mpr (h a).symm) rfl

end Quantum.QuantumRuntime

namespace Quantum.QComp

/-- Preparing the basis state `a`, relabelling it by `e` and measuring preserves both spectator
registers. The classical result is `read (e a) result`. -/
theorem framed_callBasis_relabel {spec : QuantumOracleSpec} (p : spec.Port) (B D : QReg)
    (a : spec.In p) (e : spec.In p ≃ spec.Out p) (result : spec.Result p)
    {β : Type} (read : spec.Out p → spec.Result p → β) :
    (((callBasisPrep.{_,_,0} p B a).frame D).bind fun _ =>
      (SubInstrument.relabel ((e.prodCongr (Equiv.refl B)).prodCongr (Equiv.refl D))).bind
        fun _ => (callBasisMeasure p B read result).frame D) =
      SubInstrument.pure (read (e a) result) := by
  classical
  apply DSubInstrument.ext
  funext c
  rw [DSubInstrument.branch_bind_unit, DSubInstrument.branch_bind_unit]
  simp only [callBasisPrep, callBasisMeasure, DSubInstrument.branch_bind_unit,
    DSubInstrument.branch_bind_bind_unit_ret, DSubInstrument.classical,
    DSubInstrument.branch_map_apply_univ, cast_eq, dite_eq_ite,
    DSubInstrument.branch_frame_apply,
    DSubInstrument.branch_ofKraus_apply, SubInstrument.branch_relabel, ite_true,
    Fintype.sum_unique, ← Finset.sum_filter, MatrixMap.amplify_sum, MatrixMap.amplify_comp,
    MatrixMap.amplify_conj, ← MatrixMap.conj_mul]
  apply LinearMap.ext
  intro ρ
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  have hR : ((single a () (1 : ℂ) ⊗ₖ (1 : Matrix B B ℂ)) *
      basisMatrix (Equiv.uniqueProd B Unit).symm) ⊗ₖ (1 : Matrix D D ℂ) =
      basisMatrix fun x : B × D ↦ ((a, x.1), x.2) := by
    ext ⟨⟨i, b⟩, d⟩ ⟨b', d'⟩
    simp only [kroneckerMap_apply, Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply,
      Fintype.sum_prod_type, basisMatrix_apply]
    split_ifs <;> simp_all
  have hL (o : spec.Out p) : (basisMatrix (Equiv.uniqueProd B Unit) ⊗ₖ (1 : Matrix D D ℂ)) *
      ((single () o (1 : ℂ) ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix D D ℂ)) =
      (basisMatrix fun x : B × D ↦ ((o, x.1), x.2))ᴴ := by
    ext ⟨b, d⟩ ⟨⟨i, b'⟩, d'⟩
    simp only [kroneckerMap_apply, Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply,
      Fintype.sum_prod_type, basisMatrix_apply, conjTranspose_apply]
    split_ifs <;>
      simp_all only [Finset.mem_univ, true_and, Prod.mk.injEq, not_and,
        and_imp, Finset.univ_unique, PUnit.default_eq_unit, Equiv.coe_uniqueProd, mul_ite,
        mul_one, mul_zero, ↓reduceIte, Finset.sum_ite_eq', Finset.sum_ite_irrel,
        Finset.sum_const, Finset.card_singleton, one_smul, smul_zero,
        star_zero, star_one, ite_eq_right_iff, one_ne_zero, imp_false, ite_self,
        not_true_eq_false]
    tauto
  simp only [← LinearMap.comp_apply, ← MatrixMap.conj_mul, hR]
  have factor (o : spec.Out p) :
      (basisMatrix (Equiv.uniqueProd B Unit) ⊗ₖ (1 : Matrix D D ℂ)) *
          ((single () o (1 : ℂ) ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix D D ℂ)) *
          basisMatrix ((e.prodCongr (Equiv.refl B)).prodCongr (Equiv.refl D)) *
          (basisMatrix fun x : B × D ↦ ((a, x.1), x.2)) =
        if o = e a then 1 else 0 := by
    let I (o : spec.Out p) := fun x : B × D ↦ ((o, x.1), x.2)
    have hprod :
        (basisMatrix ((e.prodCongr (Equiv.refl B)).prodCongr (Equiv.refl D))) *
          (basisMatrix fun x : B × D ↦ ((a, x.1), x.2)) = basisMatrix (I (e a)) := by
      rw [← basisMatrix_comp]
      rfl
    rw [hL, Matrix.mul_assoc, hprod]
    change (basisMatrix (I o))ᴴ * basisMatrix (I (e a)) = _
    have hs := conjTranspose_basisMatrix_mul_mul_basisMatrix (I o) (I (e a))
      (1 : Matrix ((spec.Out p × B) × D) _ ℂ)
    rw [Matrix.mul_one] at hs
    rw [hs]
    ext ⟨b, d⟩ ⟨b', d'⟩
    by_cases h' : o = e a <;>
      simp only [h', ite_true, ite_false, submatrix_apply, I, Matrix.one_apply,
        Matrix.zero_apply, Prod.mk.injEq, true_and, false_and]
  simp only [← Matrix.mul_assoc, factor]
  by_cases hc : read (e a) result = c
  · subst c
    rw [SubInstrument.branch_pure_self]
    simp
  · rw [SubInstrument.branch_pure_of_ne (Ne.symm hc), LinearMap.zero_apply]
    apply Finset.sum_eq_zero
    intro o ho
    have h' : o ≠ e a := fun h' => hc (h' ▸ (Finset.mem_filter.mp ho).2)
    rw [ite_eq_right h', MatrixMap.conj_zero, LinearMap.zero_apply]

/-- An oracle step that permutes basis states and returns a fixed result gives a deterministic
basis read if the permutation leaves private memory unchanged. -/
theorem run₂_callBasis_of_relabel {spec : QuantumOracleSpec} (R : QuantumRuntime spec)
    (p : spec.Port) (B : QReg) (a : spec.In p) (e : spec.In p ≃ spec.Out p)
    (result : spec.Result p)
    (h : R.step p = (SubInstrument.relabel (e.prodCongr (Equiv.refl R.D))).bind
      (fun _ => SubInstrument.pure result))
    {β : Type} (read : spec.Out p → spec.Result p → β) :
    R.run₂ .instruments (callBasis p B a read) = SubInstrument.pure (read (e a) result) := by
  classical
  rw [run₂_callBasis,
    R.queryStep_eq_relabel_bind_pure (A := QReg.of (spec.In p × B)) p B (Equiv.refl _) _ result h]
  have he : ((QuantumRuntime.queryEquivIn (Equiv.refl (spec.In p × B)) R.D).trans
        ((e.prodCongr (Equiv.refl R.D)).prodCongr (Equiv.refl B))).trans
        (QuantumRuntime.queryEquivOut (spec.Out p) R.D B) =
      (e.prodCongr (Equiv.refl B)).prodCongr (Equiv.refl R.D) := by
    ext x <;> rfl
  rw [he]
  simp only [SubInstrument.bind_pure, SubInstrument.bind_assoc, SubInstrument.pure_bind]
  exact framed_callBasis_relabel (spec := spec) p B R.D a e result read

end Quantum.QComp
