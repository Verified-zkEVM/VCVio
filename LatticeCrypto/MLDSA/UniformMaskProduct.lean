/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import LatticeCrypto.MLDSA.Primitives
public import LatticeCrypto.Ring.Sampling
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# ML-DSA mask products under a uniform matrix

For a fixed mask vector `y` with a unit component and a fixed vector `b`, the product
`A · y - b` is uniform when `A` is a uniform transform-domain matrix. Once the other
columns are fixed, the column at the unit component maps bijectively to the product.
This gives the LowBits gate probability for fixed `y` and `c · s₂` under an
unconditional uniform matrix draw. For a random mask independent of the matrix,
the upper bound on the gate failure adds the probability of a mask with no unit component.
-/

public section

open LatticeCrypto TransformOps OracleComp

namespace MLDSA

private def splitColumn {k l : ℕ} (j₀ : Fin l) :
    TqMatrix k l ≃ ({j : Fin l // j ≠ j₀} → Fin k → Tq) × (Fin k → Tq) where
  toFun A := (fun j i => (A.get i).get j, fun i => (A.get i).get j₀)
  invFun x := Vector.ofFn fun i => Vector.ofFn fun j =>
    if h : j = j₀ then x.2 i else x.1 ⟨j, h⟩ i
  left_inv A := by
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_ofFn]
    apply Vector.ext
    intro j hj
    simp only [Vector.getElem_ofFn]
    by_cases h : (⟨j, hj⟩ : Fin l) = j₀
    · simp only [← h, dite_true, Vector.get_eq_getElem]
    · simp only [dite_eq_right h, Vector.get_eq_getElem]
  right_inv := by
    rintro ⟨rest, col⟩
    apply Prod.ext
    · funext j i
      simp only [Vector.get_ofFn, dite_eq_right j.property]
    · funext i
      simp only [Vector.get_ofFn, eq_self, dite_true]

private lemma splitColumn_symm_get {k l : ℕ} (j₀ : Fin l)
    (x : ({j : Fin l // j ≠ j₀} → Fin k → Tq) × (Fin k → Tq)) (i : Fin k) (j : Fin l) :
    (((splitColumn j₀).symm x).get i).get j =
      if h : j = j₀ then x.2 i else x.1 ⟨j, h⟩ i := by
  simp only [splitColumn, Equiv.coe_fn_symm_mk, Vector.get_ofFn]

private lemma coeffMatVecMul_sub_splitColumn_bijective {k l : ℕ} (ops : NTTRingOps)
    [laws : NTTRingLaws ops] (y : RqVec l) (b : RqVec k)
    (j₀ : Fin l) (hy : IsUnit (y.get j₀)) (rest : {j : Fin l // j ≠ j₀} → Fin k → Tq) :
    Function.Bijective (fun col : Fin k → Tq =>
      ops.coeffMatVecMul ((splitColumn j₀).symm (rest, col)) y - b) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, Fintype.card_congr ?_⟩
  swap
  · let e : Tq ≃ Rq := ⟨ops.fromHat, ops.toHat, laws.toHat_fromHat, laws.fromHat_toHat⟩
    exact (Equiv.piCongrRight (fun _ => e)).trans (arrayVectorEquivFin _ _).symm
  intro col col' h
  funext i
  have hi := congrArg (fun v : RqVec k => v.get i) h
  change ((ops.coeffMatVecMul ((splitColumn j₀).symm (rest, col)) y) - b).get i =
    ((ops.coeffMatVecMul ((splitColumn j₀).symm (rest, col')) y) - b).get i at hi
  simp only [Vector.get_eq_getElem, Vector.getElem_sub] at hi
  have hprod := sub_left_injective hi
  change (ops.coeffMatVecMul ((splitColumn j₀).symm (rest, col)) y).get i =
    (ops.coeffMatVecMul ((splitColumn j₀).symm (rest, col')) y).get i at hprod
  rw [coeffMatVecMul_get, coeffMatVecMul_get] at hprod
  have hsum := (Function.LeftInverse.injective laws.toHat_fromHat) hprod
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hsum
  have hrest :
      ∑ j ∈ Finset.univ.erase j₀, ops.mulHat
          ((((splitColumn j₀).symm (rest, col)).get i).get j) (ops.toHat (y.get j)) =
        ∑ j ∈ Finset.univ.erase j₀, ops.mulHat
          ((((splitColumn j₀).symm (rest, col')).get i).get j) (ops.toHat (y.get j)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [splitColumn_symm_get, dite_eq_right (Finset.ne_of_mem_erase hj)]
  rw [hrest] at hsum
  have hmul (x : Tq) : ops.mulHat x (ops.toHat (y.get j₀)) =
      ops.toHat (ops.fromHat x * y.get j₀) := by
    rw [laws.toHat_mul, laws.toHat_fromHat]
  have hunit := add_right_cancel hsum
  simp only [splitColumn_symm_get, eq_self, dite_true] at hunit
  rw [hmul, hmul] at hunit
  exact (Function.LeftInverse.injective laws.toHat_fromHat)
    (hy.isRegular.right ((Function.LeftInverse.injective laws.fromHat_toHat) hunit))

/-- Multiplying a uniform matrix by a fixed vector with a unit component gives a uniform
coefficient-domain vector. Subtracting a fixed vector `b` preserves this distribution. -/
theorem uniformMatrix_coeffMatVecMul_sub_evalDistEq {k l : ℕ} (ops : NTTRingOps)
    [NTTRingLaws ops] (y : RqVec l) (b : RqVec k) (j₀ : Fin l) (hy : IsUnit (y.get j₀)) :
    (fun A => ops.coeffMatVecMul A y - b) <$> ($ᵗ (TqMatrix k l)) =ᵈ ($ᵗ (RqVec k)) := by
  let F : TqMatrix k l → RqVec k := fun A => ops.coeffMatVecMul A y - b
  have hsplit := SampleableType.evalDistEq_uniformSample_pair_of_bijective
    (f := fun rest col => (splitColumn j₀).symm (rest, col))
    (splitColumn (k := k) j₀).symm.bijective
  refine ((hsplit.map F).symm.trans ?_)
  simp only [map_bind, map_pure]
  refine (EvalDistEq.bind_right _ (fun rest => ?_)).trans (EvalDistEq.bind_const _ _)
  have h := SampleableType.map_uniformSample_evalDistEq_of_bijective
    (coeffMatVecMul_sub_splitColumn_bijective ops y b j₀ hy rest)
  simpa only [bind_pure_comp, Function.comp_def, F] using h

/-- Under a uniform matrix draw, the LowBits gate for any fixed mask with a unit component and
fixed subtraction vector has the same probability as the gate on a uniform coefficient vector. -/
theorem prEvent_uniformMatrix_lowBits_eq {p : Params} (prims : Primitives p) (ops : NTTRingOps)
    [NTTRingLaws ops] (y : RqVec p.l) (b : RqVec p.k) (j₀ : Fin p.l) (hy : IsUnit (y.get j₀)) :
    Pr{let A ← $ᵗ (TqMatrix p.k p.l)}[
      polyVecNorm (prims.lowBitsVec (ops.coeffMatVecMul A y - b)) < p.gamma2 - p.beta] =
    Pr{let w ← $ᵗ (RqVec p.k)}[polyVecNorm (prims.lowBitsVec w) < p.gamma2 - p.beta] := by
  simpa only [prEvent_map] using
    (uniformMatrix_coeffMatVecMul_sub_evalDistEq ops y b j₀ hy).prEvent_eq
      (fun w => polyVecNorm (prims.lowBitsVec w) < p.gamma2 - p.beta)

/-- For a mask drawn independently of the uniform matrix, the LowBits failure probability is
at most its failure probability on a uniform coefficient vector plus the probability that the
mask has no unit component. The mask sampler may be `sampleMaskVec` or any other `ProbComp`. -/
theorem prEvent_uniformMatrix_lowBits_failure_le {p : Params} (prims : Primitives p)
    (ops : NTTRingOps) [NTTRingLaws ops] (ys : ProbComp (RqVec p.l)) (b : RqVec p.k) :
    Pr{let y ← ys; let A ← $ᵗ (TqMatrix p.k p.l)}[
      p.gamma2 - p.beta ≤ polyVecNorm (prims.lowBitsVec (ops.coeffMatVecMul A y - b))] ≤
    Pr{let w ← $ᵗ (RqVec p.k)}[p.gamma2 - p.beta ≤ polyVecNorm (prims.lowBitsVec w)] +
      Pr{let y ← ys}[¬ ∃ j, IsUnit (y.get j)] := by
  classical
  let fails : RqVec p.k → Prop := fun w => p.gamma2 - p.beta ≤ polyVecNorm (prims.lowBitsVec w)
  have h := prEvent_bind_le_prEvent_add ys
    (fun y => (fun A => ops.coeffMatVecMul A y - b) <$> ($ᵗ (TqMatrix p.k p.l)))
    (fun y => ¬ ∃ j, IsUnit (y.get j)) fails (ε := Pr{let w ← $ᵗ (RqVec p.k)}[fails w])
    (fun y hy => by
      obtain ⟨j, hj⟩ := not_not.mp hy
      exact ((uniformMatrix_coeffMatVecMul_sub_evalDistEq ops y b j hj).prEvent_eq fails).le)
  rw [add_comm]
  simpa only [fails, prEvent_norm] using h

end MLDSA
