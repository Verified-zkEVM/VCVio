/-
Copyright (c) 2026 Moe Tabei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moe Tabei
-/

module
public import LatticeCrypto.MLDSA.BoxSampling
public import LatticeCrypto.MLDSA.UniformMatrix
public import LatticeCrypto.MLDSA.UniformMaskProduct

/-!
# Units among the components of an ML-DSA mask

The mask `y ← sampleMaskVec ℓ γ₁` has coefficients drawn independently and uniformly from
`[-γ₁ + 1, γ₁]`. At the FIPS 204 NTT, a component of `y` is a unit of `R_q` when none of its
256 evaluations `y_j(ζ^(2·brv(i)+1))` is zero. Each evaluation is the constant coefficient plus
a term that does not depend on it, so for fixed other coefficients at most one constant
coefficient makes it zero. When `2γ₁ < q` the `2γ₁` values of the box are distinct modulo `q`,
so one evaluation is zero with probability at most `1/(2γ₁)`, and a component is a non-unit with
probability at most `256/(2γ₁)`.

`prEvent_sampleMaskVec_not_exists_isUnit_le` bounds the probability that no component is a unit
by `(256/(2γ₁))^ℓ`. `prEvent_uniformMatrix_sampleMaskVec_lowBits_failure_le` puts this bound in
place of the extra term of `prEvent_uniformMatrix_lowBits_failure_le` for the mask that the
identification scheme samples. At the FIPS 204 parameter sets the bound is `2^-40` (ML-DSA-44),
`2^-60` (ML-DSA-65) and `2^-84` (ML-DSA-87).

The results concern one LowBits estimate under a uniform matrix drawn independently of the mask.
They do not bound the hint-weight gate.
-/

public section

open OracleComp OracleSpec ENNReal
open LatticeCrypto

namespace MLDSA

/-- One component of a decoded raw sample, as a function of its raw values. -/
private def decodeComp (c : ℕ) {w : ℕ} (φ : Fin ringDegree → Fin w) : Rq :=
  Poly.ofPi fun i => boxDecodeCoeff c (φ i)

private lemma coeff_decodeComp (c : ℕ) {w : ℕ} (φ : Fin ringDegree → Fin w) (i : Fin ringDegree) :
    polyBackend.coeff (decodeComp c φ) i = boxDecodeCoeff c (φ i) :=
  Poly.get_ofPi _ i

/-- Coordinate `t` of the concrete NTT is `∑ fᵢ x^i` at the point `x = nttPoint t`. -/
private lemma ntt_coeff_eq_sum (f : Rq) (t : Fin ringDegree) :
    polyBackend.coeff (Concrete.ntt f).coeffs t =
      ∑ i : Fin ringDegree, polyBackend.coeff f i * Concrete.nttPoint t ^ (i : ℕ) := by
  rw [Concrete.ntt_coeff_eq_eval, PolyBackend.toPolynomial, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial]
  rfl

/-- A non-unit of `R_q` has a zero coordinate under the concrete NTT. -/
private lemma exists_ntt_coeff_eq_zero_of_not_isUnit {f : Rq} (h : ¬ IsUnit f) :
    ∃ t, polyBackend.coeff (Concrete.ntt f).coeffs t = 0 := by
  by_contra hne
  have := Concrete.isUnit_invNTT_of_coeff_ne_zero (Concrete.ntt f) fun i hi => hne ⟨i, hi⟩
  rw [Concrete.invNTT_ntt] at this
  exact h this

private def idx0 : Fin ringDegree := ⟨0, by norm_num [ringDegree]⟩

/-- Fix a coordinate `t`. Replacing the constant raw value by `v` injects the pairs `(φ, v)` with
coordinate `t` of `decodeComp c φ` zero into all raw values: the zero coordinate determines the
constant coefficient from the others. -/
private lemma natCard_coord_eq_zero_mul_le {c : ℕ} (hq : 2 * c < modulus) (t : Fin ringDegree) :
    Nat.card {φ : Fin ringDegree → Fin (2 * c) //
        polyBackend.coeff (Concrete.ntt (decodeComp c φ)).coeffs t = 0} * (2 * c) ≤
      (2 * c) ^ ringDegree := by
  classical
  let g : {φ : Fin ringDegree → Fin (2 * c) //
      polyBackend.coeff (Concrete.ntt (decodeComp c φ)).coeffs t = 0} × Fin (2 * c) →
      (Fin ringDegree → Fin (2 * c)) := fun x => Function.update x.1.val idx0 x.2
  have hg : Function.Injective g := by
    rintro ⟨⟨φ, hφ⟩, v⟩ ⟨⟨φ', hφ'⟩, v'⟩ h
    have hv : v = v' := by simpa only [g, Function.update_self] using congrFun h idx0
    have hoff : ∀ i, i ≠ idx0 → φ i = φ' i := fun i hi => by
      simpa only [g, Function.update_of_ne hi] using congrFun h i
    rw [ntt_coeff_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ idx0)] at hφ hφ'
    have hrest : (∑ i ∈ Finset.univ.erase idx0,
        polyBackend.coeff (decodeComp c φ) i * Concrete.nttPoint t ^ (i : ℕ)) =
        ∑ i ∈ Finset.univ.erase idx0,
          polyBackend.coeff (decodeComp c φ') i * Concrete.nttPoint t ^ (i : ℕ) :=
      Finset.sum_congr rfl fun i hi => by
        rw [coeff_decodeComp, coeff_decodeComp, hoff i (Finset.ne_of_mem_erase hi)]
    have hc0 : boxDecodeCoeff c (φ idx0) = boxDecodeCoeff c (φ' idx0) := by
      have h0 := hφ.trans hφ'.symm
      rw [hrest] at h0
      simpa only [coeff_decodeComp, idx0, pow_zero, mul_one] using add_right_cancel h0
    have hφ0 : φ idx0 = φ' idx0 := by
      have := congrArg centeredRepr hc0
      rw [centeredRepr_boxDecodeCoeff hq (by omega), centeredRepr_boxDecodeCoeff hq (by omega)]
        at this
      exact Fin.ext (by omega)
    have hφφ : φ = φ' := funext fun i => by
      by_cases hi : i = idx0
      · subst hi; exact hφ0
      · exact hoff i hi
    subst hφφ hv
    rfl
  have := Nat.card_le_card_of_injective g hg
  rwa [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_fin] at this

/-- At most a `256/(2c)` share of the raw values decodes to a component with a zero NTT
coordinate. -/
private lemma natCard_exists_coord_eq_zero_mul_le {c : ℕ} (hq : 2 * c < modulus) :
    Nat.card {φ : Fin ringDegree → Fin (2 * c) //
        ∃ t, polyBackend.coeff (Concrete.ntt (decodeComp c φ)).coeffs t = 0} * (2 * c) ≤
      ringDegree * (2 * c) ^ ringDegree := by
  let g : {φ : Fin ringDegree → Fin (2 * c) //
      ∃ t, polyBackend.coeff (Concrete.ntt (decodeComp c φ)).coeffs t = 0} →
      Σ t : Fin ringDegree, {φ : Fin ringDegree → Fin (2 * c) //
        polyBackend.coeff (Concrete.ntt (decodeComp c φ)).coeffs t = 0} :=
    fun x => ⟨x.property.choose, x.val, x.property.choose_spec⟩
  have hg : Function.Injective g := fun x y hxy =>
    Subtype.ext (congrArg (fun s => s.2.val) hxy)
  calc _ ≤ (∑ t : Fin ringDegree, Nat.card {φ : Fin ringDegree → Fin (2 * c) //
          polyBackend.coeff (Concrete.ntt (decodeComp c φ)).coeffs t = 0}) * (2 * c) :=
        Nat.mul_le_mul_right _ ((Nat.card_le_card_of_injective g hg).trans_eq Nat.card_sigma)
    _ ≤ ∑ _t : Fin ringDegree, (2 * c) ^ ringDegree := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun t _ => natCard_coord_eq_zero_mul_le hq t
    _ = ringDegree * (2 * c) ^ ringDegree := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Take the mask `y ← sampleMaskVec ℓ γ₁` with `2γ₁ < q`. The probability that no component of
`y` is a unit of `R_q` is at most `(256/(2γ₁))^ℓ`. -/
theorem prEvent_sampleMaskVec_not_exists_isUnit_le (l : ℕ) {gamma1 : ℕ} [NeZero gamma1]
    (hq : 2 * gamma1 < modulus) :
    Pr{let y ← sampleMaskVec l gamma1}[¬ ∃ j, IsUnit (y.get j)] ≤
      ((ringDegree : ℝ≥0∞) / (2 * gamma1 : ℕ)) ^ l := by
  classical
  rw [sampleMaskVec, sampleBoxVec, prEvent_map, SampleableType.prEvent_uniformSample,
    card_boxSample]
  let Z := {φ : Fin ringDegree → Fin (2 * gamma1) //
    ∃ t, polyBackend.coeff (Concrete.ntt (decodeComp gamma1 φ)).coeffs t = 0}
  let S := Finset.univ.filter fun a : BoxSample l (2 * gamma1) =>
    ¬ ∃ j, IsUnit ((boxDecode gamma1 a).get j)
  have hcomp : ∀ (a : BoxSample l (2 * gamma1)) (j : Fin l),
      (boxDecode gamma1 a).get j = decodeComp gamma1 (a.get j).get := fun a j =>
    Poly.ext_get_eq fun i => by rw [boxDecode_get]; exact (coeff_decodeComp _ _ i).symm
  let g : S → (Fin l → Z) := fun a j =>
    ⟨(a.val.get j).get, exists_ntt_coeff_eq_zero_of_not_isUnit fun hu =>
      (Finset.mem_filter.mp a.property).2 ⟨j, hcomp a.val j ▸ hu⟩⟩
  have hg : Function.Injective g := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    apply Subtype.ext
    refine Vector.ext fun j hj => Vector.ext fun i hi => ?_
    have := congrArg (fun F : Fin l → Z => (F ⟨j, hj⟩).val ⟨i, hi⟩) hab
    simpa only [g, Vector.get_eq_getElem] using this
  have hS : S.card ≤ Nat.card Z ^ l := by
    have := Nat.card_le_card_of_injective g hg
    rwa [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_coe] at this
  have hZ := natCard_exists_coord_eq_zero_mul_le hq
  have hrhs : ((ringDegree : ℝ≥0∞) / (2 * gamma1 : ℕ)) ^ l =
      ((ringDegree ^ l : ℕ) : ℝ≥0∞) / (((2 * gamma1) ^ l : ℕ) : ℝ≥0∞) := by
    rw [Nat.cast_pow, Nat.cast_pow, div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
  rw [hrhs]
  refine ENNReal.div_le_div_of_mul_le (pow_pos (by have := NeZero.pos gamma1; omega) _) ?_
  calc S.card * (2 * gamma1) ^ l ≤ Nat.card Z ^ l * (2 * gamma1) ^ l :=
        Nat.mul_le_mul_right _ hS
    _ = (Nat.card Z * (2 * gamma1)) ^ l := (mul_pow _ _ _).symm
    _ ≤ (ringDegree * (2 * gamma1) ^ ringDegree) ^ l := Nat.pow_le_pow_left hZ _
    _ = ringDegree ^ l * (2 * gamma1) ^ (ringDegree * l) := by rw [mul_pow, ← pow_mul]

/-- For the mask `y ← sampleMaskVec ℓ γ₁` and a uniform matrix drawn independently of it, the
LowBits failure probability is at most its failure probability on a uniform vector plus
`(256/(2γ₁))^ℓ`. -/
theorem prEvent_uniformMatrix_sampleMaskVec_lowBits_failure_le {p : Params} (prims : Primitives p)
    (ops : NTTRingOps) [NTTRingLaws ops] [NeZero p.gamma1] (hq : 2 * p.gamma1 < modulus)
    (b : RqVec p.k) :
    Pr{let y ← sampleMaskVec p.l p.gamma1; let A ← $ᵗ (TqMatrix p.k p.l)}[
      p.gamma2 - p.beta ≤ polyVecNorm (prims.lowBitsVec (ops.coeffMatVecMul A y - b))] ≤
    Pr{let w ← $ᵗ (RqVec p.k)}[p.gamma2 - p.beta ≤ polyVecNorm (prims.lowBitsVec w)] +
      ((ringDegree : ℝ≥0∞) / (2 * p.gamma1 : ℕ)) ^ p.l :=
  (prEvent_uniformMatrix_lowBits_failure_le prims ops _ b).trans
    (add_le_add le_rfl (prEvent_sampleMaskVec_not_exists_isUnit_le p.l hq))

/-! ### The FIPS 204 parameter sets -/

private lemma two_pow_div_two_pow_mul_pow (m l : ℕ) :
    ((2 : ℝ≥0∞) ^ 8 / (2 ^ 8 * 2 ^ m)) ^ l = ((2 : ℝ≥0∞) ^ (m * l))⁻¹ := by
  rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (by simp) (by simp), mul_comm (2 ^ 8)⁻¹,
    mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one, ← ENNReal.inv_pow, ← pow_mul]

private lemma ringDegree_eq_two_pow : (ringDegree : ℝ≥0∞) = 2 ^ 8 := by
  norm_num [ringDegree]

/-- At ML-DSA-44, `256/(2γ₁) = 2^-10` and `ℓ = 4`, so the bound is `2^-40`. -/
theorem maskNoUnit_mldsa44_eq :
    ((ringDegree : ℝ≥0∞) / (2 * mldsa44.gamma1 : ℕ)) ^ mldsa44.l = ((2 : ℝ≥0∞) ^ 40)⁻¹ := by
  have h : ((2 * mldsa44.gamma1 : ℕ) : ℝ≥0∞) = 2 ^ 8 * 2 ^ 10 := by
    norm_num [mldsa44, ParameterSet.params]
  rw [ringDegree_eq_two_pow, h, two_pow_div_two_pow_mul_pow]
  rfl

/-- At ML-DSA-65, `256/(2γ₁) = 2^-12` and `ℓ = 5`, so the bound is `2^-60`. -/
theorem maskNoUnit_mldsa65_eq :
    ((ringDegree : ℝ≥0∞) / (2 * mldsa65.gamma1 : ℕ)) ^ mldsa65.l = ((2 : ℝ≥0∞) ^ 60)⁻¹ := by
  have h : ((2 * mldsa65.gamma1 : ℕ) : ℝ≥0∞) = 2 ^ 8 * 2 ^ 12 := by
    norm_num [mldsa65, ParameterSet.params]
  rw [ringDegree_eq_two_pow, h, two_pow_div_two_pow_mul_pow]
  rfl

/-- At ML-DSA-87, `256/(2γ₁) = 2^-12` and `ℓ = 7`, so the bound is `2^-84`. -/
theorem maskNoUnit_mldsa87_eq :
    ((ringDegree : ℝ≥0∞) / (2 * mldsa87.gamma1 : ℕ)) ^ mldsa87.l = ((2 : ℝ≥0∞) ^ 84)⁻¹ := by
  have h : ((2 * mldsa87.gamma1 : ℕ) : ℝ≥0∞) = 2 ^ 8 * 2 ^ 12 := by
    norm_num [mldsa87, ParameterSet.params]
  rw [ringDegree_eq_two_pow, h, two_pow_div_two_pow_mul_pow]
  rfl

end MLDSA
