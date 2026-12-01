/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module
import all LatticeCrypto.MLDSA.Concrete.NTT
public import LatticeCrypto.MLDSA.Concrete.NTT
public import LatticeCrypto.Ring.Sampling
public import VCVio.OracleComp.Constructions.SampleableType.Measure
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-!
# Units among the entries of a uniform ML-DSA matrix

The `ExpandA` random-oracle model answers each seed with a uniform matrix `Â` over `T_q`. Take the
FIPS 204 NTT `concreteNTTRingOps`. This file bounds the probability that no entry of `Â` has an
inverse transform that is a unit of `R_q`.

- `modulus_prime`: `q = 8380417` is prime.
- `Concrete.isUnit_invNTT_of_coeff_ne_zero`: if every NTT coordinate of `fHat` is nonzero, then
  `invNTT fHat` is a unit of `R_q`. The coordinatewise inverse of `fHat` gives the inverse.
- `prEvent_uniformSample_not_exists_isUnit_le` and its `ENNReal.ofReal` form: take a uniform
  `k × l` matrix. The probability that no entry has a unit inverse transform is at most
  `(256/q)^(k·l)`. An entry fails only if one of its 256 coordinates is zero.
- `noUnitEntry_mldsa44_lt` and its ML-DSA-65 and ML-DSA-87 versions: this bound is below `2^-239`
  at ML-DSA-44, `2^-449` at ML-DSA-65 and `2^-839` at ML-DSA-87.

These results concern a uniform matrix. They do not bound the probability for the deterministic
`ExpandA` of FIPS 204, nor for any key generator.
-/

public section

open OracleComp OracleSpec ENNReal
open LatticeCrypto

namespace MLDSA

/-- The ML-DSA modulus `q = 8380417` is prime. -/
theorem modulus_prime : Nat.Prime modulus := by
  norm_num [modulus]

namespace Concrete

/-- If every NTT coordinate of `fHat` is nonzero, then `invNTT fHat` is a unit of `R_q`. Let `gHat`
be the coordinatewise inverse of `fHat`. Every coordinate of `multiplyNTTs fHat gHat` is `1`, so
`invNTT fHat * invNTT gHat` acts as the identity under `ntt`. -/
theorem isUnit_invNTT_of_coeff_ne_zero (fHat : Tq)
    (h : ∀ i, polyBackend.coeff fHat.coeffs i ≠ 0) : IsUnit (invNTT fHat) := by
  have : Fact (Nat.Prime modulus) := ⟨modulus_prime⟩
  let gHat : Tq := ⟨polyBackend.build fun i => (polyBackend.coeff fHat.coeffs i)⁻¹⟩
  let oHat : Tq := ⟨polyBackend.build fun _ => 1⟩
  have hfg : multiplyNTTs fHat gHat = oHat := by
    apply LatticeCrypto.TransformPoly.ext
    refine LatticeCrypto.PolyBackend.ext_coeff (backend := polyBackend) fun i => ?_
    rw [coeff_multiplyNTTs]
    simp only [gHat, oHat, PolyBackend.coeff_build_apply]
    exact mul_inv_cancel₀ (h i)
  have hone : ∀ xHat : Tq, multiplyNTTs oHat xHat = xHat := fun xHat => by
    apply LatticeCrypto.TransformPoly.ext
    refine LatticeCrypto.PolyBackend.ext_coeff (backend := polyBackend) fun i => ?_
    rw [coeff_multiplyNTTs]
    simp only [oHat, PolyBackend.coeff_build_apply, one_mul]
  have hmul : ∀ f g : Rq, ntt (f * g) = multiplyNTTs (ntt f) (ntt g) :=
    concreteNTTRingLaws.toHat_mul
  have hu : ntt (invNTT fHat * invNTT gHat) = oHat := by
    rw [hmul, ntt_invNTT, ntt_invNTT, hfg]
  have h1 : invNTT fHat * invNTT gHat * 1 = 1 := by
    have h2 : ntt (invNTT fHat * invNTT gHat * 1) = ntt 1 := by
      rw [hmul, hu, hone]
    simpa only [invNTT_ntt] using congrArg invNTT h2
  have hone' : ∀ u : Rq, u * 1 = 1 → u = 1 := fun u hu1 => by
    rw [← hu1]
    exact (mul_one u).symm
  have hunit : ∀ u v : Rq, u * v = 1 → IsUnit u := fun u v huv => IsUnit.of_mul_eq_one v huv
  exact hunit _ _ (hone' _ h1)

end Concrete

/-- At most a `256/q` share of `T_q` has a zero NTT coordinate. Fix a coordinate `t`. Setting it to
`c` injects the pairs `(fHat, c)` with coordinate `t` of `fHat` zero into `T_q`. -/
private lemma natCard_exists_coeff_eq_zero_mul_le :
    Nat.card {fHat : Tq // ∃ t, polyBackend.coeff fHat.coeffs t = 0} * modulus ≤
      ringDegree * Nat.card Tq := by
  have hcoord : ∀ t : Fin ringDegree,
      Nat.card {fHat : Tq // polyBackend.coeff fHat.coeffs t = 0} * modulus ≤ Nat.card Tq :=
    fun t => by
      let g : {fHat : Tq // polyBackend.coeff fHat.coeffs t = 0} × Coeff → Tq := fun x =>
        ⟨polyBackend.build (Function.update (polyBackend.coeff x.1.1.coeffs) t x.2)⟩
      have hg : Function.Injective g := by
        rintro ⟨⟨f, hf⟩, c⟩ ⟨⟨f', hf'⟩, c'⟩ hx
        have hx' : ∀ j, Function.update (polyBackend.coeff f.coeffs) t c j =
            Function.update (polyBackend.coeff f'.coeffs) t c' j := fun j => by
          have := congrArg (fun e : Tq => polyBackend.coeff e.coeffs j) hx
          simpa only [g, PolyBackend.coeff_build_apply] using this
        have hc : c = c' := by simpa only [Function.update_self] using hx' t
        have hff : f = f' := by
          apply TransformPoly.ext
          refine PolyBackend.ext_coeff (backend := polyBackend) fun j => ?_
          by_cases hj : j = t
          · subst hj
            rw [hf, hf']
          · simpa only [Function.update_of_ne hj] using hx' j
        subst hff hc
        rfl
      have := Nat.card_le_card_of_injective g hg
      rwa [Nat.card_prod, Nat.card_zmod] at this
  let g : {fHat : Tq // ∃ t, polyBackend.coeff fHat.coeffs t = 0} →
      Σ t : Fin ringDegree, {fHat : Tq // polyBackend.coeff fHat.coeffs t = 0} :=
    fun x => ⟨x.2.choose, x.1, x.2.choose_spec⟩
  have hg : Function.Injective g := fun x y hxy =>
    Subtype.ext (congrArg (fun s => s.2.1) hxy)
  calc Nat.card {fHat : Tq // ∃ t, polyBackend.coeff fHat.coeffs t = 0} * modulus
      ≤ (∑ t : Fin ringDegree,
          Nat.card {fHat : Tq // polyBackend.coeff fHat.coeffs t = 0}) * modulus :=
        Nat.mul_le_mul_right _ ((Nat.card_le_card_of_injective g hg).trans_eq Nat.card_sigma)
    _ ≤ ∑ _t : Fin ringDegree, Nat.card Tq := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun t _ => hcoord t
    _ = ringDegree * Nat.card Tq := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- A `Vector` of length `n` over `α` has `Nat.card α ^ n` elements. -/
private lemma natCard_vector (α : Type) (n : ℕ) : Nat.card (Vector α n) = Nat.card α ^ n := by
  rw [Nat.card_congr (arrayVectorEquivFin α n), Nat.card_fun, Nat.card_fin]

/-- A ratio of counts is at most another when the cross products compare. -/
private lemma natCast_div_le_natCast_div {s t n x : ℕ} (ht : t ≠ 0) (hx : x ≠ 0)
    (h : s * x ≤ t * n) : (s : ℝ≥0∞) / t ≤ (n : ℝ≥0∞) / x := by
  have hx0 : (x : ℝ≥0∞) ≠ 0 := by exact_mod_cast hx
  have ht0 : (t : ℝ≥0∞) ≠ 0 := by exact_mod_cast ht
  rw [← ENNReal.mul_div_mul_right (s : ℝ≥0∞) t hx0 (ENNReal.natCast_ne_top x),
    ← ENNReal.mul_div_mul_left (n : ℝ≥0∞) x ht0 (ENNReal.natCast_ne_top t)]
  gcongr ?_ / _
  exact_mod_cast h

/-- Take a uniform `k × l` matrix over `T_q`. The probability that no entry has an inverse
transform that is a unit of `R_q` is at most `(256/q)^(k·l)`. The entries are independent and
uniform. An entry fails only if one of its 256 coordinates is zero
(`Concrete.isUnit_invNTT_of_coeff_ne_zero`), which has probability at most `256/q`. -/
theorem prEvent_uniformSample_not_exists_isUnit_le (k l : ℕ) :
    Pr{let A ← $ᵗ (TqMatrix k l)}[¬ ∃ i j,
        IsUnit (Concrete.concreteNTTRingOps.fromHat ((A.get i).get j))] ≤
      ((ringDegree : ℝ≥0∞) / modulus) ^ (k * l) := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  let Z := {fHat : Tq // ∃ t, polyBackend.coeff fHat.coeffs t = 0}
  have hbad : ∀ fHat : Tq, ¬ IsUnit (Concrete.concreteNTTRingOps.fromHat fHat) →
      ∃ t, polyBackend.coeff fHat.coeffs t = 0 := fun fHat hf => by
    by_contra hne
    exact hf (Concrete.isUnit_invNTT_of_coeff_ne_zero fHat fun i hi => hne ⟨i, hi⟩)
  let S := Finset.univ.filter fun A : TqMatrix k l =>
    ¬ ∃ i j, IsUnit (Concrete.concreteNTTRingOps.fromHat ((A.get i).get j))
  let g : S → (Fin k → Fin l → Z) := fun A i j =>
    ⟨(A.1.get i).get j, hbad _ fun hu => (Finset.mem_filter.mp A.2).2 ⟨i, j, hu⟩⟩
  have hg : Function.Injective g := by
    rintro ⟨A, hA⟩ ⟨B, hB⟩ hAB
    apply Subtype.ext
    apply (arrayVectorEquivFin _ k).injective
    funext i
    apply (arrayVectorEquivFin _ l).injective
    funext j
    exact congrArg Subtype.val (congrFun (congrFun hAB i) j)
  have hS : S.card ≤ (Nat.card Z ^ l) ^ k := by
    have := Nat.card_le_card_of_injective g hg
    rwa [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.card_eq_fintype_card,
      Fintype.card_coe] at this
  have hZ := natCard_exists_coeff_eq_zero_mul_le
  have hT : Nat.card Tq ≠ 0 := Nat.card_ne_zero.mpr ⟨⟨0⟩, inferInstance⟩
  have hq : modulus ≠ 0 := by norm_num [modulus]
  have hM : Fintype.card (TqMatrix k l) = (Nat.card Tq ^ l) ^ k := by
    rw [← Nat.card_eq_fintype_card, natCard_vector, natCard_vector]
  rw [hM]
  have hrhs : ((ringDegree : ℝ≥0∞) / modulus) ^ (k * l) =
      ((ringDegree ^ (k * l) : ℕ) : ℝ≥0∞) / ((modulus ^ (k * l) : ℕ) : ℝ≥0∞) := by
    rw [Nat.cast_pow, Nat.cast_pow, div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
  rw [hrhs]
  refine natCast_div_le_natCast_div (pow_ne_zero _ (pow_ne_zero _ hT)) (pow_ne_zero _ hq) ?_
  calc S.card * modulus ^ (k * l) ≤ (Nat.card Z ^ l) ^ k * modulus ^ (k * l) :=
        Nat.mul_le_mul_right _ hS
    _ = (Nat.card Z * modulus) ^ (k * l) := by
        rw [← pow_mul, mul_pow, mul_comm l k]
    _ ≤ (ringDegree * Nat.card Tq) ^ (k * l) := Nat.pow_le_pow_left hZ _
    _ = (Nat.card Tq ^ l) ^ k * ringDegree ^ (k * l) := by
        rw [← pow_mul, mul_pow, mul_comm l k, mul_comm]

/-- `prEvent_uniformSample_not_exists_isUnit_le` with the bound written as `ENNReal.ofReal δ` for
the real number `δ = (256/q)^(k·l)`. -/
theorem prEvent_uniformSample_not_exists_isUnit_le_ofReal (k l : ℕ) :
    Pr{let A ← $ᵗ (TqMatrix k l)}[¬ ∃ i j,
        IsUnit (Concrete.concreteNTTRingOps.fromHat ((A.get i).get j))] ≤
      ENNReal.ofReal (((ringDegree : ℝ) / modulus) ^ (k * l)) := by
  have hq : (0 : ℝ) < modulus := by norm_num [modulus]
  refine (prEvent_uniformSample_not_exists_isUnit_le k l).trans_eq ?_
  rw [ENNReal.ofReal_pow (div_nonneg (Nat.cast_nonneg _) hq.le), ENNReal.ofReal_div_of_pos hq,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-! ### The FIPS 204 parameter sets -/

private lemma modulus_pos_real : (0 : ℝ) < modulus := Nat.cast_pos.mpr (by norm_num [modulus])

/-- At ML-DSA-44, `k·l = 16`, so `δ = (256/q)^16 < 2^-239`. -/
theorem noUnitEntry_mldsa44_lt :
    ((ringDegree : ℝ) / modulus) ^ (mldsa44.k * mldsa44.l) < ((2 : ℝ) ^ 239)⁻¹ := by
  have hkl : mldsa44.k * mldsa44.l = 16 := by decide +kernel
  have h : ringDegree ^ 16 * 2 ^ 239 < modulus ^ 16 := by decide +kernel
  have h' : ((ringDegree ^ 16 * 2 ^ 239 : ℕ) : ℝ) < ((modulus ^ 16 : ℕ) : ℝ) := Nat.cast_lt.mpr h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h'
  rw [hkl, div_pow, div_lt_iff₀ (pow_pos modulus_pos_real _), ← div_eq_inv_mul,
    lt_div_iff₀ (by positivity)]
  exact h'

/-- At ML-DSA-65, `k·l = 30`, so `δ = (256/q)^30 < 2^-449`. -/
theorem noUnitEntry_mldsa65_lt :
    ((ringDegree : ℝ) / modulus) ^ (mldsa65.k * mldsa65.l) < ((2 : ℝ) ^ 449)⁻¹ := by
  have hkl : mldsa65.k * mldsa65.l = 30 := by decide +kernel
  have h : ringDegree ^ 30 * 2 ^ 449 < modulus ^ 30 := by decide +kernel
  have h' : ((ringDegree ^ 30 * 2 ^ 449 : ℕ) : ℝ) < ((modulus ^ 30 : ℕ) : ℝ) := Nat.cast_lt.mpr h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h'
  rw [hkl, div_pow, div_lt_iff₀ (pow_pos modulus_pos_real _), ← div_eq_inv_mul,
    lt_div_iff₀ (by positivity)]
  exact h'

/-- At ML-DSA-87, `k·l = 56`, so `δ = (256/q)^56 < 2^-839`. -/
theorem noUnitEntry_mldsa87_lt :
    ((ringDegree : ℝ) / modulus) ^ (mldsa87.k * mldsa87.l) < ((2 : ℝ) ^ 839)⁻¹ := by
  have hkl : mldsa87.k * mldsa87.l = 56 := by decide +kernel
  have h : ringDegree ^ 56 * 2 ^ 839 < modulus ^ 56 := by decide +kernel
  have h' : ((ringDegree ^ 56 * 2 ^ 839 : ℕ) : ℝ) < ((modulus ^ 56 : ℕ) : ℝ) := Nat.cast_lt.mpr h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h'
  rw [hkl, div_pow, div_lt_iff₀ (pow_pos modulus_pos_real _), ← div_eq_inv_mul,
    lt_div_iff₀ (by positivity)]
  exact h'

end MLDSA
