/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module
public import LatticeCrypto.MLDSA.Scheme

/-!
# Commitment guessing for the ML-DSA identification scheme

The commitment of `identificationScheme` is `w₁ = HighBits(Â·y)` for a mask `y` drawn from the box
`[-γ₁ + 1, γ₁]^(256ℓ)`. This file bounds the probability that `w₁` takes any fixed value, the
commitment-guessing bound of the Fiat-Shamir-with-aborts analysis.

- `Primitives.natCard_highBits_fiber_le`: every value of `HighBits` has at most `(2γ₂ + 1)^256`
  preimages. This follows from `Primitives.Laws` alone, since `r - highBitsShift (HighBits r)` is
  `LowBits r`, whose centered norm is at most `γ₂`.
- `prEvent_sampleMaskVec_highBits_le`: suppose a map `F` of the mask determines the component `j₀`
  once the other components are fixed. Then `HighBits (F y)` takes any fixed value with probability
  at most `(2γ₂ + 1)^256 / (2γ₁)^256`.
- `get_eq_of_coeffMatVecMul_get_eq`: row `i` of `Â·y` determines `y_{j₀}` from the other components
  when the entry `Â_{i j₀}` is invertible. Invertible means that its inverse transform is a unit of
  `R_q`.
- `prEvent_commit_eq_le` and `prEvent_commit_eq_le_ofReal`: take a public key whose matrix
  `ExpandA(ρ)` has an invertible entry. The commitment of `identificationScheme` then takes any
  fixed value with probability at most `ε = ((2γ₂ + 1)/(2γ₁))^256`. The identification scheme
  `identificationSchemeShort` runs the same `commit`, and `identificationSchemeFull` runs it at
  `fpk.pk`.
- `commitGuessing_mldsa44_lt` and its ML-DSA-65 and ML-DSA-87 versions: `ε < 2^-117` at ML-DSA-44
  and `ε < 2^-256` at ML-DSA-65 and ML-DSA-87.

These results do not bound the probability that `ExpandA(ρ)` has an invertible entry. For the honest
key generator, that probability depends on how `ExpandA` is modelled. They do not bound the abort
probability of `respond` either.
-/

public section

open OracleComp OracleSpec ENNReal
open LatticeCrypto TransformOps

namespace MLDSA

/-! ### The fibers of `HighBits` -/

namespace Primitives

variable {p : Params} (prims : Primitives p) (nttOps : NTTRingOps)

/-- Every value of `HighBits` has at most `(2γ₂ + 1)^256` preimages. By `high_low_decomp`, a
preimage `r` of `h` is `highBitsShift h + LowBits r`, and `LowBits r` has centered norm at most
`γ₂`. -/
theorem natCard_highBits_fiber_le (hlaws : prims.Laws nttOps) (h : prims.High) :
    Nat.card {r : Rq // prims.highBits r = h} ≤ (2 * p.gamma2 + 1) ^ ringDegree := by
  have hbound : ∀ (r : {r : Rq // prims.highBits r = h}) (t : Fin ringDegree),
      centeredRepr ((r.1 - prims.highBitsShift h).get t) ∈
        Finset.Icc (-(p.gamma2 : ℤ)) p.gamma2 := fun r t => by
    have hdecomp := hlaws.high_low_decomp r.1
    rw [r.2] at hdecomp
    rw [sub_eq_of_eq_add' hdecomp.symm]
    have hlow := hlaws.lowBits_bound r.1
    rw [polyNorm_eq_cInfNorm] at hlow
    have hc := LatticeCrypto.cInfNorm_le_iff.mp hlow t
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  let f : {r : Rq // prims.highBits r = h} →
      (Fin ringDegree → Finset.Icc (-(p.gamma2 : ℤ)) p.gamma2) :=
    fun r t => ⟨centeredRepr ((r.1 - prims.highBitsShift h).get t), hbound r t⟩
  have hf : Function.Injective f := fun r r' hrr => by
    have hcoeff : ∀ t, (r.1 - prims.highBitsShift h).get t =
        (r'.1 - prims.highBitsShift h).get t := fun t => by
      have hval := congrArg Subtype.val (congrFun hrr t)
      rw [centeredRepr_intCast ((r.1 - prims.highBitsShift h).get t)]
      rw [show centeredRepr ((r.1 - prims.highBitsShift h).get t) =
        centeredRepr ((r'.1 - prims.highBitsShift h).get t) from hval]
      exact (centeredRepr_intCast _).symm
    exact Subtype.ext (sub_left_injective (Poly.ext_get_eq hcoeff))
  refine (Nat.card_le_card_of_injective f hf).trans_eq ?_
  rw [Nat.card_fun, Nat.card_eq_finsetCard, Int.card_Icc, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  congr 1
  omega

end Primitives

/-! ### The mask -/

/-- Decoding reads each component of a raw sample on its own. -/
private lemma boxDecode_get_eq_of_get_eq (c : ℕ) {k w : ℕ} {a b : BoxSample k w} {j : Fin k}
    (h : a.get j = b.get j) : (boxDecode c a).get j = (boxDecode c b).get j :=
  Poly.ext_get_eq fun i => by rw [boxDecode_get, boxDecode_get, h]

/-- A ratio of counts is at most another when the cross products compare. -/
private lemma natCast_div_le_natCast_div {s t n x : ℕ} (ht : t ≠ 0) (hx : x ≠ 0)
    (h : s * x ≤ t * n) : (s : ℝ≥0∞) / t ≤ (n : ℝ≥0∞) / x := by
  have hx0 : (x : ℝ≥0∞) ≠ 0 := by exact_mod_cast hx
  have ht0 : (t : ℝ≥0∞) ≠ 0 := by exact_mod_cast ht
  rw [← ENNReal.mul_div_mul_right (s : ℝ≥0∞) t hx0 (ENNReal.natCast_ne_top x),
    ← ENNReal.mul_div_mul_left (n : ℝ≥0∞) x ht0 (ENNReal.natCast_ne_top t)]
  gcongr ?_ / _
  exact_mod_cast h

variable {p : Params} (prims : Primitives p) (nttOps : NTTRingOps)

/-- Suppose `F` determines the component `j₀` of the mask once the other components are fixed. Then
`HighBits (F y)` takes any fixed value `h` with probability at most `(2γ₂ + 1)^256 / (2γ₁)^256`, for
a mask `y` drawn from the box. Given the other components, `j₀` is uniform over `(2γ₁)^256` values.
It is fixed by `F y`, which lies in a fiber of `HighBits` of size at most `(2γ₂ + 1)^256`
(`Primitives.natCard_highBits_fiber_le`). -/
theorem prEvent_sampleMaskVec_highBits_le [NeZero p.gamma1] (hlaws : prims.Laws nttOps)
    (hq : 2 * p.gamma1 < modulus) (F : RqVec p.l → Rq) (j₀ : Fin p.l)
    (hF : ∀ y y' : RqVec p.l, (∀ j, j ≠ j₀ → y.get j = y'.get j) → F y = F y' →
      y.get j₀ = y'.get j₀)
    (h : prims.High) :
    Pr{let y ← sampleMaskVec p.l p.gamma1}[prims.highBits (F y) = h] ≤
      ((2 * p.gamma2 + 1 : ℕ) : ℝ≥0∞) ^ ringDegree /
        ((2 * p.gamma1 : ℕ) : ℝ≥0∞) ^ ringDegree := by
  classical
  have hw : 2 * p.gamma1 ≠ 0 := by
    have := NeZero.ne p.gamma1
    omega
  let upd : BoxSample p.l (2 * p.gamma1) → Vector (Fin (2 * p.gamma1)) ringDegree →
      BoxSample p.l (2 * p.gamma1) :=
    fun a v => Vector.ofFn fun j => if j = j₀ then v else a.get j
  have hupd : ∀ a v j, (upd a v).get j = if j = j₀ then v else a.get j :=
    fun a v j => Vector.get_ofFn _ j
  let S := Finset.univ.filter fun a : BoxSample p.l (2 * p.gamma1) =>
    prims.highBits (F (boxDecode p.gamma1 a)) = h
  let g : S × Vector (Fin (2 * p.gamma1)) ringDegree →
      BoxSample p.l (2 * p.gamma1) × {r : Rq // prims.highBits r = h} :=
    fun x => (upd x.1.1 x.2, ⟨F (boxDecode p.gamma1 x.1.1), (Finset.mem_filter.mp x.1.2).2⟩)
  have hg : Function.Injective g := by
    rintro ⟨⟨a, ha⟩, v⟩ ⟨⟨a', ha'⟩, v'⟩ hx
    simp only [g, Prod.mk.injEq, Subtype.mk.injEq] at hx
    obtain ⟨hu, hFa⟩ := hx
    have hoff : ∀ j, j ≠ j₀ → a.get j = a'.get j := fun j hj => by
      have := congrArg (fun b => Vector.get b j) hu
      simpa only [hupd, hj, ite_false] using this
    have hv : v = v' := by
      have := congrArg (fun b => Vector.get b j₀) hu
      simpa only [hupd, ite_true] using this
    have hj₀ := hF _ _ (fun j hj => boxDecode_get_eq_of_get_eq p.gamma1 (hoff j hj)) hFa
    have hy : boxDecode p.gamma1 a = boxDecode p.gamma1 a' := by
      refine Vector.ext fun j hj => ?_
      by_cases hj0 : (⟨j, hj⟩ : Fin p.l) = j₀
      · subst hj0
        exact hj₀
      · exact boxDecode_get_eq_of_get_eq p.gamma1 (hoff _ hj0)
    obtain rfl := boxDecode_injective hq (by omega) hy
    subst hv
    rfl
  have hden : Fintype.card (BoxSample p.l (2 * p.gamma1)) =
      (2 * p.gamma1) ^ (ringDegree * p.l) := by
    rw [Fintype.card_congr (arrayVectorEquivFin _ _), Fintype.card_fun,
      Fintype.card_congr (arrayVectorEquivFin _ _), Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin, ← pow_mul]
  have hV : Nat.card (Vector (Fin (2 * p.gamma1)) ringDegree) = (2 * p.gamma1) ^ ringDegree := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr (arrayVectorEquivFin _ _), Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hcount : S.card * (2 * p.gamma1) ^ ringDegree ≤
      (2 * p.gamma1) ^ (ringDegree * p.l) * (2 * p.gamma2 + 1) ^ ringDegree := by
    have hle := Nat.card_le_card_of_injective g hg
    rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_finsetCard, hV,
      Nat.card_eq_fintype_card (α := BoxSample _ _), hden] at hle
    exact hle.trans (Nat.mul_le_mul_left _ (prims.natCard_highBits_fiber_le nttOps hlaws h))
  rw [sampleMaskVec, sampleBoxVec, prEvent_map, SampleableType.prEvent_uniformSample, hden]
  calc _ ≤ (((2 * p.gamma2 + 1) ^ ringDegree : ℕ) : ℝ≥0∞) /
        (((2 * p.gamma1) ^ ringDegree : ℕ) : ℝ≥0∞) :=
        natCast_div_le_natCast_div (pow_ne_zero _ hw) (pow_ne_zero _ hw) hcount
    _ = _ := by push_cast; rfl

/-! ### The matrix product -/

/-- A sum written as a left fold over a vector is the sum of its components. -/
private lemma foldl_add_eq_sum {M : Type*} [AddCommMonoid M] {k : ℕ} (v : Vector M k) :
    v.foldl (· + ·) 0 = ∑ j, v.get j := by
  rw [← Vector.foldl_toList, ← List.sum_eq_foldl, ← List.sum_ofFn]
  congr 1
  exact List.ext_get (by simp) fun n h₁ h₂ => by simp [Vector.get_eq_getElem]

/-- Suppose the inverse transform of the entry `Â_{i j₀}` is a unit of `R_q`. Then row `i` of `Â·y`
determines `y_{j₀}` once the other components of `y` are fixed. Indeed `(Â·y)_i = Σ_j Â_{i j}·y_j`,
and multiplication by a unit is injective. -/
theorem get_eq_of_coeffMatVecMul_get_eq (hT : NTTRingLaws nttOps) {rows cols : ℕ}
    (A : TqMatrix rows cols) (i : Fin rows) (j₀ : Fin cols)
    (hA : IsUnit (nttOps.fromHat ((A.get i).get j₀))) {y y' : RqVec cols}
    (hy : ∀ j, j ≠ j₀ → y.get j = y'.get j) (h : (A * y).get i = (A * y').get i) :
    y.get j₀ = y'.get j₀ := by
  have hrow : ∀ v : RqVec cols, (A * v).get i =
      nttOps.fromHat (∑ j, nttOps.mulHat ((A.get i).get j) (nttOps.toHat (v.get j))) :=
    fun v => by
      change (nttOps.coeffMatVecMul A v).get i = _
      rw [coeffMatVecMul, unhatVec_get, matVecMul, Vector.get_map, dot, foldl_add_eq_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Vector.get_eq_getElem, Vector.getElem_zipWith, hatVec, Vector.getElem_map]
  have hmul : ∀ u : Rq, nttOps.mulHat ((A.get i).get j₀) (nttOps.toHat u) =
      nttOps.toHat (nttOps.fromHat ((A.get i).get j₀) * u) := fun u => by
    rw [hT.toHat_mul, hT.toHat_fromHat]
  have hfrom : Function.Injective nttOps.fromHat :=
    Function.LeftInverse.injective hT.toHat_fromHat
  have hto : Function.Injective nttOps.toHat :=
    Function.LeftInverse.injective hT.fromHat_toHat
  rw [hrow, hrow] at h
  have hsum := hfrom h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hsum
  have hrest : ∑ j ∈ Finset.univ.erase j₀,
      nttOps.mulHat ((A.get i).get j) (nttOps.toHat (y.get j)) =
      ∑ j ∈ Finset.univ.erase j₀, nttOps.mulHat ((A.get i).get j) (nttOps.toHat (y'.get j)) :=
    Finset.sum_congr rfl fun j hj => by
      rw [hy j (Finset.ne_of_mem_erase hj)]
  rw [hrest] at hsum
  have hj₀ := add_right_cancel hsum
  rw [hmul, hmul] at hj₀
  exact hA.mul_left_cancel (hto hj₀)

/-! ### The commitment -/

/-- Suppose the inverse transform of the entry `(i, j₀)` of `ExpandA(ρ)` is a unit of `R_q`. Then
the commitment of `identificationScheme` takes any fixed value `cm` with probability at most
`(2γ₂ + 1)^256 / (2γ₁)^256`. The identification scheme `identificationSchemeShort` runs the same
`commit`, and `identificationSchemeFull` runs it at `fpk.pk`. -/
theorem prEvent_commit_eq_le [DecidableEq prims.High] [NeZero p.gamma1]
    (hlaws : prims.Laws nttOps) (hq : 2 * p.gamma1 < modulus)
    (pk : PublicKey p prims) (sk : SecretKey p) (i : Fin p.k) (j₀ : Fin p.l)
    (hA : IsUnit (nttOps.fromHat (((prims.expandA pk.rho).get i).get j₀)))
    (cm : Commitment p prims) :
    Pr{let x ← Prod.fst <$> (identificationScheme p prims nttOps).commit pk sk}[x = cm] ≤
      ((2 * p.gamma2 + 1 : ℕ) : ℝ≥0∞) ^ ringDegree /
        ((2 * p.gamma1 : ℕ) : ℝ≥0∞) ^ ringDegree := by
  have hcommit : Prod.fst <$> (identificationScheme p prims nttOps).commit pk sk =
      (fun y => prims.highBitsVec (prims.expandA pk.rho * y)) <$>
        sampleMaskVec p.l p.gamma1 := by
    simp [identificationScheme]
  rw [hcommit, prEvent_map]
  refine (prEvent_mono _ _ (fun y => prims.highBits ((prims.expandA pk.rho * y).get i) =
    cm.get i) fun y hy => ?_).trans (prEvent_sampleMaskVec_highBits_le prims nttOps hlaws hq
      (fun y => (prims.expandA pk.rho * y).get i) j₀ (fun y y' hy h =>
        get_eq_of_coeffMatVecMul_get_eq nttOps hlaws.transform _ i j₀ hA hy h) (cm.get i))
  rw [← hy]
  exact (Vector.get_map _ _ i).symm

/-- `prEvent_commit_eq_le` with the bound written as `ENNReal.ofReal ε` for the real number
`ε = ((2γ₂ + 1)/(2γ₁))^256`. -/
theorem prEvent_commit_eq_le_ofReal [DecidableEq prims.High] [NeZero p.gamma1]
    (hlaws : prims.Laws nttOps) (hq : 2 * p.gamma1 < modulus)
    (pk : PublicKey p prims) (sk : SecretKey p) (i : Fin p.k) (j₀ : Fin p.l)
    (hA : IsUnit (nttOps.fromHat (((prims.expandA pk.rho).get i).get j₀)))
    (cm : Commitment p prims) :
    Pr{let x ← Prod.fst <$> (identificationScheme p prims nttOps).commit pk sk}[x = cm] ≤
      ENNReal.ofReal (((2 * p.gamma2 + 1 : ℕ) / (2 * p.gamma1 : ℕ) : ℝ) ^ ringDegree) := by
  have hw : (0 : ℝ) < (2 * p.gamma1 : ℕ) := by
    have := NeZero.ne p.gamma1
    exact_mod_cast (by omega : 0 < 2 * p.gamma1)
  refine (prEvent_commit_eq_le prims nttOps hlaws hq pk sk i j₀ hA cm).trans_eq ?_
  rw [ENNReal.ofReal_pow (div_nonneg (Nat.cast_nonneg _) hw.le), ENNReal.ofReal_div_of_pos hw,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv, div_eq_mul_inv, mul_pow,
    ENNReal.inv_pow]

/-! ### The FIPS 204 parameter sets -/

/-- At ML-DSA-44, `γ₁ = 2^17` and `γ₂ = 95232`, so `ε = (190465/262144)^256 < 2^-117`. -/
theorem commitGuessing_mldsa44_lt :
    ((2 * mldsa44.gamma2 + 1 : ℕ) / (2 * mldsa44.gamma1 : ℕ) : ℝ) ^ ringDegree <
      ((2 : ℝ) ^ 117)⁻¹ := by
  have hg : mldsa44.gamma2 = 95232 ∧ mldsa44.gamma1 = 2 ^ 17 := by decide +kernel
  norm_num [hg.1, hg.2, ringDegree]

/-- At ML-DSA-65, `γ₁ = 2^19` and `γ₂ = 261888`, so `ε = (523777/1048576)^256 < 2^-256`. -/
theorem commitGuessing_mldsa65_lt :
    ((2 * mldsa65.gamma2 + 1 : ℕ) / (2 * mldsa65.gamma1 : ℕ) : ℝ) ^ ringDegree <
      ((2 : ℝ) ^ 256)⁻¹ := by
  have hg : mldsa65.gamma2 = 261888 ∧ mldsa65.gamma1 = 2 ^ 19 := by decide +kernel
  norm_num [hg.1, hg.2, ringDegree]

/-- At ML-DSA-87, `γ₁ = 2^19` and `γ₂ = 261888`, so `ε = (523777/1048576)^256 < 2^-256`. -/
theorem commitGuessing_mldsa87_lt :
    ((2 * mldsa87.gamma2 + 1 : ℕ) / (2 * mldsa87.gamma1 : ℕ) : ℝ) ^ ringDegree <
      ((2 : ℝ) ^ 256)⁻¹ := by
  have hg : mldsa87.gamma2 = 261888 ∧ mldsa87.gamma1 = 2 ^ 19 := by decide +kernel
  norm_num [hg.1, hg.2, ringDegree]

end MLDSA
