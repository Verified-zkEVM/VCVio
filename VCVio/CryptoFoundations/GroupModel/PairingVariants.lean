/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.GroupModel.MasterBound
import Mathlib.Algebra.Module.Torsion.Free

/-! # Type 1 and Type 2 pairing models

The symbolic models are `symbolic F symmPairingSig ι` and `symbolic F pairingIsoSig ι`.
Their evaluation morphisms transport generic runs by `runGen_map`.

The free models `free.symmPairing` and `free.pairingIso` hold representations on given elements.
For `pairingIsoSig` a first-source representation also has a coefficient for each given
second-source element, through the source map `ψ`, and a target representation has a coefficient
for each pair of given second-source elements. The morphisms `evHom.symmPairing` and
`evHom.pairingIso` evaluate representations in the real models. The tracking models
`tracking.symmPairing` and `tracking.pairingIso` pair representations with real elements.
-/

public section

namespace GroupModel

variable {F G G₁ G₂ Gₜ ι : Type}

/-- The source and target carriers of a symmetric pairing. -/
@[expose] def SFam (G Gₜ : Type) : Bool → Type
  | false => G
  | true => Gₜ

/-- The symmetric pairing family inherits addition in each carrier. -/
instance [AddCommMonoid G] [AddCommMonoid Gₜ] : ∀ s, AddCommMonoid (SFam G Gₜ s)
  | false => inferInstanceAs (AddCommMonoid G)
  | true => inferInstanceAs (AddCommMonoid Gₜ)

/-- The symmetric pairing family inherits scalar multiplication in each carrier. -/
instance [CommSemiring F] [AddCommMonoid G] [AddCommMonoid Gₜ]
    [Module F G] [Module F Gₜ] : ∀ s, Module F (SFam G Gₜ s)
  | false => inferInstanceAs (Module F G)
  | true => inferInstanceAs (Module F Gₜ)

/-- A Type 2 model interprets the public source map and the pairing. -/
@[expose] def pairingIsoReal [CommSemiring F] [AddCommMonoid G₁] [AddCommMonoid G₂]
    [AddCommMonoid Gₜ] [Module F G₁] [Module F G₂] [Module F Gₜ]
    (ψ : G₂ →ₗ[F] G₁) (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) :
    Model F pairingIsoSig (PFam G₁ G₂ Gₜ) where
  lin _ := ψ
  bil _ := e

/-- The linear structure map is the supplied source map. -/
@[simp] theorem pairingIsoReal_lin_apply [CommSemiring F] [AddCommMonoid G₁] [AddCommMonoid G₂]
    [AddCommMonoid Gₜ] [Module F G₁] [Module F G₂] [Module F Gₜ]
    (ψ : G₂ →ₗ[F] G₁) (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (o : Unit) (v : G₂) :
    (pairingIsoReal ψ e).lin o v = ψ v := by rfl

/-- The bilinear structure map is the supplied pairing. -/
@[simp] theorem pairingIsoReal_bil_apply [CommSemiring F] [AddCommMonoid G₁] [AddCommMonoid G₂]
    [AddCommMonoid Gₜ] [Module F G₁] [Module F G₂] [Module F Gₜ]
    (ψ : G₂ →ₗ[F] G₁) (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (o : Unit) (v : G₁) (w : G₂) :
    (pairingIsoReal ψ e).bil o v w = e v w := by rfl

/-- A Type 1 model pairs its source carrier with itself. -/
@[expose] def symmPairingReal [CommSemiring F] [AddCommMonoid G] [AddCommMonoid Gₜ]
    [Module F G] [Module F Gₜ]
    (e : G →ₗ[F] G →ₗ[F] Gₜ) : Model F symmPairingSig (SFam G Gₜ) where
  lin o := o.elim
  bil _ := e

/-- The symmetric model's bilinear structure map is the supplied pairing. -/
@[simp] theorem symmPairingReal_bil_apply [CommSemiring F] [AddCommMonoid G] [AddCommMonoid Gₜ]
    [Module F G] [Module F Gₜ]
    (e : G →ₗ[F] G →ₗ[F] Gₜ) (o : Unit) (v w : G) :
    (symmPairingReal e).bil o v w = e v w := by rfl

/-- Polynomial evaluation is a Type 2 morphism when the source map preserves generators. -/
noncomputable def evalHom.pairingIso [Field F] [AddCommGroup G₁] [AddCommGroup G₂]
    [AddCommGroup Gₜ] [Module F G₁] [Module F G₂] [Module F Gₜ]
    (ψ : G₂ →ₗ[F] G₁) (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (x : ι → F) (hψ : ψ g₂ = g₁) :
    (symbolic F pairingIsoSig ι).Hom (pairingIsoReal ψ e) where
  toFun
    | .g₁ => (evalAt g₁ x : MvPolynomial ι F →ₗ[F] G₁)
    | .g₂ => (evalAt g₂ x : MvPolynomial ι F →ₗ[F] G₂)
    | .gₜ => (evalAt (e g₁ g₂) x : MvPolynomial ι F →ₗ[F] Gₜ)
  map_lin _ P := by
    simp only [symbolic_lin_apply]
    change evalAt g₁ x P = ψ (evalAt g₂ x P)
    simp only [evalAt_apply, map_smul, hψ]
  map_bil _ P Q := by
    simp only [symbolic_bil_apply]
    change evalAt (e g₁ g₂) x (P * Q) = e (evalAt g₁ x P) (evalAt g₂ x Q)
    simp only [evalAt_apply, map_mul, mul_smul, map_smul, LinearMap.smul_apply]
    rw [smul_comm]

/-- Evaluation at sort `g₁` scales its chosen generator. -/
@[simp] theorem evalHom.pairingIso_apply_g₁ [Field F] [AddCommGroup G₁] [AddCommGroup G₂]
    [AddCommGroup Gₜ] [Module F G₁] [Module F G₂] [Module F Gₜ]
    (ψ : G₂ →ₗ[F] G₁) (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (x : ι → F) (hψ : ψ g₂ = g₁) (P : MvPolynomial ι F) :
    (evalHom.pairingIso ψ e g₁ g₂ x hψ).toFun .g₁ P = evalAt g₁ x P := by rfl

/-- Evaluation at sort `g₂` scales its chosen generator. -/
@[simp] theorem evalHom.pairingIso_apply_g₂ [Field F] [AddCommGroup G₁] [AddCommGroup G₂]
    [AddCommGroup Gₜ] [Module F G₁] [Module F G₂] [Module F Gₜ]
    (ψ : G₂ →ₗ[F] G₁) (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (x : ι → F) (hψ : ψ g₂ = g₁) (P : MvPolynomial ι F) :
    (evalHom.pairingIso ψ e g₁ g₂ x hψ).toFun .g₂ P = evalAt g₂ x P := by rfl

/-- Evaluation at sort `gₜ` scales its chosen generator. -/
@[simp] theorem evalHom.pairingIso_apply_gₜ [Field F] [AddCommGroup G₁] [AddCommGroup G₂]
    [AddCommGroup Gₜ] [Module F G₁] [Module F G₂] [Module F Gₜ]
    (ψ : G₂ →ₗ[F] G₁) (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (x : ι → F) (hψ : ψ g₂ = g₁) (P : MvPolynomial ι F) :
    (evalHom.pairingIso ψ e g₁ g₂ x hψ).toFun .gₜ P = evalAt (e g₁ g₂) x P := by rfl

/-- Polynomial evaluation is a Type 1 morphism with target generator `e g g`. -/
noncomputable def evalHom.symmPairing [Field F] [AddCommGroup G] [AddCommGroup Gₜ]
    [Module F G] [Module F Gₜ]
    (e : G →ₗ[F] G →ₗ[F] Gₜ) (g : G) (x : ι → F) :
    (symbolic F symmPairingSig ι).Hom (symmPairingReal e) where
  toFun
    | false => (evalAt g x : MvPolynomial ι F →ₗ[F] G)
    | true => (evalAt (e g g) x : MvPolynomial ι F →ₗ[F] Gₜ)
  map_lin o := o.elim
  map_bil _ P Q := by
    simp only [symbolic_bil_apply]
    change evalAt (e g g) x (P * Q) = e (evalAt g x P) (evalAt g x Q)
    simp only [evalAt_apply, map_mul, mul_smul, map_smul, LinearMap.smul_apply]
    rw [smul_comm]

/-- Evaluation at sort `false` scales its chosen generator. -/
@[simp] theorem evalHom.symmPairing_apply_false [Field F] [AddCommGroup G] [AddCommGroup Gₜ]
    [Module F G] [Module F Gₜ]
    (e : G →ₗ[F] G →ₗ[F] Gₜ) (g : G) (x : ι → F) (P : MvPolynomial ι F) :
    (evalHom.symmPairing e g x).toFun false P = evalAt g x P := by rfl

/-- Evaluation at sort `true` scales its chosen generator. -/
@[simp] theorem evalHom.symmPairing_apply_true [Field F] [AddCommGroup G] [AddCommGroup Gₜ]
    [Module F G] [Module F Gₜ]
    (e : G →ₗ[F] G →ₗ[F] Gₜ) (g : G) (x : ι → F) (P : MvPolynomial ι F) :
    (evalHom.symmPairing e g x).toFun true P = evalAt (e g g) x P := by rfl

/-- Type 2 degree bounds are closed exactly when the first-source bound is at least the
second-source bound and the target bound is at least the sum of the source bounds. -/
theorem pairingIsoSig_degreeClosed_iff (D : PSort → ℕ) :
    pairingIsoSig.DegreeClosed D ↔ D .g₂ ≤ D .g₁ ∧ D .g₁ + D .g₂ ≤ D .gₜ :=
  ⟨fun h => ⟨h.1 (), h.2 ()⟩, fun h => ⟨fun _ => h.1, fun _ => h.2⟩⟩

/-- Raising the first-source bound to the second-source bound, then the target bound to the
sum of the raised source bounds, closes Type 2 degree bounds. By
`pairingIsoSig_degreeClosed_iff` these are the least closed bounds above `(d₁, d₂, dₜ)`. -/
theorem degreeClosed_pairingIsoSig (d₁ d₂ dₜ : ℕ) :
    pairingIsoSig.DegreeClosed
      (fun | .g₁ => max d₁ d₂ | .g₂ => d₂ | .gₜ => max dₜ (max d₁ d₂ + d₂)) :=
  ⟨fun _ => Nat.le_max_right _ _, fun _ => Nat.le_max_right _ _⟩

/-- Type 1 degree bounds are closed exactly when the target bound is at least twice the
source bound. -/
theorem symmPairingSig_degreeClosed_iff (D : Bool → ℕ) :
    symmPairingSig.DegreeClosed D ↔ D false + D false ≤ D true :=
  ⟨fun h => h.2 (), fun h => ⟨fun o => o.elim, fun _ => h⟩⟩

/-- Raising the target bound to twice the source bound closes Type 1 degree bounds. By
`symmPairingSig_degreeClosed_iff`, `max dₜ (2 * d)` is the least closed target bound above
`dₜ`. -/
theorem degreeClosed_symmPairingSig (d dₜ : ℕ) :
    symmPairingSig.DegreeClosed (fun | false => d | true => max dₜ (2 * d)) := by
  refine ⟨fun o => o.elim, fun _ => ?_⟩
  exact (by omega : d + d ≤ max dₜ (2 * d))

open OracleComp

/-- Evaluating symbolic tables commutes with a Type 2 run when the source map carries the
second chosen generator to the first and the two generators pair to a nonzero element. -/
theorem runGen_pairingIso_mapTbl_evalHom {α : Type} [Field F] [DecidableEq F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq G₁] [DecidableEq G₂] [DecidableEq Gₜ]
    (ψ : G₂ →ₗ[F] G₁) (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hψ : ψ g₂ = g₁) (he : e g₁ g₂ ≠ 0) (x : ι → F)
    (A : OracleComp (genSpec F pairingIsoSig) α)
    (tbl : Tbl (fun _ : PSort => MvPolynomial ι F)) :
    runGen (pairingIsoReal ψ e) (fun _ => id) A
        (mapTbl (fun s => (evalHom.pairingIso ψ e g₁ g₂ x hψ).toFun s) tbl) =
      Prod.map id (mapTbl (fun s => (evalHom.pairingIso ψ e g₁ g₂ x hψ).toFun s)) <$>
        runGen (symbolic F pairingIsoSig ι) (fun _ p => MvPolynomial.eval x p) A tbl := by
  have hg₁ : g₁ ≠ 0 := by rintro rfl; simp at he
  have hg₂ : g₂ ≠ 0 := by rintro rfl; simp at he
  have h := runGen_map (evalHom.pairingIso ψ e g₁ g₂ x hψ) (fun _ => id) A tbl
  simp only [Function.comp_def, id_eq] at h
  rw [← h]
  congr 1
  unfold runGen run
  rw [impl_congr (symbolic F pairingIsoSig ι)
    (fun s p => (evalHom.pairingIso ψ e g₁ g₂ x hψ).toFun s p)
    (fun _ p => MvPolynomial.eval x p) (by
      intro s p r
      cases s
      · change (evalAt g₁ x p = evalAt g₁ x r) ↔ _
        simp only [evalAt_apply]
        exact (smul_left_injective F hg₁).eq_iff
      · change (evalAt g₂ x p = evalAt g₂ x r) ↔ _
        simp only [evalAt_apply]
        exact (smul_left_injective F hg₂).eq_iff
      · change (evalAt (e g₁ g₂) x p = evalAt (e g₁ g₂) x r) ↔ _
        simp only [evalAt_apply]
        exact (smul_left_injective F he).eq_iff) ProbComp]

/-! ## Free and tracking models -/

/-- The free model of `symmPairingSig` on given elements: a source representation has a
coefficient for each given source element, a target representation has one for each given target
element and one for each ordered pair of given source elements (`CoeffsT`), and the pairing is the
outer product. -/
@[expose] def free.symmPairing (F : Type) [CommSemiring F] :
    Model F symmPairingSig (SFam (Coeffs F) (CoeffsT F)) where
  lin o := o.elim
  bil _ := outer F

/-- Evaluation on the given elements is a morphism from the free model of `symmPairingSig` to
the real model: a target representation pairs the given source elements with `e`. -/
def evHom.symmPairing [CommSemiring F] [AddCommMonoid G] [AddCommMonoid Gₜ]
    [Module F G] [Module F Gₜ] (e : G →ₗ[F] G →ₗ[F] Gₜ) (xs : List G) (zs : List Gₜ) :
    (free.symmPairing F).Hom (symmPairingReal e) where
  toFun
    | false => (evRepr xs : Coeffs F →ₗ[F] G)
    | true => (evReprT e xs xs zs : CoeffsT F →ₗ[F] Gₜ)
  map_lin o := o.elim
  map_bil _ r₁ r₂ := evReprT_outer e xs xs zs r₁ r₂

/-- Free Type 1 evaluation in the source sort evaluates its coefficient function. -/
@[simp] theorem evHom.symmPairing_apply_false [CommSemiring F] [AddCommMonoid G]
    [AddCommMonoid Gₜ] [Module F G] [Module F Gₜ] (e : G →ₗ[F] G →ₗ[F] Gₜ) (xs : List G)
    (zs : List Gₜ) (r : Coeffs F) :
    (evHom.symmPairing e xs zs).toFun false r = evRepr xs r := by rfl

/-- Free Type 1 evaluation in the target sort evaluates linear and paired coefficients. -/
@[simp] theorem evHom.symmPairing_apply_true [CommSemiring F] [AddCommMonoid G]
    [AddCommMonoid Gₜ] [Module F G] [Module F Gₜ] (e : G →ₗ[F] G →ₗ[F] Gₜ) (xs : List G)
    (zs : List Gₜ) (r : CoeffsT F) :
    (evHom.symmPairing e xs zs).toFun true r = evReprT e xs xs zs r := by rfl

/-- Tracking source and target representations in a `symmPairingSig` model. -/
@[expose] def tracking.symmPairing [CommSemiring F] [AddCommMonoid G] [AddCommMonoid Gₜ]
    [Module F G] [Module F Gₜ] (e : G →ₗ[F] G →ₗ[F] Gₜ) :=
  (free.symmPairing F).prod (symmPairingReal e)

/-- Forgetting representations commutes with a generic `symmPairingSig` run. -/
theorem runGen_tracking_map_snd.symmPairing [CommSemiring F] [AddCommMonoid G]
    [AddCommMonoid Gₜ] [Module F G] [Module F Gₜ] [∀ s, DecidableEq (SFam G Gₜ s)]
    (e : G →ₗ[F] G →ₗ[F] Gₜ) {α : Type} (oa : OracleComp (genSpec F symmPairingSig) α)
    (tbl : Tbl (fun s => SFam (Coeffs F) (CoeffsT F) s × SFam G Gₜ s)) :
    Prod.map id (mapTbl fun _ => Prod.snd) <$>
        runGen (tracking.symmPairing e) (fun _ => Prod.snd) oa tbl =
      runGen (symmPairingReal e) (fun _ => id) oa (mapTbl (fun _ => Prod.snd) tbl) :=
  runGen_prod_snd (free.symmPairing F) (symmPairingReal e) oa tbl

/-- Coefficients of a `pairingIsoSig` representation in the first source sort: one per given
first-source element and one per given second-source element, which enters through `ψ`. -/
abbrev CoeffsIso (F : Type) := Coeffs F × Coeffs F

/-- Coefficients of a `pairingIsoSig` representation in the target sort: those of `CoeffsT`, and
one per pair of given second-source elements, the first of which enters through `ψ`. -/
abbrev CoeffsIsoT (F : Type) := CoeffsT F × (Handle → Handle → F)

/-- The outer product of a `pairingIsoSig` first-source representation and a second-source
representation, as a bilinear map: each part of the first factor pairs with the second. -/
def outer.pairingIso (F : Type) [CommSemiring F] :
    CoeffsIso F →ₗ[F] Coeffs F →ₗ[F] CoeffsIsoT F :=
  LinearMap.mk₂ F (fun r₁ r₂ => (outer F r₁.1 r₂, fun i j => r₁.2 i * r₂ j))
    (by intro a b c; ext <;> simp [add_mul])
    (by intro c a b; ext <;> simp [mul_assoc])
    (by intro a b c; ext <;> simp [mul_add])
    (by intro c a b; ext <;> simp [mul_left_comm])

/-- The `pairingIsoSig` outer product is `outer` on the first-source part and the pairwise
products on the part through `ψ`. -/
@[simp] theorem outer.pairingIso_apply (F : Type) [CommSemiring F] (r₁ : CoeffsIso F)
    (r₂ : Coeffs F) :
    outer.pairingIso F r₁ r₂ = (outer F r₁.1 r₂, fun i j => r₁.2 i * r₂ j) := by rfl

/-- The free model of `pairingIsoSig` on given elements: the source map sends a second-source
representation to the first-source representation with zero first-source part, and the pairing
is `outer.pairingIso`. -/
@[expose] def free.pairingIso (F : Type) [CommSemiring F] :
    Model F pairingIsoSig (PFam (CoeffsIso F) (Coeffs F) (CoeffsIsoT F)) where
  lin _ := LinearMap.inr F (Coeffs F) (Coeffs F)
  bil _ := outer.pairingIso F

/-- Evaluate a `pairingIsoSig` first-source representation: the first part on the given
first-source elements, the second part on the given second-source elements, mapped by `ψ`. -/
def evRepr.pairingIso [CommSemiring F] [AddCommMonoid G₁] [AddCommMonoid G₂]
    [Module F G₁] [Module F G₂] (ψ : G₂ →ₗ[F] G₁) (xs : List G₁) (ys : List G₂) :
    CoeffsIso F →ₗ[F] G₁ :=
  (evRepr xs).coprod (ψ ∘ₗ evRepr ys)

/-- First-source evaluation adds the evaluation of the part through `ψ`, mapped by `ψ`. -/
theorem evRepr.pairingIso_apply [CommSemiring F] [AddCommMonoid G₁] [AddCommMonoid G₂]
    [Module F G₁] [Module F G₂] (ψ : G₂ →ₗ[F] G₁) (xs : List G₁) (ys : List G₂)
    (r : CoeffsIso F) :
    evRepr.pairingIso ψ xs ys r = evRepr xs r.1 + ψ (evRepr ys r.2) := by
  simp [evRepr.pairingIso]

/-- Evaluate a `pairingIsoSig` target representation: `evReprT` on its `CoeffsT` part, and the
pairings of `ψ` of each given second-source element with each given second-source element on
the remaining part. -/
def evReprT.pairingIso [CommSemiring F] [AddCommMonoid G₁] [AddCommMonoid G₂]
    [AddCommMonoid Gₜ] [Module F G₁] [Module F G₂] [Module F Gₜ] (ψ : G₂ →ₗ[F] G₁)
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (xs : List G₁) (ys : List G₂) (zs : List Gₜ) :
    CoeffsIsoT F →ₗ[F] Gₜ :=
  (evReprT e xs ys zs).coprod
    ((evReprT (e ∘ₗ ψ) ys ys []).comp (LinearMap.inr F (Coeffs F) (Handle → Handle → F)))

/-- Target evaluation adds to `evReprT` the pairings of `ψ` of the given second-source
elements with the given second-source elements. -/
theorem evReprT.pairingIso_apply [CommSemiring F] [AddCommMonoid G₁] [AddCommMonoid G₂]
    [AddCommMonoid Gₜ] [Module F G₁] [Module F G₂] [Module F Gₜ] (ψ : G₂ →ₗ[F] G₁)
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (xs : List G₁) (ys : List G₂) (zs : List Gₜ)
    (r : CoeffsIsoT F) :
    evReprT.pairingIso ψ e xs ys zs r = evReprT e xs ys zs r.1 +
      ∑ i ∈ Finset.range ys.length, ∑ j ∈ Finset.range ys.length,
        r.2 i j • e (ψ (ys.getD i 0)) (ys.getD j 0) := by
  simp [evReprT.pairingIso, evReprT_apply, evRepr_apply]

/-- Evaluating a `pairingIsoSig` outer product agrees with pairing the source evaluations. -/
theorem evReprT.pairingIso_outer [CommSemiring F] [AddCommMonoid G₁] [AddCommMonoid G₂]
    [AddCommMonoid Gₜ] [Module F G₁] [Module F G₂] [Module F Gₜ] (ψ : G₂ →ₗ[F] G₁)
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (xs : List G₁) (ys : List G₂) (zs : List Gₜ)
    (r₁ : CoeffsIso F) (r₂ : Coeffs F) :
    evReprT.pairingIso ψ e xs ys zs (outer.pairingIso F r₁ r₂) =
      e (evRepr.pairingIso ψ xs ys r₁) (evRepr ys r₂) := by
  have h := evReprT_outer (e ∘ₗ ψ) ys ys [] r₁.2 r₂
  rw [outer_apply, LinearMap.comp_apply] at h
  simp only [evReprT.pairingIso, evRepr.pairingIso, outer.pairingIso_apply,
    LinearMap.coprod_apply, LinearMap.comp_apply, LinearMap.inr_apply, evReprT_outer, h, map_add,
    LinearMap.add_apply]

/-- Evaluation on the given elements is a morphism from the free model of `pairingIsoSig` to the
real model, for every linear source map `ψ` and every pairing `e`. -/
def evHom.pairingIso [CommSemiring F] [AddCommMonoid G₁] [AddCommMonoid G₂]
    [AddCommMonoid Gₜ] [Module F G₁] [Module F G₂] [Module F Gₜ] (ψ : G₂ →ₗ[F] G₁)
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (xs : List G₁) (ys : List G₂) (zs : List Gₜ) :
    (free.pairingIso F).Hom (pairingIsoReal ψ e) where
  toFun
    | .g₁ => (evRepr.pairingIso ψ xs ys : CoeffsIso F →ₗ[F] G₁)
    | .g₂ => (evRepr ys : Coeffs F →ₗ[F] G₂)
    | .gₜ => (evReprT.pairingIso ψ e xs ys zs : CoeffsIsoT F →ₗ[F] Gₜ)
  map_lin _ r := by
    change evRepr.pairingIso ψ xs ys (LinearMap.inr F (Coeffs F) (Coeffs F) r) = ψ (evRepr ys r)
    simp [evRepr.pairingIso_apply]
  map_bil _ r₁ r₂ := evReprT.pairingIso_outer ψ e xs ys zs r₁ r₂

/-- Free Type 2 evaluation in the first source sort evaluates both coefficient functions. -/
@[simp] theorem evHom.pairingIso_apply_g₁ [CommSemiring F] [AddCommMonoid G₁]
    [AddCommMonoid G₂] [AddCommMonoid Gₜ] [Module F G₁] [Module F G₂] [Module F Gₜ]
    (ψ : G₂ →ₗ[F] G₁) (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (xs : List G₁) (ys : List G₂)
    (zs : List Gₜ) (r : CoeffsIso F) :
    (evHom.pairingIso ψ e xs ys zs).toFun .g₁ r = evRepr.pairingIso ψ xs ys r := by rfl

/-- Free Type 2 evaluation in the second source sort evaluates its coefficient function. -/
@[simp] theorem evHom.pairingIso_apply_g₂ [CommSemiring F] [AddCommMonoid G₁]
    [AddCommMonoid G₂] [AddCommMonoid Gₜ] [Module F G₁] [Module F G₂] [Module F Gₜ]
    (ψ : G₂ →ₗ[F] G₁) (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (xs : List G₁) (ys : List G₂)
    (zs : List Gₜ) (r : Coeffs F) :
    (evHom.pairingIso ψ e xs ys zs).toFun .g₂ r = evRepr ys r := by rfl

/-- Free Type 2 evaluation in the target sort evaluates linear and paired coefficients. -/
@[simp] theorem evHom.pairingIso_apply_gₜ [CommSemiring F] [AddCommMonoid G₁]
    [AddCommMonoid G₂] [AddCommMonoid Gₜ] [Module F G₁] [Module F G₂] [Module F Gₜ]
    (ψ : G₂ →ₗ[F] G₁) (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (xs : List G₁) (ys : List G₂)
    (zs : List Gₜ) (r : CoeffsIsoT F) :
    (evHom.pairingIso ψ e xs ys zs).toFun .gₜ r = evReprT.pairingIso ψ e xs ys zs r := by rfl

/-- Tracking source and target representations in a `pairingIsoSig` model. -/
@[expose] def tracking.pairingIso [CommSemiring F] [AddCommMonoid G₁] [AddCommMonoid G₂]
    [AddCommMonoid Gₜ] [Module F G₁] [Module F G₂] [Module F Gₜ] (ψ : G₂ →ₗ[F] G₁)
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) :=
  (free.pairingIso F).prod (pairingIsoReal ψ e)

/-- Forgetting representations commutes with a generic `pairingIsoSig` run. -/
theorem runGen_tracking_map_snd.pairingIso [CommSemiring F] [AddCommMonoid G₁]
    [AddCommMonoid G₂] [AddCommMonoid Gₜ] [Module F G₁] [Module F G₂] [Module F Gₜ]
    [DecidableEq G₁] [DecidableEq G₂] [DecidableEq Gₜ]
    (ψ : G₂ →ₗ[F] G₁) (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) {α : Type}
    (oa : OracleComp (genSpec F pairingIsoSig) α)
    (tbl : Tbl (fun s => PFam (CoeffsIso F) (Coeffs F) (CoeffsIsoT F) s × PFam G₁ G₂ Gₜ s)) :
    Prod.map id (mapTbl fun _ => Prod.snd) <$>
        runGen (tracking.pairingIso ψ e) (fun _ => Prod.snd) oa tbl =
      runGen (pairingIsoReal ψ e) (fun _ => id) oa (mapTbl (fun _ => Prod.snd) tbl) :=
  runGen_prod_snd (free.pairingIso F) (pairingIsoReal ψ e) oa tbl

end GroupModel
