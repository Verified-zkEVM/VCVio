/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.GroupModel.Projection
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Standard group models and evaluation morphisms

Discrete, pairing, symbolic and free models, with their product tracking models. A computation
without structure maps, renamed along an injective sort map, runs in any model as in the discrete
model of the image sorts (`Model.comap_discrete`, `runGen_mapLens_discrete`,
`runGen_mapLens_group`).
-/

public section

open OracleComp OracleSpec

namespace GroupModel

/-- The symbolic model of any signature: every sort is the polynomial ring, every linear
structure map is the identity and every bilinear one is multiplication. -/
noncomputable def symbolic (F : Type) [CommSemiring F] {S : Type} (σ : Sig S) (ι : Type) :
    Model F σ (fun _ => MvPolynomial ι F) where
  lin _ := LinearMap.id
  bil _ := LinearMap.mul F (MvPolynomial ι F)

/-- Symbolic linear structure maps act as the identity. -/
@[simp] theorem symbolic_lin_apply {F S ι : Type} [CommSemiring F] (σ : Sig S)
    (o : σ.Lin) (P : MvPolynomial ι F) : (symbolic F σ ι).lin o P = P := by rfl

/-- Symbolic bilinear structure maps multiply polynomials. -/
@[simp] theorem symbolic_bil_apply {F S ι : Type} [CommSemiring F] (σ : Sig S)
    (o : σ.Bil) (P Q : MvPolynomial ι F) : (symbolic F σ ι).bil o P Q = P * Q := by rfl

/-- A family of types indexed by the pairing sorts. -/
@[expose] def PFam (A₁ A₂ Aₜ : Type) : PSort → Type
  | .g₁ => A₁
  | .g₂ => A₂
  | .gₜ => Aₜ

/-- The pairing family inherits the additive structures of its three carriers. -/
instance instAddCommMonoidPFam {A₁ A₂ Aₜ : Type} [AddCommMonoid A₁] [AddCommMonoid A₂]
    [AddCommMonoid Aₜ] : ∀ s, AddCommMonoid (PFam A₁ A₂ Aₜ s)
  | .g₁ => inferInstanceAs (AddCommMonoid A₁)
  | .g₂ => inferInstanceAs (AddCommMonoid A₂)
  | .gₜ => inferInstanceAs (AddCommMonoid Aₜ)

/-- The pairing family inherits the module structures of its three carriers. -/
instance instModulePFam {F A₁ A₂ Aₜ : Type} [CommSemiring F] [AddCommMonoid A₁] [AddCommMonoid A₂]
    [AddCommMonoid Aₜ] [Module F A₁] [Module F A₂] [Module F Aₜ] :
    ∀ s, Module F (PFam A₁ A₂ Aₜ s)
  | .g₁ => inferInstanceAs (Module F A₁)
  | .g₂ => inferInstanceAs (Module F A₂)
  | .gₜ => inferInstanceAs (Module F Aₜ)

/-- The pairing family inherits decidable equality from its three carriers. -/
instance instDecidableEqPFam {A₁ A₂ Aₜ : Type} [DecidableEq A₁] [DecidableEq A₂]
    [DecidableEq Aₜ] : ∀ s, DecidableEq (PFam A₁ A₂ Aₜ s)
  | .g₁ => inferInstanceAs (DecidableEq A₁)
  | .g₂ => inferInstanceAs (DecidableEq A₂)
  | .gₜ => inferInstanceAs (DecidableEq Aₜ)

section Pairing

variable {F G₁ G₂ Gₜ : Type} [CommSemiring F] [AddCommMonoid G₁] [AddCommMonoid G₂]
  [AddCommMonoid Gₜ] [Module F G₁] [Module F G₂] [Module F Gₜ]

/-- The real model of a pairing group: the pairing is a Mathlib bilinear map. -/
def pairingReal (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) : Model F pairingSig (PFam G₁ G₂ Gₜ) where
  lin o := o.elim
  bil _ := e

/-- The real pairing model applies its supplied bilinear map. -/
@[simp] theorem pairingReal_bil_apply (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (o : Unit)
    (x : G₁) (y : G₂) : (pairingReal e).bil o x y = e x y := by rfl

/-- Coefficients of a representation in a source sort: one per handle of that sort. -/
abbrev Coeffs (F : Type) := Handle → F

/-- Coefficients of a representation in the target sort: one per target handle and one per pair
of a first-source handle and a second-source handle. -/
abbrev CoeffsT (F : Type) := (Handle → F) × (Handle → Handle → F)

/-- The outer product of two source representations, as a bilinear map. -/
def outer (F : Type) [CommSemiring F] : Coeffs F →ₗ[F] Coeffs F →ₗ[F] CoeffsT F :=
  LinearMap.mk₂ F (fun r₁ r₂ => (0, fun i j => r₁ i * r₂ j))
    (by intro a b c; ext <;> simp [add_mul])
    (by intro c a b; ext <;> simp [mul_assoc])
    (by intro a b c; ext <;> simp [mul_add])
    (by intro c a b; ext <;> simp [mul_left_comm])

/-- The outer product has zero linear part and pairwise products as coefficients. -/
@[simp] theorem outer_apply (F : Type) [CommSemiring F] (r₁ r₂ : Coeffs F) :
    outer F r₁ r₂ = (0, fun i j => r₁ i * r₂ j) := by rfl

/-- The free model on given elements: representations only. -/
@[expose] def free.pairing (F : Type) [CommSemiring F] :
    Model F pairingSig (PFam (Coeffs F) (Coeffs F) (CoeffsT F)) where
  lin o := o.elim
  bil _ := outer F

/-- Evaluate a source representation on a list of given elements. -/
def evRepr {G : Type} [AddCommMonoid G] [Module F G] (xs : List G) : Coeffs F →ₗ[F] G :=
  ∑ i ∈ Finset.range xs.length, (LinearMap.proj (R := F) (φ := fun _ : Handle => F) i).smulRight
    (xs.getD i 0)

/-- Source evaluation is the finite weighted sum of the supplied values. -/
theorem evRepr_apply {G : Type} [AddCommMonoid G] [Module F G] (xs : List G) (r : Coeffs F) :
    evRepr xs r = ∑ i ∈ Finset.range xs.length, r i • xs.getD i 0 := by
  simp [evRepr, LinearMap.sum_apply]

/-- Evaluate a target representation: the linear part on the given target elements, the
bilinear part on the pairings of the given source elements. -/
def evReprT (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (xs : List G₁) (ys : List G₂) (zs : List Gₜ) :
    CoeffsT F →ₗ[F] Gₜ :=
  (evRepr zs).comp (LinearMap.fst F (Coeffs F) (Handle → Handle → F)) +
    ∑ i ∈ Finset.range xs.length, ∑ j ∈ Finset.range ys.length,
      ((LinearMap.proj (R := F) (φ := fun _ : Handle => F) j).comp
        ((LinearMap.proj (R := F) (φ := fun _ : Handle => Handle → F) i).comp
          (LinearMap.snd F (Coeffs F) (Handle → Handle → F)))).smulRight
        (e (xs.getD i 0) (ys.getD j 0))

/-- Target evaluation sums the linear part and the paired source contributions. -/
theorem evReprT_apply (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (xs : List G₁) (ys : List G₂) (zs : List Gₜ)
    (r : CoeffsT F) :
    evReprT e xs ys zs r = evRepr zs r.1 +
      ∑ i ∈ Finset.range xs.length, ∑ j ∈ Finset.range ys.length,
        r.2 i j • e (xs.getD i 0) (ys.getD j 0) := by
  simp [evReprT, LinearMap.sum_apply]

/-- Evaluating an outer product agrees with pairing the source evaluations. -/
theorem evReprT_outer (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (xs : List G₁) (ys : List G₂) (zs : List Gₜ)
    (r₁ r₂ : Coeffs F) :
    evReprT e xs ys zs (outer F r₁ r₂) = e (evRepr xs r₁) (evRepr ys r₂) := by
  simp only [evReprT_apply, evRepr_apply, outer, LinearMap.mk₂_apply, map_sum,
    LinearMap.sum_apply, mul_smul, Finset.smul_sum, map_smul, LinearMap.smul_apply,
    Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-- Evaluation on the given elements is a morphism from the free model to the real model. -/
def evHom.pairing (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (xs : List G₁) (ys : List G₂) (zs : List Gₜ) :
    (free.pairing F).Hom (pairingReal e) where
  toFun
    | .g₁ => (evRepr xs : Coeffs F →ₗ[F] G₁)
    | .g₂ => (evRepr ys : Coeffs F →ₗ[F] G₂)
    | .gₜ => (evReprT e xs ys zs : CoeffsT F →ₗ[F] Gₜ)
  map_lin o := o.elim
  map_bil _ r₁ r₂ := by
    exact evReprT_outer e xs ys zs r₁ r₂

/-- Free-model evaluation in the first source sort evaluates its coefficient function. -/
@[simp] theorem evHom.pairing_apply_g₁ (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (xs : List G₁) (ys : List G₂) (zs : List Gₜ) (r : Coeffs F) :
    (evHom.pairing e xs ys zs).toFun .g₁ r = evRepr xs r := by rfl

/-- Free-model evaluation in the second source sort evaluates its coefficient function. -/
@[simp] theorem evHom.pairing_apply_g₂ (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (xs : List G₁) (ys : List G₂) (zs : List Gₜ) (r : Coeffs F) :
    (evHom.pairing e xs ys zs).toFun .g₂ r = evRepr ys r := by rfl

/-- Free-model evaluation in the target sort evaluates linear and paired coefficients. -/
@[simp] theorem evHom.pairing_apply_gₜ (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (xs : List G₁) (ys : List G₂) (zs : List Gₜ) (r : CoeffsT F) :
    (evHom.pairing e xs ys zs).toFun .gₜ r = evReprT e xs ys zs r := by rfl

/-- A given element is the value of its own basis representation; past the end of the list both
sides are zero. -/
theorem evRepr_single {G : Type} [AddCommMonoid G] [Module F G] (xs : List G) (i : Handle) :
    evRepr (F := F) xs (Pi.single i 1) = xs.getD i 0 := by
  simp +contextual [evRepr_apply, Pi.single_apply]

end Pairing

section Evaluation

variable {F : Type} [CommSemiring F] {G₁ G₂ Gₜ : Type} [AddCommMonoid G₁] [AddCommMonoid G₂]
  [AddCommMonoid Gₜ] [Module F G₁] [Module F G₂] [Module F Gₜ]

/-- Evaluate a polynomial at `x` and scale a fixed element by the value. -/
noncomputable def evalAt {ι G : Type} [AddCommMonoid G] [Module F G] (g : G) (x : ι → F) :
    MvPolynomial ι F →ₗ[F] G :=
  (LinearMap.toSpanSingleton F G g).comp (MvPolynomial.aeval x).toLinearMap

/-- Polynomial evaluation scales the chosen module element by its value at the point. -/
theorem evalAt_apply {ι G : Type} [AddCommMonoid G] [Module F G] (g : G) (x : ι → F)
    (P : MvPolynomial ι F) : evalAt g x P = MvPolynomial.eval x P • g := by
  simp [evalAt, LinearMap.toSpanSingleton_apply, MvPolynomial.aeval_eq_eval]

/-- Evaluating at `x` and scaling the generators is a morphism from the symbolic model to the
real model: the hidden-real run on polynomials is the real run on their values. -/
noncomputable def evalHom.pairing {ι : Type} (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (x : ι → F) : (symbolic F pairingSig ι).Hom (pairingReal e) where
  toFun
    | .g₁ => (evalAt g₁ x : MvPolynomial ι F →ₗ[F] G₁)
    | .g₂ => (evalAt g₂ x : MvPolynomial ι F →ₗ[F] G₂)
    | .gₜ => (evalAt (e g₁ g₂) x : MvPolynomial ι F →ₗ[F] Gₜ)
  map_lin o := o.elim
  map_bil _ P Q := by
    change evalAt (e g₁ g₂) x (P * Q) = e (evalAt g₁ x P) (evalAt g₂ x Q)
    simp only [evalAt_apply, map_mul, mul_smul, map_smul, LinearMap.smul_apply]
    rw [smul_comm]

/-- Symbolic evaluation in the first source sort scales the first chosen element. -/
@[simp] theorem evalHom.pairing_apply_g₁ {ι : Type} (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (g₁ : G₁) (g₂ : G₂) (x : ι → F) (P : MvPolynomial ι F) :
    (evalHom.pairing e g₁ g₂ x).toFun .g₁ P = evalAt g₁ x P := by rfl

/-- Symbolic evaluation in the second source sort scales the second chosen element. -/
@[simp] theorem evalHom.pairing_apply_g₂ {ι : Type} (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (g₁ : G₁) (g₂ : G₂) (x : ι → F) (P : MvPolynomial ι F) :
    (evalHom.pairing e g₁ g₂ x).toFun .g₂ P = evalAt g₂ x P := by rfl

/-- Symbolic evaluation in the target sort scales the pairing of the chosen elements. -/
@[simp] theorem evalHom.pairing_apply_gₜ {ι : Type} (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (g₁ : G₁) (g₂ : G₂) (x : ι → F) (P : MvPolynomial ι F) :
    (evalHom.pairing e g₁ g₂ x).toFun .gₜ P = evalAt (e g₁ g₂) x P := by rfl

end Evaluation

/-! ## Discrete models and tracking products -/

/-- The model of independent modules, with no structure maps. -/
@[expose] def Model.discrete {F : Type} [CommSemiring F] {S : Type} (G : S → Type)
    [∀ s, AddCommMonoid (G s)] [∀ s, Module F (G s)] : Model F (discreteSig S) G where
  lin o := o.elim
  bil o := o.elim

/-- The model of a single module. -/
@[expose] def Model.group {F : Type} [CommSemiring F] (G : Type)
    [AddCommMonoid G] [Module F G] :
    Model F groupSig (fun _ => G) := Model.discrete (fun _ => G)

/-- Forgetting a model along a sort map out of `discreteSig` gives the discrete model of the image
modules: the model with every structure map forgotten. -/
theorem Model.comap_discrete {F S T : Type} [CommSemiring F] {τ : Sig T} {W : T → Type}
    [∀ t, AddCommMonoid (W t)] [∀ t, Module F (W t)] (g : S → T) (N : Model F τ W) :
    N.comap (Sig.Hom.discrete g τ) = Model.discrete fun s => W (g s) := by
  cases N.comap (Sig.Hom.discrete g τ) with
  | mk lin bil => congr <;> funext o <;> exact o.elim

section Restriction

variable {F S T : Type} [CommSemiring F] [DecidableEq S] [DecidableEq T] {τ : Sig T}
  {W U : T → Type} [∀ t, AddCommMonoid (W t)] [∀ t, Module F (W t)] [∀ t, DecidableEq (U t)]

/-- **Computations without structure maps run in any model.** A `discreteSig S` computation,
renamed along an injective sort map `g` and run in a `τ`-model, read at the image sorts, is the
run in the discrete model of the image modules. -/
theorem runGen_mapLens_discrete (g : S → T) (hg : Function.Injective g) (N : Model F τ W)
    (obs : (t : T) → W t → U t) {α : Type} (oa : OracleComp (genSpec F (discreteSig S)) α)
    (tbl : Tbl W) :
    Prod.map id (fun tbl s => tbl (g s)) <$>
        runGen N obs (oa.mapLens ((Sig.Hom.discrete g τ).lens F unifSpec)) tbl =
      runGen (Model.discrete fun s => W (g s)) (fun s => obs (g s)) oa fun s => tbl (g s) := by
  have h := runGen_mapLens (Sig.Hom.discrete g τ) hg N obs oa tbl
  rwa [Model.comap_discrete] at h

/-- **One-group computations run at a sort of any model.** A `groupSig` computation, renamed to
the sort `t` of a `τ`-model (for example a source or the target sort of a pairing model) and read
at `t`, is the one-group run in the module of `t`. -/
theorem runGen_mapLens_group (t : T) (N : Model F τ W) (obs : (t : T) → W t → U t) {α : Type}
    (oa : OracleComp (genSpec F groupSig) α) (tbl : Tbl W) :
    Prod.map id (fun tbl _ => tbl t) <$>
        runGen N obs (oa.mapLens ((Sig.Hom.discrete (fun _ => t) τ).lens F unifSpec)) tbl =
      runGen (Model.group (W t)) (fun _ => obs t) oa fun _ => tbl t :=
  runGen_mapLens_discrete (fun _ => t) (fun _ _ _ => rfl) N obs oa tbl

end Restriction

/-- Free representations for independent sorts. -/
@[expose] def free.discrete (F S : Type) [CommSemiring F] :
    Model F (discreteSig S) (fun _ => Coeffs F) := Model.discrete _

/-- Free representations for a single group. -/
@[expose] def free.group (F : Type) [CommSemiring F] :
    Model F groupSig (fun _ => Coeffs F) := free.discrete F Unit

/-- Evaluation of free representations in independent modules. -/
def evHom.discrete {F S : Type} [CommSemiring F] {G : S → Type}
    [∀ s, AddCommMonoid (G s)] [∀ s, Module F (G s)] (xs : (s : S) → List (G s)) :
    (free.discrete F S).Hom (Model.discrete G) where
  toFun s := evRepr (xs s)
  map_lin o := o.elim
  map_bil o := o.elim

/-- Polynomial evaluation at a point in each independent module. -/
noncomputable def evalHom.discrete {F S ι : Type} [CommSemiring F] {G : S → Type}
    [∀ s, AddCommMonoid (G s)] [∀ s, Module F (G s)] (g : (s : S) → G s) (x : ι → F) :
    (symbolic F (discreteSig S) ι).Hom (Model.discrete G) where
  toFun s := evalAt (g s) x
  map_lin o := o.elim
  map_bil o := o.elim

/-- Evaluation of a discrete free model acts independently in each sort. -/
@[simp] theorem evHom.discrete_apply {F S : Type} [CommSemiring F] {G : S → Type}
    [∀ s, AddCommMonoid (G s)] [∀ s, Module F (G s)] (xs : (s : S) → List (G s))
    (s : S) (r : Coeffs F) : (evHom.discrete xs).toFun s r = evRepr (xs s) r := by rfl

/-- Symbolic evaluation in each discrete sort scales its chosen element. -/
@[simp] theorem evalHom.discrete_apply {F S ι : Type} [CommSemiring F] {G : S → Type}
    [∀ s, AddCommMonoid (G s)] [∀ s, Module F (G s)] (g : (s : S) → G s) (x : ι → F)
    (s : S) (P : MvPolynomial ι F) :
    (evalHom.discrete g x).toFun s P = evalAt (g s) x P := by rfl

/-- Track a representation alongside every element of an independent module. -/
@[expose] def tracking {F S : Type} [CommSemiring F] {G : S → Type}
    [∀ s, AddCommMonoid (G s)] [∀ s, Module F (G s)] (M : Model F (discreteSig S) G) :
    Model F (discreteSig S) (fun s => Coeffs F × G s) := (free.discrete F S).prod M

/-- Tracking in one group. -/
@[expose] def tracking.group {F G : Type} [CommSemiring F] [AddCommMonoid G] [Module F G]
    (M : Model F groupSig (fun _ => G)) : Model F groupSig (fun _ => Coeffs F × G) :=
  tracking M

/-- Tracking source and target representations in a pairing model. -/
@[expose] def tracking.pairing {F G₁ G₂ Gₜ : Type} [CommSemiring F]
    [AddCommMonoid G₁] [AddCommMonoid G₂] [AddCommMonoid Gₜ]
    [Module F G₁] [Module F G₂] [Module F Gₜ] (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) :=
  (free.pairing F).prod (pairingReal e)

/-- Forgetting representations commutes with a generic run on independent sorts. -/
theorem runGen_tracking_map_snd {F S : Type} [CommSemiring F] [DecidableEq S]
    {G : S → Type} [∀ s, AddCommMonoid (G s)] [∀ s, Module F (G s)]
    [∀ s, DecidableEq (G s)] (M : Model F (discreteSig S) G) {α : Type}
    (oa : OracleComp (genSpec F (discreteSig S)) α) (tbl : Tbl (fun s => Coeffs F × G s)) :
    Prod.map id (mapTbl fun _ => Prod.snd) <$> runGen (tracking M) (fun _ => Prod.snd) oa tbl =
      runGen M (fun _ => id) oa (mapTbl (fun _ => Prod.snd) tbl) :=
  runGen_prod_snd (free.discrete F S) M oa tbl

/-- Forgetting representations commutes with a generic pairing run. -/
theorem runGen_tracking_map_snd.pairing {F G₁ G₂ Gₜ : Type} [CommSemiring F]
    [AddCommMonoid G₁] [AddCommMonoid G₂] [AddCommMonoid Gₜ]
    [Module F G₁] [Module F G₂] [Module F Gₜ]
    [DecidableEq G₁] [DecidableEq G₂] [DecidableEq Gₜ]
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) {α : Type}
    (oa : OracleComp (genSpec F pairingSig) α)
    (tbl : Tbl (fun s => PFam (Coeffs F) (Coeffs F) (CoeffsT F) s × PFam G₁ G₂ Gₜ s)) :
    Prod.map id (mapTbl fun _ => Prod.snd) <$>
        runGen (tracking.pairing e) (fun _ => Prod.snd) oa tbl =
      runGen (pairingReal e) (fun _ => id) oa (mapTbl (fun _ => Prod.snd) tbl) :=
  runGen_prod_snd (free.pairing F) (pairingReal e) oa tbl

end GroupModel
