/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.OracleComp.OracleComp
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Prod

/-!
# Sorted group signatures and models

A signature names the sorts of a group setting and its linear and bilinear structure maps; a
model interprets each sort as a module and each structure map as a linear or bilinear map. A
generic computation refers to group elements by handles (`Handle := ℕ`), positions in the table
of one sort. Handles carry no sort, as in Maurer's register model of generic computation
(Maurer, *Abstract Models of Computation in Cryptography*, IMA 2005): each query names the sort
it reads. A map of signatures (`Sig.Hom`) sends sorts to sorts and structure maps to structure
maps compatibly, and `Model.comap` forgets a model of its target to a model of its source.
-/

public section

open OracleComp OracleSpec

namespace GroupModel

/-- A handle is a position in the table of its sort. -/
abbrev Handle := ℕ

/-- A signature over sorts `S`: the names of the linear and bilinear structure maps and their
sorts. -/
structure Sig (S : Type) where
  /-- Names of linear structure maps. -/
  Lin : Type
  /-- Source sort of each linear map. -/
  lsrc : Lin → S
  /-- Target sort of each linear map. -/
  ltgt : Lin → S
  /-- Names of bilinear structure maps. -/
  Bil : Type
  /-- First source sort of each bilinear map. -/
  src₁ : Bil → S
  /-- Second source sort of each bilinear map. -/
  src₂ : Bil → S
  /-- Target sort of each bilinear map. -/
  tgt : Bil → S

/-- Queries: the module operations and equality in each sort, and each structure map. -/
inductive Query (F : Type) {S : Type} (σ : Sig S) : Type
  | add (s : S) (a b : Handle)
  | smul (s : S) (c : F) (a : Handle)
  | eq (s : S) (a b : Handle)
  | lin (o : σ.Lin) (a : Handle)
  | bil (o : σ.Bil) (a b : Handle)

/-- Answer types for the sorted group queries. -/
@[expose] def spec (F : Type) {S : Type} (σ : Sig S) : OracleSpec (Query F σ)
  | .add _ _ _ => Handle
  | .smul _ _ _ => Handle
  | .eq _ _ _ => Bool
  | .lin _ _ => Handle
  | .bil _ _ _ => Handle

/-- A model of a signature: a module per sort and a map per structure map. -/
structure Model (F : Type) [CommSemiring F] {S : Type} (σ : Sig S) (V : S → Type)
    [∀ s, AddCommMonoid (V s)] [∀ s, Module F (V s)] where
  /-- Interpretation of each linear structure map. -/
  lin : (o : σ.Lin) → V (σ.lsrc o) →ₗ[F] V (σ.ltgt o)
  /-- Interpretation of each bilinear structure map. -/
  bil : (o : σ.Bil) → V (σ.src₁ o) →ₗ[F] V (σ.src₂ o) →ₗ[F] V (σ.tgt o)

/-- A morphism of models: a linear map per sort that commutes with the structure maps. -/
@[ext]
structure Model.Hom {F : Type} [CommSemiring F] {S : Type} {σ : Sig S} {V W : S → Type}
    [∀ s, AddCommMonoid (V s)] [∀ s, Module F (V s)]
    [∀ s, AddCommMonoid (W s)] [∀ s, Module F (W s)]
    (M : Model F σ V) (N : Model F σ W) where
  /-- Linear component of the morphism at each sort. -/
  toFun : (s : S) → V s →ₗ[F] W s
  /-- Compatibility with the linear structure maps. -/
  map_lin : ∀ o x, toFun (σ.ltgt o) (M.lin o x) = N.lin o (toFun _ x)
  /-- Compatibility with the bilinear structure maps. -/
  map_bil : ∀ o x y, toFun (σ.tgt o) (M.bil o x y) = N.bil o (toFun _ x) (toFun _ y)

section Models

variable {F : Type} [CommSemiring F] {S : Type} {σ : Sig S} {V W X : S → Type}
    [∀ s, AddCommMonoid (V s)] [∀ s, Module F (V s)]
    [∀ s, AddCommMonoid (W s)] [∀ s, Module F (W s)]
    [∀ s, AddCommMonoid (X s)] [∀ s, Module F (X s)]

/-- Identity morphism of a model. -/
def Model.Hom.id (M : Model F σ V) : M.Hom M where
  toFun _ := LinearMap.id
  map_lin _ _ := by rfl
  map_bil _ _ _ := by rfl

/-- Composition of model morphisms. -/
def Model.Hom.comp {L : Model F σ V} {M : Model F σ W} {N : Model F σ X}
    (ψ : M.Hom N) (φ : L.Hom M) : L.Hom N where
  toFun s := (ψ.toFun s).comp (φ.toFun s)
  map_lin o x := by simp [φ.map_lin, ψ.map_lin]
  map_bil o x y := by simp [φ.map_bil, ψ.map_bil]

/-- Componentwise product of two models. -/
def Model.prod (M : Model F σ V) (N : Model F σ W) :
    Model F σ (fun s => V s × W s) where
  lin o := (M.lin o).prodMap (N.lin o)
  bil o :=
    { toFun := fun x => ((M.bil o x.1).comp (LinearMap.fst F _ _)).prod
        ((N.bil o x.2).comp (LinearMap.snd F _ _))
      map_add' := by intros; ext <;> simp
      map_smul' := by intros; ext <;> simp }

/-- First projection from a product model. -/
def Model.Hom.fst (M : Model F σ V) (N : Model F σ W) : (M.prod N).Hom M where
  toFun _ := LinearMap.fst F _ _
  map_lin _ _ := by rfl
  map_bil _ _ _ := by rfl

/-- Second projection from a product model. -/
def Model.Hom.snd (M : Model F σ V) (N : Model F σ W) : (M.prod N).Hom N where
  toFun _ := LinearMap.snd F _ _
  map_lin _ _ := by rfl
  map_bil _ _ _ := by rfl

/-- Composing with the identity on the left does nothing. -/
@[simp] theorem Model.Hom.id_comp {M : Model F σ V} {N : Model F σ W} (φ : M.Hom N) :
    (Model.Hom.id N).comp φ = φ :=
  Model.Hom.ext (funext fun _ => LinearMap.id_comp _)

/-- Composing with the identity on the right does nothing. -/
@[simp] theorem Model.Hom.comp_id {M : Model F σ V} {N : Model F σ W} (φ : M.Hom N) :
    φ.comp (Model.Hom.id M) = φ :=
  Model.Hom.ext (funext fun _ => LinearMap.comp_id _)

/-- Composition of model morphisms is associative. -/
theorem Model.Hom.comp_assoc {K : S → Type} [∀ s, AddCommMonoid (K s)] [∀ s, Module F (K s)]
    {L : Model F σ V} {M : Model F σ W} {N : Model F σ X} {P : Model F σ K}
    (χ : N.Hom P) (ψ : M.Hom N) (φ : L.Hom M) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) :=
  Model.Hom.ext (funext fun _ => LinearMap.comp_assoc _ _ _)

/-- The identity morphism acts as the identity at each sort. -/
@[simp] theorem Model.Hom.id_apply (M : Model F σ V) (s : S) (x : V s) :
    (Model.Hom.id M).toFun s x = x := by rfl

/-- Composition acts by composing the component maps. -/
@[simp] theorem Model.Hom.comp_apply {L : Model F σ V} {M : Model F σ W}
    {N : Model F σ X} (ψ : M.Hom N) (φ : L.Hom M) (s : S) (x : V s) :
    (ψ.comp φ).toFun s x = ψ.toFun s (φ.toFun s x) := by rfl

/-- The first projection selects the first component at each sort. -/
@[simp] theorem Model.Hom.fst_apply (M : Model F σ V) (N : Model F σ W)
    (s : S) (x : V s × W s) : (Model.Hom.fst M N).toFun s x = x.1 := by rfl

/-- The second projection selects the second component at each sort. -/
@[simp] theorem Model.Hom.snd_apply (M : Model F σ V) (N : Model F σ W)
    (s : S) (x : V s × W s) : (Model.Hom.snd M N).toFun s x = x.2 := by rfl

/-- Linear structure maps act componentwise in a product model. -/
@[simp] theorem Model.prod_lin_apply (M : Model F σ V) (N : Model F σ W)
    (o : σ.Lin) (x : V (σ.lsrc o) × W (σ.lsrc o)) :
    (M.prod N).lin o x = (M.lin o x.1, N.lin o x.2) := by rfl

/-- Bilinear structure maps act componentwise in a product model. -/
@[simp] theorem Model.prod_bil_apply (M : Model F σ V) (N : Model F σ W)
    (o : σ.Bil) (x : V (σ.src₁ o) × W (σ.src₁ o))
    (y : V (σ.src₂ o) × W (σ.src₂ o)) :
    (M.prod N).bil o x y = (M.bil o x.1 y.1, N.bil o x.2 y.2) := by rfl

end Models

/-- A map of signatures: a map of sorts and maps of the linear and bilinear names, such that the
sort map sends the source and target sorts of each name to the source and target sorts of its
image. -/
structure Sig.Hom {S T : Type} (σ : Sig S) (τ : Sig T) where
  /-- Image of each sort. -/
  sort : S → T
  /-- Image of each linear structure map. -/
  lin : σ.Lin → τ.Lin
  /-- Image of each bilinear structure map. -/
  bil : σ.Bil → τ.Bil
  /-- Compatibility with the source sorts of the linear maps. -/
  map_lsrc : ∀ o, sort (σ.lsrc o) = τ.lsrc (lin o)
  /-- Compatibility with the target sorts of the linear maps. -/
  map_ltgt : ∀ o, sort (σ.ltgt o) = τ.ltgt (lin o)
  /-- Compatibility with the first source sorts of the bilinear maps. -/
  map_src₁ : ∀ o, sort (σ.src₁ o) = τ.src₁ (bil o)
  /-- Compatibility with the second source sorts of the bilinear maps. -/
  map_src₂ : ∀ o, sort (σ.src₂ o) = τ.src₂ (bil o)
  /-- Compatibility with the target sorts of the bilinear maps. -/
  map_tgt : ∀ o, sort (σ.tgt o) = τ.tgt (bil o)

section Comap

variable {F : Type} [CommSemiring F] {S T : Type} {σ : Sig S} {τ : Sig T} {W : T → Type}
    [∀ t, AddCommMonoid (W t)] [∀ t, Module F (W t)]

/-- The model forgotten along a map of signatures `f`: sort `s` is the module of `f.sort s`, and
each structure map is its image under `f`, transported along the compatibility equations of `f`
(`LinearEquiv.cast`). -/
def Model.comap (f : σ.Hom τ) (N : Model F τ W) : Model F σ (fun s => W (f.sort s)) where
  lin o := (LinearEquiv.cast (R := F) (M := W) (f.map_ltgt o).symm).toLinearMap ∘ₗ
    N.lin (f.lin o) ∘ₗ (LinearEquiv.cast (R := F) (M := W) (f.map_lsrc o)).toLinearMap
  bil o := ((N.bil (f.bil o)).compl₁₂
    (LinearEquiv.cast (R := F) (M := W) (f.map_src₁ o)).toLinearMap
    (LinearEquiv.cast (R := F) (M := W) (f.map_src₂ o)).toLinearMap).compr₂
    (LinearEquiv.cast (R := F) (M := W) (f.map_tgt o).symm).toLinearMap

/-- A linear structure map of the forgotten model is the image map composed with the casts along
the compatibility equations. -/
@[simp] theorem Model.comap_lin_apply (f : σ.Hom τ) (N : Model F τ W) (o : σ.Lin)
    (x : W (f.sort (σ.lsrc o))) :
    (N.comap f).lin o x = LinearEquiv.cast (R := F) (M := W) (f.map_ltgt o).symm
      (N.lin (f.lin o) (LinearEquiv.cast (R := F) (M := W) (f.map_lsrc o) x)) := by rfl

/-- A bilinear structure map of the forgotten model is the image map composed with the casts
along the compatibility equations. -/
@[simp] theorem Model.comap_bil_apply (f : σ.Hom τ) (N : Model F τ W) (o : σ.Bil)
    (x : W (f.sort (σ.src₁ o))) (y : W (f.sort (σ.src₂ o))) :
    (N.comap f).bil o x y = LinearEquiv.cast (R := F) (M := W) (f.map_tgt o).symm
      (N.bil (f.bil o) (LinearEquiv.cast (R := F) (M := W) (f.map_src₁ o) x)
        (LinearEquiv.cast (R := F) (M := W) (f.map_src₂ o) y)) := by rfl

end Comap

/-- Independent sorts with no structure maps. -/
@[expose] def discreteSig (S : Type) : Sig S :=
  ⟨Empty, Empty.elim, Empty.elim, Empty, Empty.elim, Empty.elim, Empty.elim⟩

/-- A map of sorts is a map of signatures out of `discreteSig`, which has no structure maps. -/
@[expose] def Sig.Hom.discrete {S T : Type} (g : S → T) (τ : Sig T) : (discreteSig S).Hom τ where
  sort := g
  lin := Empty.elim
  bil := Empty.elim
  map_lsrc o := o.elim
  map_ltgt o := o.elim
  map_src₁ o := o.elim
  map_src₂ o := o.elim
  map_tgt o := o.elim

/-- One group: one sort, no structure map. -/
@[expose] def groupSig : Sig Unit := discreteSig Unit

/-- The sorts of a pairing group. -/
inductive PSort
  | g₁ | g₂ | gₜ
  deriving DecidableEq

/-- The three pairing sorts, listed as source, source, target. -/
instance instFintypePSort : Fintype PSort :=
  ⟨{.g₁, .g₂, .gₜ}, by intro s; cases s <;> simp⟩

/-- Asymmetric pairing without a map between the source groups (Type 3). -/
@[expose] def pairingSig : Sig PSort :=
  ⟨Empty, Empty.elim, Empty.elim, Unit, fun _ => .g₁, fun _ => .g₂, fun _ => .gₜ⟩

/-- Asymmetric pairing with a map from the second source group to the first (Type 2). That the
map is invertible or not is a property of the model, not of the signature. -/
@[expose] def pairingIsoSig : Sig PSort :=
  ⟨Unit, fun _ => .g₂, fun _ => .g₁, Unit, fun _ => .g₁, fun _ => .g₂, fun _ => .gₜ⟩

/-- Symmetric pairing (Type 1): one source sort paired with itself. Symmetry of the pairing is a
property of the model's bilinear map, which the signature does not impose. -/
@[expose] def symmPairingSig : Sig Bool :=
  ⟨Empty, Empty.elim, Empty.elim, Unit, fun _ => false, fun _ => false, fun _ => true⟩

end GroupModel
