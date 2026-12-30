/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.GroupModel.Oracle
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection
public import VCVio.OracleComp.MapLens
import VCVio.OracleComp.SimSemantics.StateT.PreservesInv

/-!
# Transport of group-model runs along morphisms

Model morphisms transport runs (`run_map`). Maps of signatures injective on sorts restrict them:
the renamed computation run in a model of the target signature, with its final table read at the
image sorts, is the original computation run in the forgotten model (`run_mapLens`,
`runGen_mapLens`). In a generic run, the tables of the other sorts do not change
(`runGen_mapLens_apply_of_notMem_range`).
-/

public section

open OracleComp OracleSpec

namespace GroupModel

section Projection

variable {F : Type} [CommSemiring F] {S : Type} [DecidableEq S] {σ : Sig S} {V W U : S → Type}
  [∀ s, AddCommMonoid (V s)] [∀ s, Module F (V s)]
  [∀ s, AddCommMonoid (W s)] [∀ s, Module F (W s)]

/-- Model morphisms transport runs when the game handlers transport the shared table. -/
theorem run_map [∀ s, DecidableEq (U s)] {M : Model F σ V} {N : Model F σ W} (φ : M.Hom N)
    (obs : (s : S) → W s → U s)
    {m : Type → Type} [Monad m] [LawfulMonad m] {ι : Type} {Γ : OracleSpec ι}
    (game₁ : QueryImpl Γ (StateT (Tbl V) m))
    (game₂ : QueryImpl Γ (StateT (Tbl W) m))
    (hgame : ∀ t tbl, Prod.map id (mapTbl fun s => φ.toFun s) <$> (game₁ t).run tbl =
      (game₂ t).run (mapTbl (fun s => φ.toFun s) tbl))
    {α : Type} (oa : OracleComp (spec F σ + Γ) α) (tbl : Tbl V) :
    Prod.map id (mapTbl fun s => φ.toFun s) <$> run M (fun s => obs s ∘ φ.toFun s) game₁ oa tbl =
      run N obs game₂ oa (mapTbl (fun s => φ.toFun s) tbl) := by
  unfold run
  refine OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ (mapTbl fun s => φ.toFun s) ?_ oa tbl
  intro t s
  rcases t with q | n
  · cases q
    case eq s' a b =>
      simp only [QueryImpl.add_apply_inl, impl_apply, Function.comp_apply, StateT.run_bind,
        StateT.run_get, pure_bind, lookup_mapTbl]
      exact map_pure _ _
    all_goals
      simp only [QueryImpl.add_apply_inl, impl_apply, push, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, StateT.run]
      change Prod.map (id : Handle → Handle) (mapTbl fun s => φ.toFun s) <$>
        (pure _ : m (Handle × Tbl V)) = (pure _ : m (Handle × Tbl W))
      simp only [map_pure, Prod.map, id_eq, mapTbl_append, lookup_mapTbl, map_add, map_smul,
        φ.map_lin, φ.map_bil, mapTbl, List.length_map]
  · exact hgame n s

/-- Projection of a generic run along a model morphism. -/
theorem runGen_map [∀ s, DecidableEq (U s)] {M : Model F σ V} {N : Model F σ W}
    (φ : M.Hom N) (obs : (s : S) → W s → U s) {α : Type}
    (oa : OracleComp (genSpec F σ) α) (tbl : Tbl V) :
    Prod.map id (mapTbl fun s => φ.toFun s) <$> runGen M (fun s => obs s ∘ φ.toFun s) oa tbl =
      runGen N obs oa (mapTbl (fun s => φ.toFun s) tbl) := by
  apply run_map
  intro t tbl
  simp

/-- The handler depends on the observation only through the equalities it induces. Two
observations with the same equalities give the same handler, hence the same run. -/
theorem impl_congr {U' : S → Type} [∀ s, DecidableEq (U s)] [∀ s, DecidableEq (U' s)]
    (M : Model F σ V) (obs : (s : S) → V s → U s) (obs' : (s : S) → V s → U' s)
    (h : ∀ s x y, obs s x = obs s y ↔ obs' s x = obs' s y) (m : Type → Type) [Monad m] :
    impl M obs m = impl M obs' m := by
  ext t : 1
  cases t with
  | eq s a b => simp [impl_apply, h]
  | _ => rfl

/-- A generic run in a product model, observed through the second component, projects to the run
in the second factor. -/
theorem runGen_prod_snd [∀ s, DecidableEq (W s)] (M : Model F σ V) (N : Model F σ W) {α : Type}
    (oa : OracleComp (genSpec F σ) α) (tbl : Tbl fun s => V s × W s) :
    Prod.map id (mapTbl fun _ => Prod.snd) <$> runGen (M.prod N) (fun _ => Prod.snd) oa tbl =
      runGen N (fun _ => id) oa (mapTbl (fun _ => Prod.snd) tbl) := by
  have hsnd : (fun s => ⇑((Model.Hom.snd M N).toFun s)) = (fun _ => Prod.snd) :=
    funext₂ fun _ _ => Model.Hom.snd_apply M N _ _
  simpa only [hsnd, Function.comp_def, id_eq] using
    runGen_map (Model.Hom.snd M N) (fun _ => id) oa tbl

/-- The kernel lemma. If two tables are the images of one table under morphisms that identify
the same pairs of elements, the two generic runs are the same computation of outputs. Uniform
sampling does not touch the table. -/
theorem runGen_fst_eq_of_kernel_eq {K : S → Type} [∀ s, AddCommMonoid (K s)] [∀ s, Module F (K s)]
    [∀ s, DecidableEq (V s)] [∀ s, DecidableEq (W s)]
    {L : Model F σ K} {M : Model F σ V} {N : Model F σ W} (φ : L.Hom M) (ψ : L.Hom N)
    (h : ∀ s x y, φ.toFun s x = φ.toFun s y ↔ ψ.toFun s x = ψ.toFun s y)
    {α : Type} (oa : OracleComp (genSpec F σ) α) (tbl : Tbl K) :
    Prod.fst <$> runGen M (fun _ => id) oa (mapTbl (fun s => φ.toFun s) tbl) =
      Prod.fst <$> runGen N (fun _ => id) oa (mapTbl (fun s => ψ.toFun s) tbl) := by
  rw [← runGen_map φ (fun _ => id), ← runGen_map ψ (fun _ => id)]
  simp only [Functor.map_map]
  unfold runGen run
  rw [impl_congr L (fun s => id ∘ φ.toFun s) (fun s => id ∘ ψ.toFun s) (by simpa using h)]
  rfl

end Projection

/-! ## Restriction along maps of signatures -/

section Restriction

variable {F : Type} [CommSemiring F] {S T : Type} [DecidableEq S] [DecidableEq T] {σ : Sig S}
  {τ : Sig T} {W U : T → Type} [∀ t, AddCommMonoid (W t)] [∀ t, Module F (W t)]
  [∀ t, DecidableEq (U t)]

/-- Reading a table at the image sorts turns an append at an image sort into an append at its
preimage, for a sort map that is injective. -/
private theorem map_run_push (f : σ.Hom τ) (hf : Function.Injective f.sort)
    {m : Type → Type} [Monad m] [LawfulMonad m] {s : S} {t : T} (e : f.sort s = t) (v : W t)
    (tbl : Tbl W) :
    Prod.map id (fun tbl s => tbl (f.sort s)) <$> (push t v : StateT (Tbl W) m Handle).run tbl =
      (push s (LinearEquiv.cast (R := F) (M := W) e.symm v) :
        StateT (Tbl fun s => W (f.sort s)) m Handle).run fun s => tbl (f.sort s) := by
  subst e
  change Prod.map id _ <$> (pure _ : m (Handle × Tbl W)) = (pure _ : m _)
  rw [map_pure]
  simp only [Prod.map, id_eq, append]
  rw [Function.update_comp_eq_of_injective' tbl hf]
  rfl

omit [DecidableEq S] [DecidableEq T] in
/-- A lookup at an image sort is the cast lookup at its preimage in the table read at the image
sorts. -/
private theorem lookup_eq_cast (f : σ.Hom τ) {s : S} {t : T} (e : f.sort s = t) (tbl : Tbl W)
    (a : Handle) :
    lookup tbl t a =
      LinearEquiv.cast (R := F) (M := W) e (lookup (fun s => tbl (f.sort s)) s a) := by
  subst e
  rfl

/-- **Restriction along a map of signatures injective on sorts.** Running the renamed computation
in a `τ`-model and reading its final table at the image sorts is running the original computation
in the forgotten model on the tables of the image sorts, when the game handler on the full table,
read at the image sorts, is the handler on the image tables. -/
theorem run_mapLens (f : σ.Hom τ) (hf : Function.Injective f.sort) (N : Model F τ W)
    (obs : (t : T) → W t → U t) {m : Type → Type} [Monad m] [LawfulMonad m] {ι : Type}
    {Γ : OracleSpec ι} (game₁ : QueryImpl Γ (StateT (Tbl W) m))
    (game₂ : QueryImpl Γ (StateT (Tbl fun s => W (f.sort s)) m))
    (hgame : ∀ t tbl, Prod.map id (fun tbl s => tbl (f.sort s)) <$> (game₁ t).run tbl =
      (game₂ t).run fun s => tbl (f.sort s))
    {α : Type} (oa : OracleComp (spec F σ + Γ) α) (tbl : Tbl W) :
    Prod.map id (fun tbl s => tbl (f.sort s)) <$> run N obs game₁ (oa.mapLens (f.lens F Γ)) tbl =
      run (N.comap f) (fun s => obs (f.sort s)) game₂ oa fun s => tbl (f.sort s) := by
  unfold run
  rw [OracleComp.simulateQ_mapLens]
  refine OracleComp.map_run_simulateQ_eq_of_query_map_eq (m := m) _ _ (fun tbl s => tbl (f.sort s))
    ?_ oa tbl
  rintro (q | n) tbl <;> simp only [QueryImpl.comapLens_apply]
  · cases q <;> erw [id_map]
    case eq s a b =>
      change Prod.map id (fun tbl s => tbl (f.sort s)) <$>
        (impl N obs m (.eq (f.sort s) a b)).run tbl = _
      simp only [QueryImpl.add_apply_inl, impl_apply, StateT.run_bind, StateT.run_get, pure_bind]
      exact map_pure (f := m) _ _
    case add s a b => exact map_run_push (F := F) (m := m) f hf rfl _ tbl
    case smul s c a => exact map_run_push (F := F) (m := m) f hf rfl _ tbl
    case lin o a =>
      refine (map_run_push (F := F) (m := m) f hf (f.map_ltgt o) _ tbl).trans ?_
      change _ = (push (V := fun s => W (f.sort s)) (σ.ltgt o)
        ((N.comap f).lin o (lookup (fun s => tbl (f.sort s)) (σ.lsrc o) a))).run _
      rw [Model.comap_lin_apply, lookup_eq_cast (F := F) f (f.map_lsrc o)]
    case bil o a b =>
      refine (map_run_push (F := F) (m := m) f hf (f.map_tgt o) _ tbl).trans ?_
      change _ = (push (V := fun s => W (f.sort s)) (σ.tgt o)
        ((N.comap f).bil o (lookup (fun s => tbl (f.sort s)) (σ.src₁ o) a)
          (lookup (fun s => tbl (f.sort s)) (σ.src₂ o) b))).run _
      rw [Model.comap_bil_apply, lookup_eq_cast (F := F) f (f.map_src₁ o),
        lookup_eq_cast (F := F) f (f.map_src₂ o)]
  · erw [id_map]
    exact hgame n tbl

/-- **Restriction of generic runs along a map of signatures injective on sorts.** The renamed
generic run in a `τ`-model, read at the image sorts, is the generic run in the forgotten model on
the tables of the image sorts. -/
theorem runGen_mapLens (f : σ.Hom τ) (hf : Function.Injective f.sort) (N : Model F τ W)
    (obs : (t : T) → W t → U t) {α : Type} (oa : OracleComp (genSpec F σ) α) (tbl : Tbl W) :
    Prod.map id (fun tbl s => tbl (f.sort s)) <$>
        runGen N obs (oa.mapLens (f.lens F unifSpec)) tbl =
      runGen (N.comap f) (fun s => obs (f.sort s)) oa fun s => tbl (f.sort s) := by
  apply run_mapLens f hf
  intro t tbl
  simp

omit [DecidableEq S] in
/-- A renamed generic run leaves the table of every sort outside the image of the sort map
unchanged. This needs no injectivity. -/
theorem runGen_mapLens_apply_of_notMem_range (f : σ.Hom τ) (N : Model F τ W)
    (obs : (t : T) → W t → U t) {α : Type} (oa : OracleComp (genSpec F σ) α) (tbl : Tbl W)
    (z : α × Tbl W) (hz : z ∈ support (runGen N obs (oa.mapLens (f.lens F unifSpec)) tbl))
    (t : T) (ht : t ∉ Set.range f.sort) : z.2 t = tbl t := by
  unfold runGen run at hz
  rw [OracleComp.simulateQ_mapLens] at hz
  refine simulateQ_run_preservesInv _ (fun tbl' => ∀ t ∉ Set.range f.sort, tbl' t = tbl t) ?_ oa
    tbl (fun _ _ => rfl) z hz t ht
  have hpush : ∀ (tbl' : Tbl W) (u : T) (v : W u) (hu : u ∈ Set.range f.sort)
      (h : ∀ t ∉ Set.range f.sort, tbl' t = tbl t) (t : T), t ∉ Set.range f.sort →
      append tbl' u v t = tbl t := by
    intro tbl' u v hu h t ht
    rw [append, Function.update_of_ne (by rintro rfl; exact ht hu)]
    exact h t ht
  rintro (q | n) tbl' h w hw
  · cases q <;> change w ∈ support (pure _ : ProbComp _) at hw <;>
      rw [support_pure, Set.mem_singleton_iff] at hw <;> subst hw
    case eq => exact h
    case add s _ _ | smul s _ _ => exact hpush tbl' _ _ ⟨s, rfl⟩ h
    case lin o _ => exact hpush tbl' _ _ ⟨_, f.map_ltgt o⟩ h
    case bil o _ _ => exact hpush tbl' _ _ ⟨_, f.map_tgt o⟩ h
  · simp only [QueryImpl.comapLens_apply, Sig.Hom.lens, PFunctor.Lens.sumMap, Sum.map_inr,
      PFunctor.Lens.id, QueryImpl.add_apply_inr] at hw
    obtain ⟨y, rfl⟩ : ∃ y, (y, tbl') = w := by simpa using hw
    exact h

end Restriction

end GroupModel
