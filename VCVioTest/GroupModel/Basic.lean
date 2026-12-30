/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.GroupModel.Projection
public import Mathlib.Data.ZMod.Basic

/-!
# Executable sorted group-model checks

The extra game oracle inserts values into the same table used by the group oracle.
The three-sort example checks linear transport and bilinear multiplication modulo seven, and that
an equality query reads the table of the sort it names. Renaming along a map that merges two sorts
changes the handles a program receives.
-/

public section

open OracleComp OracleSpec GroupModel

namespace GroupModelTest

/-- One-sort model over the field with seven elements. -/
def singleModel : Model (ZMod 7) groupSig (fun _ => ZMod 7) where
  lin := Empty.elim
  bil := Empty.elim

/-- A game query that returns a table handle. -/
abbrev gameSpec : OracleSpec Unit := fun _ => Handle

/-- Insert three into the one-sort table. -/
def singleGame : QueryImpl gameSpec (StateT (Tbl fun _ : Unit => ZMod 7) Id) where
  toFun _ := push () 3

/-- Insert, add, scale, and compare values in one sort. -/
def singleProgram : OracleComp (spec (ZMod 7) groupSig + gameSpec)
    (Handle × Handle × Handle × Bool × Bool) := do
  let g ← (spec (ZMod 7) groupSig + gameSpec).query (.inr ())
  let a ← (spec (ZMod 7) groupSig + gameSpec).query (.inl (.add () 0 g))
  let b ← (spec (ZMod 7) groupSig + gameSpec).query (.inl (.smul () 3 a))
  let same ← (spec (ZMod 7) groupSig + gameSpec).query (.inl (.eq () b 0))
  let different ← (spec (ZMod 7) groupSig + gameSpec).query (.inl (.eq () 0 g))
  pure (g, a, b, same, different)

/-- The one-sort run returns fresh handles and distinguishes unequal values. -/
theorem singleProgram_result :
    (run singleModel (fun _ => id) singleGame singleProgram (fun _ => [1])).1 =
  (1, 2, 3, false, false) := by decide

example : (run singleModel (fun _ => id) singleGame singleProgram (fun _ => [1])).2 () =
  [1, 3, 4, 5] := by decide

/-- A game that clears the table. -/
def clearGame : QueryImpl gameSpec (StateT (Tbl fun _ : Unit => ZMod 7) Id) where
  toFun _ := do set (fun _ : Unit => ([] : List (ZMod 7))); pure 0

/-- A run whose game clears the table does not extend it, so `run_extends` needs its hypothesis
on the game. -/
example : ¬ Tbl.Extends (fun _ => [1]) (run singleModel (fun _ => id) clearGame
    ((spec (ZMod 7) groupSig + gameSpec).query (.inr ())) (fun _ => [1])).2 :=
  fun h => absurd (h ()) (by decide)

/-- Three-sort model with identity transport and field multiplication. -/
def pairingModel : Model (ZMod 7) pairingIsoSig (fun _ => ZMod 7) where
  lin _ := LinearMap.id
  bil _ := LinearMap.mul (ZMod 7) (ZMod 7)

/-- Initial tables for the three pairing sorts. -/
def pairingTable : Tbl (fun _ : PSort => ZMod 7)
  | .g₁ => [2]
  | .g₂ => [3]
  | .gₜ => []

/-- Insert four into the second source sort. -/
def pairingGame :
    QueryImpl gameSpec (StateT (Tbl fun _ : PSort => ZMod 7) Id) where
  toFun _ := push .g₂ 4

/-- Pairing queries together with a table-inserting game oracle. -/
abbrev pairingQueries := spec (ZMod 7) pairingIsoSig + gameSpec

/-- Transport and combine values across the three sorts. -/
def pairingProgram : OracleComp pairingQueries
    (Handle × Handle × Handle × Handle × Handle × Bool) := do
  let g ← pairingQueries.query (.inr ())
  let l ← pairingQueries.query (.inl (.lin () g))
  let a ← pairingQueries.query (.inl (.add .g₁ 0 l))
  let b ← pairingQueries.query (.inl (.smul .g₂ 2 0))
  let p ← pairingQueries.query (.inl (.bil () a b))
  let equal ← pairingQueries.query (.inl (.eq .g₁ a l))
  pure (g, l, a, b, p, equal)

example : (run pairingModel (fun _ => id) pairingGame pairingProgram pairingTable).1 =
  (1, 1, 2, 2, 0, false) := by decide

example : (run pairingModel (fun _ => id) pairingGame pairingProgram pairingTable).2 .g₁ =
  [2, 4, 6] := by decide

example : (run pairingModel (fun _ => id) pairingGame pairingProgram pairingTable).2 .g₂ =
  [3, 4, 6] := by decide

example : (run pairingModel (fun _ => id) pairingGame pairingProgram pairingTable).2 .gₜ =
  [1] := by decide

example : lookup pairingTable .g₁ 99 = 0 := by decide

/-- Compare two distinct handles through the group oracle. -/
def equalityProgram : OracleComp (spec (ZMod 7) groupSig + gameSpec) Bool :=
  (spec (ZMod 7) groupSig + gameSpec).query (.inl (.eq () 0 1))

example : (run singleModel (fun _ => id) singleGame equalityProgram
    (fun _ => [3, 3])).1 = true := by decide

example : (run singleModel (fun _ _ => ()) singleGame equalityProgram
    (fun _ => [1, 3])).1 = true := by decide

/-- An equality query reads the table of the sort it names: handles `0` and `1` hold equal values
in `g₁` and different values in `g₂`. -/
theorem eq_reads_its_sort :
    let tbl : Tbl (fun _ : PSort => ZMod 7) := fun
      | .g₁ => [1, 1]
      | .g₂ => [1, 2]
      | .gₜ => []
    let oa : OracleComp pairingQueries (Bool × Bool) := do
      let e₁ ← pairingQueries.query (.inl (.eq .g₁ 0 1))
      let e₂ ← pairingQueries.query (.inl (.eq .g₂ 0 1))
      pure (e₁, e₂)
    (run pairingModel (fun _ => id) pairingGame oa tbl).1 = (true, false) := by decide

/-- A generic run's coin handler can answer `1`, not only `0`. -/
theorem runGen_coin_support :
    let M : Model (ZMod 7) groupSig (fun _ => ZMod 7) := ⟨Empty.elim, Empty.elim⟩
    let oa : OracleComp (genSpec (ZMod 7) groupSig) (Fin 2) :=
      (genSpec (ZMod 7) groupSig).query (.inr 1)
    ((1 : Fin 2), (fun _ => [])) ∈ support (runGen M (fun _ => id) oa (fun _ => [])) := by
  dsimp only
  simp [runGen, run, QueryImpl.add_apply_inr]

/-- Bilinear queries look up each handle in its corresponding source table. -/
theorem bilinear_argument_order :
    let tbl : Tbl (fun _ : PSort => ZMod 7) := fun
      | .g₁ => [2, 4]
      | .g₂ => [3, 5]
      | .gₜ => []
    let oa : OracleComp pairingQueries Handle := pairingQueries.query (.inl (.bil () 0 1))
    (run pairingModel (fun _ => id) pairingGame oa tbl).2 .gₜ = [3] := by decide

/-! ## Restriction along maps of signatures

The theorem `runGen_mapLens_mergeSorts_ne` evaluates the design note's example: renaming along a
map that merges two sorts changes the handles a program receives, so `runGen_mapLens` needs
injectivity. It fails if a handle stops being a position in the table of its sort, or if
`Sig.Hom.lens` or `Sig.Hom.discrete` stops reducing through an ordinary import. -/

/-- `add` at the sort `false` and then at the sort `true`, from operands at handle `0`. -/
def twoSortProgram : OracleComp (genSpec (ZMod 7) (discreteSig Bool)) (Handle × Handle) := do
  let a ← (genSpec (ZMod 7) (discreteSig Bool)).query (.inl (.add false 0 0))
  let b ← (genSpec (ZMod 7) (discreteSig Bool)).query (.inl (.add true 0 0))
  pure (a, b)

/-- The map of signatures that sends both sorts of `discreteSig Bool` to the one sort. -/
def mergeSorts : (discreteSig Bool).Hom groupSig := Sig.Hom.discrete (fun _ => ()) groupSig

/-- **Injectivity cannot be dropped from `runGen_mapLens`.** From empty tables the program returns
handles `0` and `0`. Renamed along the map that merges its two sorts, it returns `0` and `1`, so the
conclusion of `runGen_mapLens` fails for this map. -/
theorem runGen_mapLens_mergeSorts_ne :
    Prod.map id (fun tbl s => tbl (mergeSorts.sort s)) <$>
        runGen singleModel (fun _ => id)
          (twoSortProgram.mapLens (mergeSorts.lens (ZMod 7) unifSpec)) (fun _ => []) ≠
      runGen (singleModel.comap mergeSorts) (fun _ => id) twoSortProgram
        (fun _ => []) := by
  intro h
  have h₁ : Prod.fst <$> (Prod.map id (fun tbl s => tbl (mergeSorts.sort s)) <$>
      runGen singleModel (fun _ => id)
        (twoSortProgram.mapLens (mergeSorts.lens (ZMod 7) unifSpec)) (fun _ => [])) =
      pure (0, 1) := rfl
  have h₂ : Prod.fst <$> runGen (singleModel.comap mergeSorts) (fun _ => id)
      twoSortProgram (fun _ => []) = pure (0, 0) := rfl
  rw [h] at h₁
  exact absurd ((OracleComp.pure_inj _ _).1 (h₁.symm.trans h₂)) (by decide)

/-! ## Restriction along a map with a structure map

`forgetIso` sends the Type 3 signature into the Type 2 signature: the three sorts and the pairing
are kept, and the source map of `pairingIsoSig` is not in the image. A Type 3 program with an
addition, a scaling and a pairing, renamed into the Type 2 model `pairingModel`, computes the
handles and tables below, and the forgotten model pairs as `pairingModel` does. The evaluation
fails if the pairing branch of `Sig.Hom.lens` sends the query to another name or reads another
sort, and the last example fails if `Model.comap` stops pairing through the casts along the
compatibility equations. -/

/-- The map of signatures from Type 3 into Type 2 that keeps the sorts and the pairing. -/
def forgetIso : pairingSig.Hom pairingIsoSig where
  sort := id
  lin := Empty.elim
  bil := id
  map_lsrc o := o.elim
  map_ltgt o := o.elim
  map_src₁ _ := rfl
  map_src₂ _ := rfl
  map_tgt _ := rfl

/-- An addition in `G₁`, a scaling in `G₂` and the pairing of the two results. -/
def type3Program : OracleComp (genSpec (ZMod 7) pairingSig) (Handle × Handle × Handle) := do
  let a ← (genSpec (ZMod 7) pairingSig).query (.inl (.add .g₁ 0 0))
  let b ← (genSpec (ZMod 7) pairingSig).query (.inl (.smul .g₂ 2 0))
  let p ← (genSpec (ZMod 7) pairingSig).query (.inl (.bil () a b))
  pure (a, b, p)

example : Prod.map id (fun tbl => (tbl .g₁, tbl .g₂, tbl .gₜ)) <$>
    runGen pairingModel (fun _ => id)
      (type3Program.mapLens (forgetIso.lens (ZMod 7) unifSpec)) pairingTable =
    pure ((1, 1, 0),
      (([2, 4] : List (ZMod 7)), ([3, 6] : List (ZMod 7)), ([3] : List (ZMod 7)))) := rfl

example : (pairingModel.comap forgetIso).bil () (4 : ZMod 7) (6 : ZMod 7) = (3 : ZMod 7) :=
  (Model.comap_bil_apply forgetIso pairingModel () 4 6).trans rfl

/-! ## Product projection through ordinary imports -/

section ProductProjection

variable {F : Type} [CommSemiring F] {S : Type} [DecidableEq S] {σ : Sig S}
    {V W : S → Type} [∀ s, AddCommMonoid (V s)] [∀ s, Module F (V s)]
    [∀ s, AddCommMonoid (W s)] [∀ s, Module F (W s)]

example (M : Model F σ V) (N : Model F σ W) (s : S) (x : V s × W s) :
    (Model.Hom.snd M N).toFun s x = x.2 := by simp only [Model.Hom.snd_apply]

example (M : Model F σ V) (N : Model F σ W) (s : S) (x : V s × W s) :
    (Model.Hom.fst M N).toFun s x = x.1 := by simp only [Model.Hom.fst_apply]

example (M : Model F σ V) (s : S) (x : V s) :
    ((Model.Hom.id M).comp (Model.Hom.id M)).toFun s x = x := by
  simp only [Model.Hom.comp_apply, Model.Hom.id_apply]

example (M : Model F σ V) (N : Model F σ W) (o : σ.Lin)
    (x : V (σ.lsrc o) × W (σ.lsrc o)) :
    (M.prod N).lin o x = (M.lin o x.1, N.lin o x.2) := by
  simp only [Model.prod_lin_apply]

example (M : Model F σ V) (N : Model F σ W) (o : σ.Bil)
    (x : V (σ.src₁ o) × W (σ.src₁ o)) (y : V (σ.src₂ o) × W (σ.src₂ o)) :
    (M.prod N).bil o x y = (M.bil o x.1 y.1, N.bil o x.2 y.2) := by
  simp only [Model.prod_bil_apply]

example [∀ s, DecidableEq (W s)] (M : Model F σ V) (N : Model F σ W) {α : Type}
    (oa : OracleComp (genSpec F σ) α) (tbl : Tbl fun s => V s × W s) :
    Prod.map id (mapTbl fun _ => Prod.snd) <$>
        runGen (M.prod N) (fun _ => Prod.snd) oa tbl =
      runGen N (fun _ => id) oa (mapTbl (fun _ => Prod.snd) tbl) :=
  runGen_prod_snd M N oa tbl

example {K : S → Type} [∀ s, AddCommMonoid (K s)] [∀ s, Module F (K s)]
    {L : Model F σ V} {M : Model F σ W} {N : Model F σ K} (ψ : M.Hom N) (φ : L.Hom M) :
    ((Model.Hom.id N).comp ψ).comp (φ.comp (Model.Hom.id L)) = ψ.comp φ := by
  simp

end ProductProjection

end GroupModelTest
