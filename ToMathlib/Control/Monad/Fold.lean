/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import ToCslib.Data.Fin.MOfFn
public import Mathlib.Control.Monad.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.FinEnum
public import Mathlib.Control.Basic
public import PolyFun.Control.Monad.Hom

/-!
# `Fin`-indexed monadic sequencing

`Fin.mOfFn`: run a `Fin n`-indexed family of monadic computations in order and collect the
results as a function.

`FinEnum.mPi` transports this construction to an index type with a chosen order, the one its
`FinEnum` instance stores, and is computable. A sequenced computation depends on the order it runs
in, so the order is data: two instances run the coordinates in different orders, and a program
equality between two sequenced runs needs the same instance on both sides.

`Fintype.mPi` is `FinEnum.mPi` under the order `Fintype.equivFin` chooses (`Fintype.finEnum`), for
index types with no chosen order; it is noncomputable. Over an index type with one element either
is the computation at that element (`FinEnum.mPi_unique`, `Fintype.mPi_unique`), and over an empty
one either returns the empty function (`FinEnum.mPi_of_isEmpty`, `Fintype.mPi_of_isEmpty`). All of
them commute with monad morphisms (`MonadHom.mmap_mOfFn`, `FinEnum.mmap_mPi`, `MonadHom.mmap_mPi`).
`List.mapM_eq_ofFn_mOfFn` writes `List.mapM` as the list of results of a `Fin.mOfFn`.
-/

public section

universe u v w

/-- Run a finite family of monadic computations in the order of a `FinEnum` instance and collect
their results as a function. -/
@[expose]
def FinEnum.mPi {α : Type u} {m : Type u → Type v} [Monad m]
    {ι : Type} [FinEnum ι] (f : ι → m α) : m (ι → α) :=
  (Equiv.arrowCongr (FinEnum.equiv (α := ι)).symm (Equiv.refl α)) <$>
    Fin.mOfFn (FinEnum.card ι) fun k ↦ f ((FinEnum.equiv (α := ι)).symm k)

/-- The order of a finite type that `Fintype.equivFin` chooses, as a `FinEnum` structure. It is a
definition, not an instance, so that it never competes with the computable instances. -/
@[expose, reducible] noncomputable def Fintype.finEnum (ι : Type) [Fintype ι] : FinEnum ι where
  card := Fintype.card ι
  equiv := Fintype.equivFin ι
  decEq := Classical.decEq ι

/-- Run a finite family of monadic computations and collect their results as a function, in the
order `Fintype.equivFin` chooses. -/
@[expose]
noncomputable def Fintype.mPi {α : Type u} {m : Type u → Type v} [Monad m]
    {ι : Type} [Fintype ι] (f : ι → m α) : m (ι → α) :=
  @FinEnum.mPi α m _ ι (Fintype.finEnum ι) f

/-- Sequence a successor-indexed family by pairing its head with its tail. -/
theorem Fin.mOfFn_succ_eq_map_pair {α : Type u} {m : Type u → Type v}
    [Monad m] [LawfulMonad m] (n : ℕ) (g : Fin (n + 1) → m α) :
    Fin.mOfFn (n + 1) g = (fun z : α × (Fin n → α) ↦ (Fin.cons z.1 z.2 : Fin (n + 1) → α)) <$>
      (do let a ← g 0; let rest ← Fin.mOfFn n fun i ↦ g i.succ; return (a, rest)) := by
  simp [Fin.mOfFn, monad_norm]

/-- Coordinate observations commute with finite monadic sequencing. -/
theorem Fin.mOfFn_map {α β : Type u} {m : Type u → Type v} [Monad m] [LawfulMonad m]
    (n : ℕ) (g : Fin n → m α) (f : Fin n → α → β) :
    (fun v i ↦ f i (v i)) <$> Fin.mOfFn n g = Fin.mOfFn n (fun i ↦ f i <$> g i) := by
  induction n with
  | zero => simpa using congrArg pure (Subsingleton.elim _ _)
  | succ n ih =>
      simp only [Fin.mOfFn, map_bind, map_pure, ← ih, bind_map_left]
      exact bind_congr fun _ ↦ bind_congr fun _ ↦
        congrArg pure <| funext fun i ↦ by cases i using Fin.cases <;> rfl

/-- Over an index type with one element, a family sequenced in the order of any `FinEnum`
instance is the computation at that element. -/
theorem FinEnum.mPi_unique {α : Type u} {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {ι : Type} [FinEnum ι] [Unique ι] (g : ι → m α) :
    FinEnum.mPi g = (fun a _ => a) <$> g default := by
  unfold FinEnum.mPi
  generalize FinEnum.equiv (α := ι) = e
  revert e
  rw [FinEnum.card_eq_one ι]
  intro e
  simp only [Fin.mOfFn, bind_pure_comp, map_pure, Functor.map_map,
    Subsingleton.elim (e.symm 0) default]
  congr 1
  funext a i
  simp [Subsingleton.elim (e i) 0]

/-- A finite family of computations over an index type with one element is the computation at
that element. -/
theorem Fintype.mPi_unique {α : Type u} {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {ι : Type} [Fintype ι] [Unique ι] (g : ι → m α) :
    Fintype.mPi g = (fun a _ => a) <$> g default :=
  letI := Fintype.finEnum ι; FinEnum.mPi_unique g

/-- A family of computations over an empty index type runs nothing and returns the empty
function. -/
theorem FinEnum.mPi_of_isEmpty {α : Type u} {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {ι : Type} [FinEnum ι] [IsEmpty ι] (g : ι → m α) :
    FinEnum.mPi g = pure isEmptyElim := by
  unfold FinEnum.mPi
  generalize FinEnum.equiv (α := ι) = e
  revert e
  rw [FinEnum.card_eq_zero]
  intro e
  simpa [Fin.mOfFn] using congrArg pure (Subsingleton.elim _ _)

/-- A family of computations over an empty index type runs nothing and returns the empty
function. -/
theorem Fintype.mPi_of_isEmpty {α : Type u} {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {ι : Type} [Fintype ι] [IsEmpty ι] (g : ι → m α) :
    Fintype.mPi g = pure isEmptyElim :=
  letI := Fintype.finEnum ι; FinEnum.mPi_of_isEmpty g

/-- Coordinate observations commute with sequencing in the order of a `FinEnum` instance. -/
theorem FinEnum.mPi_map {α β : Type u} {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {ι : Type} [FinEnum ι] (g : ι → m α) (f : ι → α → β) :
    (fun v i ↦ f i (v i)) <$> FinEnum.mPi g = FinEnum.mPi (fun i ↦ f i <$> g i) := by
  simp [FinEnum.mPi, ← Fin.mOfFn_map, Equiv.arrowCongr, Function.comp_def]

/-- Coordinate observations commute with sequencing over a finite index type. -/
theorem Fintype.mPi_map {α β : Type u} {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {ι : Type} [Fintype ι] (g : ι → m α) (f : ι → α → β) :
    (fun v i ↦ f i (v i)) <$> Fintype.mPi g = Fintype.mPi (fun i ↦ f i <$> g i) :=
  letI := Fintype.finEnum ι; FinEnum.mPi_map g f

/-- Sequencing a finite family commutes with monad morphisms. -/
theorem MonadHom.mmap_mOfFn {m : Type u → Type v} {n : Type u → Type w} [Monad m] [LawfulMonad m]
    [Monad n] [LawfulMonad n] (φ : m →ᵐ n) {α : Type u} :
    ∀ {k : ℕ} (f : Fin k → m α), φ (Fin.mOfFn k f) = Fin.mOfFn k fun i => φ (f i)
  | 0, f => by simp [Fin.mOfFn]
  | k + 1, f => by
      simp only [Fin.mOfFn, φ.mmap_bind, φ.mmap_pure, MonadHom.mmap_mOfFn φ]

/-- Running a family of computations in the order of a `FinEnum` instance commutes with monad
morphisms. -/
theorem FinEnum.mmap_mPi {m : Type u → Type v} {n : Type u → Type w} [Monad m] [LawfulMonad m]
    [Monad n] [LawfulMonad n] (φ : m →ᵐ n) {α : Type u} {ι : Type} [FinEnum ι] (f : ι → m α) :
    φ (FinEnum.mPi f) = FinEnum.mPi fun i => φ (f i) := by
  simp only [FinEnum.mPi, MonadHom.mmap_map, MonadHom.mmap_mOfFn]

/-- Running a finite family of computations independently commutes with monad morphisms. -/
theorem MonadHom.mmap_mPi {m : Type u → Type v} {n : Type u → Type w} [Monad m] [LawfulMonad m]
    [Monad n] [LawfulMonad n] (φ : m →ᵐ n) {α : Type u} {ι : Type} [Fintype ι] (f : ι → m α) :
    φ (Fintype.mPi f) = Fintype.mPi fun i => φ (f i) :=
  letI := Fintype.finEnum ι; FinEnum.mmap_mPi φ f

/-- Mapping a monadic function over a list is running it at the entries of the list, as a family
indexed by positions, and listing the results. -/
theorem List.mapM_eq_ofFn_mOfFn {α : Type w} {β : Type u} {m : Type u → Type v} [Monad m]
    [LawfulMonad m] (f : α → m β) (l : List α) :
    l.mapM f = List.ofFn <$> Fin.mOfFn l.length fun i ↦ f l[i] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp [ih, Fin.mOfFn, map_bind, List.ofFn_succ]
