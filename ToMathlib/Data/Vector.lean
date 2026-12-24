/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
module

public import ToMathlib.Data.Vector.Induction
public import ToMathlib.Data.Vector.ListVector
public import ToMathlib.Logic.Basic
public import Mathlib.Control.Monad.Basic
public import PolyFun.Control.Monad.Hom

/-!
# Lemmas about monadic operations on `Vector`

Commutation lemmas for `Vector.mapM` against pure post-processing maps, index-wise
extraction lemmas for sequencing `Option`-valued vectors, and the naturality of `Vector.ofFnM`
under a monad morphism and its preservation of any predicate on programs closed under `pure` and
`bind`.
-/

@[expose] public section

universe u v

namespace Vector

/-- `Vector.mapM` commutes with post-composition by a pure map:
mapping `g` after each monadic action is the same as mapping `g` over the collected vector. -/
lemma mapM_map_postcomp {m : Type → Type} {α β γ : Type} {n : ℕ}
    [Monad m] [LawfulMonad m]
    (v : Vector α n) (f : α → m β) (g : β → γ) :
    (v.mapM (fun a => g <$> f a)) = (Vector.map g) <$> (v.mapM f) := by
  have hlist (l : List α) : l.mapM (fun a ↦ g <$> f a) = List.map g <$> l.mapM f := by
    induction l <;> simp [*]
  rw [← Vector.map_toArray_inj, Vector.toArray_mapM, ← Array.map_toList_inj, Array.toList_mapM,
    hlist, ← Array.toList_mapM, ← Vector.toArray_mapM]
  simp only [Functor.map_map, Vector.toArray_map, Array.toList_map]

/-- `Option.map` distributes through `Vector.mapM id` (sequencing of options):
mapping before sequencing equals sequencing then mapping. -/
lemma mapM_id_option_map_comm {α β : Type} {n : ℕ}
    (v : Vector (Option α) n) (g : α → β) :
    (v.map (Option.map g)).mapM (id : Option β → Option β) =
    (v.mapM (id : Option α → Option α)).map (Vector.map g) := by
  rw [Vector.mapM_map]
  exact Vector.mapM_map_postcomp v (id : Option α → Option α) g

/-- Two `Vector.mapM` calls with pointwise-related monadic bodies produce equal
results after compatible post-processing when the bodies differ by a pure map. -/
lemma mapM_bind_map_eq {m : Type → Type} {α β γ δ : Type} {n : ℕ}
    [Monad m] [LawfulMonad m]
    (v : Vector α n)
    (f₁ : α → m γ) (f₂ : α → m β) (g : β → γ)
    (hf : ∀ a, f₁ a = g <$> f₂ a)
    (post₁ : Vector γ n → m δ) (post₂ : Vector β n → m δ)
    (hpost : ∀ opts, post₁ (opts.map g) = post₂ opts) :
    (v.mapM f₁ >>= post₁) = (v.mapM f₂ >>= post₂) := by
  simp only [funext hf, mapM_map_postcomp, bind_map_left, hpost]

/-- For a `Vector` of `Option` values, if `mapM id` yields `some w`, then each entry is
`some` of the corresponding entry in `w`. -/
lemma mapM_id_some_index
    {α : Type} {L : ℕ} {v : Vector (Option α) L} {w : Vector α L}
    (h : v.mapM id = some w) (i : Fin L) : v[i] = some w[i] := by
  have hlist : v.toList.mapM id = some w.toList := by
    rw [Vector.toList, ← Array.toList_mapM, ← Vector.toArray_mapM, h]; rfl
  simpa using (List.mapM_eq_some_iff_forall₂.mp hlist).get (i := i) (by simp) (by simp)

/-- `Vector.ofFnM` is natural in the monad: a monad morphism applied to a monadic vector
construction is the construction of the componentwise images. -/
theorem ofFnM_natural {m n : Type → Type*} [Monad m] [LawfulMonad m]
    [Monad n] [LawfulMonad n] (F : m →ᵐ n) {α : Type} {k : ℕ}
    (fm : Fin k → m α) (fn : Fin k → n α) (h : ∀ i, F (fm i) = fn i) :
    F (Vector.ofFnM fm) = Vector.ofFnM fn := by
  obtain rfl := funext h
  induction k with
  | zero => simp
  | succ k ih => simp [Vector.ofFnM_succ, ih]

/-- A predicate on monadic programs that holds of every `pure` and is preserved by `bind` holds of
`Vector.ofFnM f` when it holds of every component `f i`. -/
theorem ofFnM_pred {m : Type u → Type v} [Monad m] [LawfulMonad m]
    (Q : ∀ {α : Type u}, m α → Prop) (hpure : ∀ {α : Type u} (x : α), Q (pure x))
    (hbind : ∀ {α β : Type u} (oa : m α) (ob : α → m β), Q oa → (∀ x, Q (ob x)) → Q (oa >>= ob))
    {α : Type u} {k : ℕ} (f : Fin k → m α) (h : ∀ i, Q (f i)) : Q (Vector.ofFnM f) := by
  induction k with
  | zero => rw [Vector.ofFnM_zero]; exact hpure _
  | succ k ih =>
      rw [Vector.ofFnM_succ]
      exact hbind _ _ (ih _ fun i => h i.castSucc) fun _ => hbind _ _ (h _) fun _ => hpure _

end Vector
