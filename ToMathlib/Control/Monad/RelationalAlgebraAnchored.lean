/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ToMathlib.Control.Monad.RelationalAlgebra

/-!
# Honest exception relational WPs

This file derives "honest" relational weakest-precondition combinators for `ExceptT` and
`OptionT` from `MAlgRelOrdered.Anchored`; their one-sided collapses land on core's weakest
preconditions of the `ExceptT` / `OptionT` side, which keep the failure branch as an exception
postcondition.

Unlike the lossy lifts `MAlgRelOrdered.instExceptTLeft` / `instExceptTRight` /
`instOptionTLeft` / `instOptionTRight`, which collapse exceptions and `none` to `⊥`,
these combinators record case-split postconditions for both the success and the
failure branches. The two-sided combinators carry one postcondition for each of the
four (success/failure × success/failure) corners; the one-sided combinators carry a
success and a failure postcondition for the side that has the transformer.

The combinators are:

* `rwpExcCases x y postOO postEO postOE postEE` — both sides are `ExceptT`; postconditions
  for each of the four ok/error case combinations.
* `rwpExcLeft x y postOk postErr` — only the left side is `ExceptT`.
* `rwpExcRight x y postOk postErr` — only the right side is `ExceptT`.
* `rwpOpt x y postSS postSN postNS postNN` — analogue for `OptionT`.
* `rwpOptLeft`, `rwpOptRight` — one-sided `OptionT` analogues.

Pure / `throw` / `fail` / `mono` rules hold under just `MAlgRelOrdered`. The bind laws
and the "pure on one side reduces to the unary `ExceptT` / `OptionT` `wp`" reductions additionally
require `MAlgRelOrdered.Anchored`: the `(error, ok)`, `(ok, error)`, and `(none, some)`
mixed cases collapse to a unary expectation on the still-running side via the
anchoring axioms.
-/

@[expose] public section

universe u v₁ v₂ v₃ v₄

namespace MAlgRelOrdered

variable {m₁ : Type u → Type v₁} {m₂ : Type u → Type v₂} {l : Type u}
variable [Monad m₁] [Monad m₂] [Preorder l] [MAlgRelOrdered m₁ m₂ l]
variable {α β γ δ : Type u} {ε ε₁ ε₂ : Type u}

/-! ## Honest two-sided exception WP -/

/-- Two-sided 2×2 exception postcondition: the relational postcondition that case-splits
on whether each side returned `Except.ok` or `Except.error`. Used internally by `rwpExcCases`
to package its four corner postconditions into a single relational postcondition over
`Except ε₁ α × Except ε₂ β`. -/
def excPostBoth
    (postOO : α → β → l) (postEO : ε₁ → β → l)
    (postOE : α → ε₂ → l) (postEE : ε₁ → ε₂ → l) :
    Except ε₁ α → Except ε₂ β → l := fun ea eb =>
  match ea, eb with
  | Except.ok a, Except.ok b => postOO a b
  | Except.error e, Except.ok b => postEO e b
  | Except.ok a, Except.error e => postOE a e
  | Except.error e₁, Except.error e₂ => postEE e₁ e₂

/-- Honest two-sided exception relational weakest precondition: takes one postcondition
per (left ok/error × right ok/error) corner and tracks them all separately, rather than
collapsing failure cases to `⊥` as `instExceptTLeft` / `instExceptTRight` do. -/
def rwpExcCases
    (x : ExceptT ε₁ m₁ α) (y : ExceptT ε₂ m₂ β)
    (postOO : α → β → l) (postEO : ε₁ → β → l)
    (postOE : α → ε₂ → l) (postEE : ε₁ → ε₂ → l) : l :=
  MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) x.run y.run
    (excPostBoth postOO postEO postOE postEE)

/-! ## Honest one-sided exception WPs -/

/-- Left-only exception postcondition: case-splits on whether the left's `Except`
returned `ok` or `error`, leaving the right's `β` untouched. -/
def excPostLeft (postOk : α → β → l) (postErr : ε → β → l) :
    Except ε α → β → l := fun ea b =>
  match ea with
  | Except.ok a => postOk a b
  | Except.error e => postErr e b

/-- Honest left-side exception relational WP: only the left side carries an `ExceptT`,
and we record separate success and failure postconditions for the left side while
leaving the right side as a plain monadic computation in `m₂`. -/
def rwpExcLeft (x : ExceptT ε m₁ α) (y : m₂ β)
    (postOk : α → β → l) (postErr : ε → β → l) : l :=
  MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) x.run y (excPostLeft postOk postErr)

/-- Right-only exception postcondition: symmetric to `excPostLeft`, case-splitting on
the right's `Except`. -/
def excPostRight (postOk : α → β → l) (postErr : α → ε → l) :
    α → Except ε β → l := fun a eb =>
  match eb with
  | Except.ok b => postOk a b
  | Except.error e => postErr a e

/-- Honest right-side exception relational WP: only the right side carries an
`ExceptT`. -/
def rwpExcRight (x : m₁ α) (y : ExceptT ε m₂ β)
    (postOk : α → β → l) (postErr : α → ε → l) : l :=
  MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) x y.run (excPostRight postOk postErr)

/-! ## Honest two-sided option WP -/

/-- Two-sided `Option` postcondition. -/
def optPostBoth
    (postSS : α → β → l) (postSN : α → l)
    (postNS : β → l) (postNN : l) :
    Option α → Option β → l := fun oa ob =>
  match oa, ob with
  | some a, some b => postSS a b
  | some a, none => postSN a
  | none, some b => postNS b
  | none, none => postNN

/-- Honest two-sided `Option` relational WP. -/
def rwpOpt
    (x : OptionT m₁ α) (y : OptionT m₂ β)
    (postSS : α → β → l) (postSN : α → l)
    (postNS : β → l) (postNN : l) : l :=
  MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) x.run y.run
    (optPostBoth postSS postSN postNS postNN)

/-! ## Honest one-sided option WPs -/

/-- Left-only `Option` postcondition. -/
def optPostLeft (postSome : α → β → l) (postNone : β → l) :
    Option α → β → l := fun oa b =>
  match oa with
  | some a => postSome a b
  | none => postNone b

/-- Honest left-side `Option` relational WP. -/
def rwpOptLeft (x : OptionT m₁ α) (y : m₂ β)
    (postSome : α → β → l) (postNone : β → l) : l :=
  MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) x.run y (optPostLeft postSome postNone)

/-- Right-only `Option` postcondition. -/
def optPostRight (postSome : α → β → l) (postNone : α → l) :
    α → Option β → l := fun a ob =>
  match ob with
  | some b => postSome a b
  | none => postNone a

/-- Honest right-side `Option` relational WP. -/
def rwpOptRight (x : m₁ α) (y : OptionT m₂ β)
    (postSome : α → β → l) (postNone : α → l) : l :=
  MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) x y.run (optPostRight postSome postNone)

end MAlgRelOrdered

/-! ## Pure and monotonicity rules

These hold under just `MAlgRelOrdered`. The pure rules cover the (Ok, Ok),
(Error, Ok), (Ok, Error), (Error, Error) corners when both sides are syntactic
`pure` / `throw`; mixed pure / non-pure cases need anchoring (further down).
-/

namespace MAlgRelOrdered

section Lawful

variable {m₁ : Type u → Type v₁} {m₂ : Type u → Type v₂} {l : Type u}
variable [Monad m₁] [Monad m₂] [Preorder l]
variable [MAlgRelOrdered m₁ m₂ l]
variable {α β γ δ : Type u} {ε ε₁ ε₂ : Type u}

/-! ### `rwpExcCases` pure rules -/

@[simp]
theorem rwpExcCases_pure_pure (a : α) (b : β)
    (postOO : α → β → l) (postEO : ε₁ → β → l)
    (postOE : α → ε₂ → l) (postEE : ε₁ → ε₂ → l) :
    rwpExcCases (pure a : ExceptT ε₁ m₁ α) (pure b : ExceptT ε₂ m₂ β)
        postOO postEO postOE postEE = postOO a b :=
  rwp_pure _ _ _

@[simp]
theorem rwpExcCases_throw_pure (e : ε₁) (b : β)
    (postOO : α → β → l) (postEO : ε₁ → β → l)
    (postOE : α → ε₂ → l) (postEE : ε₁ → ε₂ → l) :
    rwpExcCases (throw e : ExceptT ε₁ m₁ α) (pure b : ExceptT ε₂ m₂ β)
        postOO postEO postOE postEE = postEO e b :=
  rwp_pure _ _ _

@[simp]
theorem rwpExcCases_pure_throw (a : α) (e : ε₂)
    (postOO : α → β → l) (postEO : ε₁ → β → l)
    (postOE : α → ε₂ → l) (postEE : ε₁ → ε₂ → l) :
    rwpExcCases (pure a : ExceptT ε₁ m₁ α) (throw e : ExceptT ε₂ m₂ β)
        postOO postEO postOE postEE = postOE a e :=
  rwp_pure _ _ _

@[simp]
theorem rwpExcCases_throw_throw (e₁ : ε₁) (e₂ : ε₂)
    (postOO : α → β → l) (postEO : ε₁ → β → l)
    (postOE : α → ε₂ → l) (postEE : ε₁ → ε₂ → l) :
    rwpExcCases (throw e₁ : ExceptT ε₁ m₁ α) (throw e₂ : ExceptT ε₂ m₂ β)
        postOO postEO postOE postEE = postEE e₁ e₂ :=
  rwp_pure _ _ _

/-! ### `rwpExcLeft` pure rules -/

@[simp]
theorem rwpExcLeft_pure (a : α) (y : m₂ β)
    (postOk : α → β → l) (postErr : ε → β → l) :
    rwpExcLeft (pure a : ExceptT ε m₁ α) y postOk postErr =
      MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (pure (Except.ok a)) y
        (excPostLeft postOk postErr) := by
  rw [rwpExcLeft, ExceptT.run_pure]

@[simp]
theorem rwpExcLeft_throw (e : ε) (y : m₂ β)
    (postOk : α → β → l) (postErr : ε → β → l) :
    rwpExcLeft (throw e : ExceptT ε m₁ α) y postOk postErr =
      MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (pure (Except.error e)) y
        (excPostLeft postOk postErr) := by
  rw [rwpExcLeft, ExceptT.run_throw]

/-! ### `rwpExcRight` pure rules -/

@[simp]
theorem rwpExcRight_pure (x : m₁ α) (b : β)
    (postOk : α → β → l) (postErr : α → ε → l) :
    rwpExcRight x (pure b : ExceptT ε m₂ β) postOk postErr =
      MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) x (pure (Except.ok b))
        (excPostRight postOk postErr) := by
  rw [rwpExcRight, ExceptT.run_pure]

@[simp]
theorem rwpExcRight_throw (x : m₁ α) (e : ε)
    (postOk : α → β → l) (postErr : α → ε → l) :
    rwpExcRight x (throw e : ExceptT ε m₂ β) postOk postErr =
      MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) x (pure (Except.error e))
        (excPostRight postOk postErr) := by
  rw [rwpExcRight, ExceptT.run_throw]

/-! ### `rwpOpt` pure rules -/

@[simp]
theorem rwpOpt_pure_pure (a : α) (b : β)
    (postSS : α → β → l) (postSN : α → l) (postNS : β → l) (postNN : l) :
    rwpOpt (pure a : OptionT m₁ α) (pure b : OptionT m₂ β)
        postSS postSN postNS postNN = postSS a b :=
  rwp_pure _ _ _

@[simp]
theorem rwpOpt_fail_pure (b : β)
    (postSS : α → β → l) (postSN : α → l) (postNS : β → l) (postNN : l) :
    rwpOpt (OptionT.mk (pure none) : OptionT m₁ α) (pure b : OptionT m₂ β)
        postSS postSN postNS postNN = postNS b :=
  rwp_pure _ _ _

@[simp]
theorem rwpOpt_pure_fail (a : α)
    (postSS : α → β → l) (postSN : α → l) (postNS : β → l) (postNN : l) :
    rwpOpt (pure a : OptionT m₁ α) (OptionT.mk (pure none) : OptionT m₂ β)
        postSS postSN postNS postNN = postSN a :=
  rwp_pure _ _ _

@[simp]
theorem rwpOpt_fail_fail
    (postSS : α → β → l) (postSN : α → l) (postNS : β → l) (postNN : l) :
    rwpOpt (OptionT.mk (pure none) : OptionT m₁ α) (OptionT.mk (pure none) : OptionT m₂ β)
        postSS postSN postNS postNN = postNN :=
  rwp_pure _ _ _

/-! ### Monotonicity -/

theorem rwpExcCases_mono (x : ExceptT ε₁ m₁ α) (y : ExceptT ε₂ m₂ β)
    {postOO postOO' : α → β → l} {postEO postEO' : ε₁ → β → l}
    {postOE postOE' : α → ε₂ → l} {postEE postEE' : ε₁ → ε₂ → l}
    (hOO : ∀ a b, postOO a b ≤ postOO' a b)
    (hEO : ∀ e b, postEO e b ≤ postEO' e b)
    (hOE : ∀ a e, postOE a e ≤ postOE' a e)
    (hEE : ∀ e₁ e₂, postEE e₁ e₂ ≤ postEE' e₁ e₂) :
    rwpExcCases x y postOO postEO postOE postEE ≤
      rwpExcCases x y postOO' postEO' postOE' postEE' :=
  rwp_mono fun
    | .ok a, .ok b => hOO a b
    | .ok a, .error e => hOE a e
    | .error e, .ok b => hEO e b
    | .error e₁, .error e₂ => hEE e₁ e₂

theorem rwpExcLeft_mono (x : ExceptT ε m₁ α) (y : m₂ β)
    {postOk postOk' : α → β → l} {postErr postErr' : ε → β → l}
    (hOk : ∀ a b, postOk a b ≤ postOk' a b)
    (hErr : ∀ e b, postErr e b ≤ postErr' e b) :
    rwpExcLeft x y postOk postErr ≤ rwpExcLeft x y postOk' postErr' :=
  rwp_mono fun
    | .ok a, b => hOk a b
    | .error e, b => hErr e b

theorem rwpExcRight_mono (x : m₁ α) (y : ExceptT ε m₂ β)
    {postOk postOk' : α → β → l} {postErr postErr' : α → ε → l}
    (hOk : ∀ a b, postOk a b ≤ postOk' a b)
    (hErr : ∀ a e, postErr a e ≤ postErr' a e) :
    rwpExcRight x y postOk postErr ≤ rwpExcRight x y postOk' postErr' :=
  rwp_mono fun
    | a, .ok b => hOk a b
    | a, .error e => hErr a e

theorem rwpOpt_mono (x : OptionT m₁ α) (y : OptionT m₂ β)
    {postSS postSS' : α → β → l} {postSN postSN' : α → l}
    {postNS postNS' : β → l} {postNN postNN' : l}
    (hSS : ∀ a b, postSS a b ≤ postSS' a b)
    (hSN : ∀ a, postSN a ≤ postSN' a)
    (hNS : ∀ b, postNS b ≤ postNS' b)
    (hNN : postNN ≤ postNN') :
    rwpOpt x y postSS postSN postNS postNN ≤ rwpOpt x y postSS' postSN' postNS' postNN' :=
  rwp_mono fun
    | some a, some b => hSS a b
    | some a, none => hSN a
    | none, some b => hNS b
    | none, none => hNN

theorem rwpOptLeft_mono (x : OptionT m₁ α) (y : m₂ β)
    {postSome postSome' : α → β → l} {postNone postNone' : β → l}
    (hSome : ∀ a b, postSome a b ≤ postSome' a b)
    (hNone : ∀ b, postNone b ≤ postNone' b) :
    rwpOptLeft x y postSome postNone ≤ rwpOptLeft x y postSome' postNone' :=
  rwp_mono fun
    | some a, b => hSome a b
    | none, b => hNone b

theorem rwpOptRight_mono (x : m₁ α) (y : OptionT m₂ β)
    {postSome postSome' : α → β → l} {postNone postNone' : α → l}
    (hSome : ∀ a b, postSome a b ≤ postSome' a b)
    (hNone : ∀ a, postNone a ≤ postNone' a) :
    rwpOptRight x y postSome postNone ≤ rwpOptRight x y postSome' postNone' :=
  rwp_mono fun
    | a, some b => hSome a b
    | a, none => hNone a

end Lawful

end MAlgRelOrdered

/-! ## Anchored reductions and bind laws

These rules require `MAlgRelOrdered.Anchored m₁ m₂ l`: the mixed `(error, ok)`,
`(ok, error)`, and `(none, some)` cases collapse to core's `wp` of the still-running `ExceptT`
/ `OptionT` side via the anchoring axioms.
-/

namespace MAlgRelOrdered.Anchored

open Std.WP

variable {m₁ : Type u → Type v₁} {m₂ : Type u → Type v₂} {l : Type u}
variable [Monad m₁] [Monad m₂]
variable [CompleteLattice l]
variable [WPMonad m₁ l EStack⟨⟩] [WPMonad m₂ l EStack⟨⟩] [MAlgRelOrdered m₁ m₂ l]
  [Anchored m₁ m₂ l]
variable {α β γ δ : Type u} {ε ε₁ ε₂ : Type u}

/-! ### `rwpExcCases` pure-side reductions to core `ExceptT` `wp` -/

/-- When the left side is a `pure ok`, the two-sided honest exception WP collapses to
the core `ExceptT` weakest precondition of the right side, specialized at the left's value. -/
theorem rwpExcCases_pure_left (a : α) (y : ExceptT ε₂ m₂ β)
    (postOO : α → β → l) (postEO : ε₁ → β → l)
    (postOE : α → ε₂ → l) (postEE : ε₁ → ε₂ → l) :
    rwpExcCases (pure a : ExceptT ε₁ m₁ α) y postOO postEO postOE postEE =
      wp y (postOO a) estack⟨postOE a⟩ := by
  refine (rwp_pure_left _ _ _).trans (.trans ?_ (ExceptT.wp_apply_eq _ _ _).symm)
  exact congrArg (wp y.run · _) (funext (by rintro (_ | _) <;> rfl))

/-- When the left side is a `throw e`, the two-sided honest exception WP collapses to
the core `ExceptT` weakest precondition of the right side, with postconditions specialized at
the left's error `e`. -/
theorem rwpExcCases_throw_left (e : ε₁) (y : ExceptT ε₂ m₂ β)
    (postOO : α → β → l) (postEO : ε₁ → β → l)
    (postOE : α → ε₂ → l) (postEE : ε₁ → ε₂ → l) :
    rwpExcCases (throw e : ExceptT ε₁ m₁ α) y postOO postEO postOE postEE =
      wp y (postEO e) estack⟨postEE e⟩ := by
  refine (rwp_pure_left _ _ _).trans (.trans ?_ (ExceptT.wp_apply_eq _ _ _).symm)
  exact congrArg (wp y.run · _) (funext (by rintro (_ | _) <;> rfl))

/-- Symmetric to `rwpExcCases_pure_left` on the right side. -/
theorem rwpExcCases_pure_right (x : ExceptT ε₁ m₁ α) (b : β)
    (postOO : α → β → l) (postEO : ε₁ → β → l)
    (postOE : α → ε₂ → l) (postEE : ε₁ → ε₂ → l) :
    rwpExcCases x (pure b : ExceptT ε₂ m₂ β) postOO postEO postOE postEE =
      wp x (fun a => postOO a b) estack⟨fun e => postEO e b⟩ := by
  refine (rwp_pure_right _ _ _).trans (.trans ?_ (ExceptT.wp_apply_eq _ _ _).symm)
  exact congrArg (wp x.run · _) (funext (by rintro (_ | _) <;> rfl))

/-- Symmetric to `rwpExcCases_throw_left` on the right side. -/
theorem rwpExcCases_throw_right (x : ExceptT ε₁ m₁ α) (e : ε₂)
    (postOO : α → β → l) (postEO : ε₁ → β → l)
    (postOE : α → ε₂ → l) (postEE : ε₁ → ε₂ → l) :
    rwpExcCases x (throw e : ExceptT ε₂ m₂ β) postOO postEO postOE postEE =
      wp x (fun a => postOE a e) estack⟨fun e₁ => postEE e₁ e⟩ := by
  refine (rwp_pure_right _ _ _).trans (.trans ?_ (ExceptT.wp_apply_eq _ _ _).symm)
  exact congrArg (wp x.run · _) (funext (by rintro (_ | _) <;> rfl))

/-! ### `rwpExcLeft` / `rwpExcRight` pure-side reductions -/

/-- When the left's `ExceptT` is `pure a`, the left-only honest exception WP collapses
to the unary `wp` of the right side at `postOk a`. -/
theorem rwpExcLeft_pure_left (a : α) (y : m₂ β)
    (postOk : α → β → l) (postErr : ε → β → l) :
    rwpExcLeft (pure a : ExceptT ε m₁ α) y postOk postErr =
      wp y (postOk a) Lean.Order.bot :=
  rwp_pure_left _ _ _

/-- When the left's `ExceptT` is `throw e`, the left-only honest exception WP collapses
to the unary `wp` of the right side at `postErr e`. -/
theorem rwpExcLeft_throw_left (e : ε) (y : m₂ β)
    (postOk : α → β → l) (postErr : ε → β → l) :
    rwpExcLeft (throw e : ExceptT ε m₁ α) y postOk postErr =
      wp y (postErr e) Lean.Order.bot :=
  rwp_pure_left _ _ _

/-- Symmetric to `rwpExcLeft_pure_left` on the right side. -/
theorem rwpExcRight_pure_right (x : m₁ α) (b : β)
    (postOk : α → β → l) (postErr : α → ε → l) :
    rwpExcRight x (pure b : ExceptT ε m₂ β) postOk postErr =
      wp x (fun a => postOk a b) Lean.Order.bot :=
  rwp_pure_right _ _ _

/-- Symmetric to `rwpExcLeft_throw_left` on the right side. -/
theorem rwpExcRight_throw_right (x : m₁ α) (e : ε)
    (postOk : α → β → l) (postErr : α → ε → l) :
    rwpExcRight x (throw e : ExceptT ε m₂ β) postOk postErr =
      wp x (fun a => postErr a e) Lean.Order.bot :=
  rwp_pure_right _ _ _

/-! ### `rwpOpt` pure-side reductions -/

/-- When the left side is a `pure a`, the two-sided honest option WP collapses to the
core `OptionT` weakest precondition of the right side, specialized at the left's value. -/
theorem rwpOpt_pure_left (a : α) (y : OptionT m₂ β)
    (postSS : α → β → l) (postSN : α → l) (postNS : β → l) (postNN : l) :
    rwpOpt (pure a : OptionT m₁ α) y postSS postSN postNS postNN =
      wp y (postSS a) estack⟨fun _ => postSN a⟩ := by
  refine (rwp_pure_left _ _ _).trans (.trans ?_ (OptionT.wp_apply_eq _ _ _).symm)
  exact congrArg (wp y.run · _) (funext (by rintro (_ | _) <;> rfl))

/-- When the left side is `OptionT.mk (pure none)`, the two-sided honest option WP
collapses to the core `OptionT` weakest precondition of the right side, with postconditions
specialized to the failure case. -/
theorem rwpOpt_fail_left (y : OptionT m₂ β)
    (postSS : α → β → l) (postSN : α → l) (postNS : β → l) (postNN : l) :
    rwpOpt (OptionT.mk (pure none) : OptionT m₁ α) y postSS postSN postNS postNN =
      wp y postNS estack⟨fun _ => postNN⟩ := by
  refine (rwp_pure_left _ _ _).trans (.trans ?_ (OptionT.wp_apply_eq _ _ _).symm)
  exact congrArg (wp y.run · _) (funext (by rintro (_ | _) <;> rfl))

/-- Symmetric to `rwpOpt_pure_left` on the right side. -/
theorem rwpOpt_pure_right (x : OptionT m₁ α) (b : β)
    (postSS : α → β → l) (postSN : α → l) (postNS : β → l) (postNN : l) :
    rwpOpt x (pure b : OptionT m₂ β) postSS postSN postNS postNN =
      wp x (fun a => postSS a b) estack⟨fun _ => postNS b⟩ := by
  refine (rwp_pure_right _ _ _).trans (.trans ?_ (OptionT.wp_apply_eq _ _ _).symm)
  exact congrArg (wp x.run · _) (funext (by rintro (_ | _) <;> rfl))

/-- Symmetric to `rwpOpt_fail_left` on the right side. -/
theorem rwpOpt_fail_right (x : OptionT m₁ α)
    (postSS : α → β → l) (postSN : α → l) (postNS : β → l) (postNN : l) :
    rwpOpt x (OptionT.mk (pure none) : OptionT m₂ β) postSS postSN postNS postNN =
      wp x postSN estack⟨fun _ => postNN⟩ := by
  refine (rwp_pure_right _ _ _).trans (.trans ?_ (OptionT.wp_apply_eq _ _ _).symm)
  exact congrArg (wp x.run · _) (funext (by rintro (_ | _) <;> rfl))

/-! ### `rwpOptLeft` / `rwpOptRight` pure-side reductions -/

theorem rwpOptLeft_pure_left (a : α) (y : m₂ β)
    (postSome : α → β → l) (postNone : β → l) :
    rwpOptLeft (pure a : OptionT m₁ α) y postSome postNone =
      wp y (postSome a) Lean.Order.bot :=
  rwp_pure_left _ _ _

theorem rwpOptLeft_fail_left (y : m₂ β)
    (postSome : α → β → l) (postNone : β → l) :
    rwpOptLeft (OptionT.mk (pure none) : OptionT m₁ α) y postSome postNone =
      wp y postNone Lean.Order.bot :=
  rwp_pure_left _ _ _

theorem rwpOptRight_pure_right (x : m₁ α) (b : β)
    (postSome : α → β → l) (postNone : α → l) :
    rwpOptRight x (pure b : OptionT m₂ β) postSome postNone =
      wp x (fun a => postSome a b) Lean.Order.bot :=
  rwp_pure_right _ _ _

theorem rwpOptRight_fail_right (x : m₁ α)
    (postSome : α → β → l) (postNone : α → l) :
    rwpOptRight x (OptionT.mk (pure none) : OptionT m₂ β) postSome postNone =
      wp x postNone Lean.Order.bot :=
  rwp_pure_right _ _ _

/-! ### Bind laws

The two-sided `rwpExcCases` bind law is the key payoff of anchoring: each of the four cases
in the inner relational WP either chains relationally (when both sides succeed) or
collapses to core's `wp` of the still-running side (when one side fails). The
one-sided `rwpExcLeft` / `rwpExcRight` bind laws are the simpler analogues. The same
pattern applies to `rwpOpt` / `rwpOptLeft` / `rwpOptRight`.
-/

/-- Bind law for the honest left-only exception WP. The (ok) branch chains
relationally; the (error) branch collapses to a unary `wp` on the right side via
anchoring. -/
theorem rwpExcLeft_bind_le (x : ExceptT ε m₁ α) (y : m₂ β)
    (f : α → ExceptT ε m₁ γ) (g : β → m₂ δ)
    (postOk : γ → δ → l) (postErr : ε → δ → l) :
    rwpExcLeft x y
        (fun a b => rwpExcLeft (f a) (g b) postOk postErr)
        (fun e b => wp (g b) (postErr e) Lean.Order.bot) ≤
      rwpExcLeft (x >>= f) (y >>= g) postOk postErr := by
  refine (rwp_bind_le x.run y (ExceptT.bindCont f) g _).trans' (rwp_mono ?_)
  rintro (e | a) b
  · exact (rwpExcLeft_throw_left (m₁ := m₁) e (g b) postOk postErr).ge
  · exact le_rfl

/-- Bind law for the honest right-only exception WP. -/
theorem rwpExcRight_bind_le (x : m₁ α) (y : ExceptT ε m₂ β)
    (f : α → m₁ γ) (g : β → ExceptT ε m₂ δ)
    (postOk : γ → δ → l) (postErr : γ → ε → l) :
    rwpExcRight x y
        (fun a b => rwpExcRight (f a) (g b) postOk postErr)
        (fun a e => wp (f a) (fun c => postErr c e) Lean.Order.bot) ≤
      rwpExcRight (x >>= f) (y >>= g) postOk postErr := by
  refine (rwp_bind_le x y.run f (ExceptT.bindCont g) _).trans' (rwp_mono ?_)
  rintro a (e | b)
  · exact (rwpExcRight_throw_right (m₂ := m₂) (f a) e postOk postErr).ge
  · exact le_rfl

/-- Bind law for the honest two-sided exception WP. The four cases are:

* `(ok, ok)`: chain relationally via `rwpExcCases`.
* `(error, ok)`: collapse to the unary honest exception WP of the right's `g`.
* `(ok, error)`: collapse to the unary honest exception WP of the left's `f`.
* `(error, error)`: trivially `postEE e₁ e₂`.
-/
theorem rwpExcCases_bind_le
    (x : ExceptT ε₁ m₁ α) (y : ExceptT ε₂ m₂ β)
    (f : α → ExceptT ε₁ m₁ γ) (g : β → ExceptT ε₂ m₂ δ)
    (postOO : γ → δ → l) (postEO : ε₁ → δ → l)
    (postOE : γ → ε₂ → l) (postEE : ε₁ → ε₂ → l) :
    rwpExcCases x y
        (fun a b => rwpExcCases (f a) (g b) postOO postEO postOE postEE)
        (fun e b => wp (g b) (postEO e) estack⟨postEE e⟩)
        (fun a e => wp (f a) (fun c => postOE c e)
          estack⟨fun e₁ => postEE e₁ e⟩)
        postEE ≤
      rwpExcCases (x >>= f) (y >>= g) postOO postEO postOE postEE := by
  simp only [rwpExcCases]
  let MID : Except ε₁ α → Except ε₂ β → l := fun ea eb =>
    MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (ExceptT.bindCont f ea) (ExceptT.bindCont g eb)
      (excPostBoth postOO postEO postOE postEE)
  let LHSpost : Except ε₁ α → Except ε₂ β → l := fun ea eb =>
    match ea, eb with
    | Except.ok a, Except.ok b =>
        MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (f a).run (g b).run
          (excPostBoth postOO postEO postOE postEE)
    | Except.error e, Except.ok b => wp (g b) (postEO e) estack⟨postEE e⟩
    | Except.ok a, Except.error e =>
        wp (f a) (fun c => postOE c e) estack⟨fun e₁ => postEE e₁ e⟩
    | Except.error e₁, Except.error e₂ => postEE e₁ e₂
  have hpost : LHSpost = MID := by
    funext ea eb
    cases ea with
    | ok a =>
        cases eb with
        | ok b => rfl
        | error e =>
            change wp (f a) (fun c => postOE c e)
                estack⟨fun e₁ => postEE e₁ e⟩ =
              MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (f a) (pure (Except.error e))
                (excPostBoth postOO postEO postOE postEE)
            rw [Anchored.rwp_pure_right]
            rw [ExceptT.wp_apply_eq]
            congr 1
            funext ec
            cases ec with
            | ok c => rfl
            | error e₁ => rfl
    | error e =>
        cases eb with
        | ok b =>
            change wp (g b) (postEO e) estack⟨postEE e⟩ =
              MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (pure (Except.error e)) (g b)
                (excPostBoth postOO postEO postOE postEE)
            rw [Anchored.rwp_pure_left]
            rw [ExceptT.wp_apply_eq]
            congr 1
            funext ed
            cases ed with
            | ok d => rfl
            | error e₂ => rfl
        | error e' =>
            change postEE e e' =
              MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂)
                (pure (Except.error e)) (pure (Except.error e'))
                (excPostBoth postOO postEO postOE postEE)
            rw [MAlgRelOrdered.rwp_pure]
            rfl
  change MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) x.run y.run LHSpost ≤
    MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (x >>= f).run (y >>= g).run
      (excPostBoth postOO postEO postOE postEE)
  rw [hpost]
  have hbind := MAlgRelOrdered.rwp_bind_le (m₁ := m₁) (m₂ := m₂) (l := l)
    (x := x.run) (y := y.run)
    (f := ExceptT.bindCont f) (g := ExceptT.bindCont g)
    (post := excPostBoth postOO postEO postOE postEE)
  refine le_trans hbind ?_
  rw [show (x >>= f).run = x.run >>= ExceptT.bindCont f from rfl,
      show (y >>= g).run = y.run >>= ExceptT.bindCont g from rfl]

/-! ## Bind laws for the `OptionT` derived combinators -/

/-- Bind law for the honest left-only `Option` WP. The (some) branch chains
relationally; the (none) branch collapses to a unary `wp` on the right side
via anchoring. -/
theorem rwpOptLeft_bind_le (x : OptionT m₁ α) (y : m₂ β)
    (f : α → OptionT m₁ γ) (g : β → m₂ δ)
    (postSome : γ → δ → l) (postNone : δ → l) :
    rwpOptLeft x y
        (fun a b => rwpOptLeft (f a) (g b) postSome postNone)
        (fun b => wp (g b) postNone Lean.Order.bot) ≤
      rwpOptLeft (x >>= f) (y >>= g) postSome postNone := by
  simp only [rwpOptLeft, OptionT.run_bind, Option.elimM]
  refine (rwp_bind_le x.run y _ g _).trans' (rwp_mono ?_)
  rintro (_ | a) b
  · exact (rwpOptLeft_fail_left (m₁ := m₁) (g b) postSome postNone).ge
  · exact le_rfl

/-- Bind law for the honest right-only `Option` WP. -/
theorem rwpOptRight_bind_le (x : m₁ α) (y : OptionT m₂ β)
    (f : α → m₁ γ) (g : β → OptionT m₂ δ)
    (postSome : γ → δ → l) (postNone : γ → l) :
    rwpOptRight x y
        (fun a b => rwpOptRight (f a) (g b) postSome postNone)
        (fun a => wp (f a) postNone Lean.Order.bot) ≤
      rwpOptRight (x >>= f) (y >>= g) postSome postNone := by
  simp only [rwpOptRight, OptionT.run_bind, Option.elimM]
  refine (rwp_bind_le x y.run f _ _).trans' (rwp_mono ?_)
  rintro a (_ | b)
  · exact (rwpOptRight_fail_right (m₂ := m₂) (f a) postSome postNone).ge
  · exact le_rfl

/-- Bind law for the honest two-sided `Option` WP. The four cases are:

* `(some, some)`: chain relationally via `rwpOpt`.
* `(none, some)`: collapse to the unary honest `Option` WP of the right's `g`.
* `(some, none)`: collapse to the unary honest `Option` WP of the left's `f`.
* `(none, none)`: trivially `postNN`.
-/
theorem rwpOpt_bind_le
    (x : OptionT m₁ α) (y : OptionT m₂ β)
    (f : α → OptionT m₁ γ) (g : β → OptionT m₂ δ)
    (postSS : γ → δ → l) (postSN : γ → l)
    (postNS : δ → l) (postNN : l) :
    rwpOpt x y
        (fun a b => rwpOpt (f a) (g b) postSS postSN postNS postNN)
        (fun a => wp (f a) postSN estack⟨fun _ => postNN⟩)
        (fun b => wp (g b) postNS estack⟨fun _ => postNN⟩)
        postNN ≤
      rwpOpt (x >>= f) (y >>= g) postSS postSN postNS postNN := by
  simp only [rwpOpt]
  let bindContF : Option α → m₁ (Option γ) := fun oa =>
    Option.elim oa (pure none) (fun a => (f a).run)
  let bindContG : Option β → m₂ (Option δ) := fun ob =>
    Option.elim ob (pure none) (fun b => (g b).run)
  let MID : Option α → Option β → l := fun oa ob =>
    MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (bindContF oa) (bindContG ob)
      (optPostBoth postSS postSN postNS postNN)
  let postSS' : α → β → l := fun a b =>
    MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (f a).run (g b).run
      (optPostBoth postSS postSN postNS postNN)
  let postSN' : α → l := fun a => wp (f a) postSN estack⟨fun _ => postNN⟩
  let postNS' : β → l := fun b => wp (g b) postNS estack⟨fun _ => postNN⟩
  have hpost : optPostBoth postSS' postSN' postNS' postNN = MID := by
    funext oa ob
    cases oa with
    | some a =>
        cases ob with
        | some b => rfl
        | none =>
            change wp (f a) postSN estack⟨fun _ => postNN⟩ =
              MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (f a) (pure none)
                (optPostBoth postSS postSN postNS postNN)
            rw [Anchored.rwp_pure_right]
            rw [OptionT.wp_apply_eq]
            congr 1
            funext oc
            cases oc with
            | some c => rfl
            | none => rfl
    | none =>
        cases ob with
        | some b =>
            change wp (g b) postNS estack⟨fun _ => postNN⟩ =
              MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (pure none) (g b)
                (optPostBoth postSS postSN postNS postNN)
            rw [Anchored.rwp_pure_left]
            rw [OptionT.wp_apply_eq]
            congr 1
            funext od
            cases od with
            | some d => rfl
            | none => rfl
        | none =>
            change postNN =
              MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (pure none) (pure none)
                (optPostBoth postSS postSN postNS postNN)
            rw [MAlgRelOrdered.rwp_pure]
            rfl
  change MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) x.run y.run
      (optPostBoth postSS' postSN' postNS' postNN) ≤
    MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (x >>= f).run (y >>= g).run
      (optPostBoth postSS postSN postNS postNN)
  rw [hpost]
  have hbind := MAlgRelOrdered.rwp_bind_le (m₁ := m₁) (m₂ := m₂) (l := l)
    (x := x.run) (y := y.run)
    (f := bindContF) (g := bindContG)
    (post := optPostBoth postSS postSN postNS postNN)
  refine le_trans hbind ?_
  rw [show (x >>= f).run = x.run >>= bindContF by
        simp only [OptionT.run_bind, Option.elimM, bindContF],
      show (y >>= g).run = y.run >>= bindContG by
        simp only [OptionT.run_bind, Option.elimM, bindContG]]

end MAlgRelOrdered.Anchored
