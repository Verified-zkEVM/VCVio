/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.GroupModel.Interaction
public import Mathlib.Algebra.Module.Defs

/-! # Separately tracked pairing source groups

The two source sorts remain distinct even when their carrier types coincide. Lists record
only group inputs; ordinary oracle arguments and scalar messages belong to the data channel.
-/

public section

namespace GroupModel.LinearFunctional

/-- Two separately indexed source groups for an algebraic pairing protocol. -/
abbrev SourceGroup (G₁ G₂ : Type) : Bool → Type
  | false => G₁
  | true => G₂

/-- Each source sort inherits the corresponding additive operations. -/
instance instAddMonoidSourceGroup {G₁ G₂ : Type} [AddMonoid G₁] [AddMonoid G₂] (s : Bool) :
    AddMonoid (SourceGroup G₁ G₂ s) := by cases s <;> dsimp [SourceGroup] <;> infer_instance

/-- Scalar multiplication is inherited separately at each source sort. -/
instance instSMulSourceGroup {F G₁ G₂ : Type} [SMul F G₁] [SMul F G₂] (s : Bool) :
    SMul F (SourceGroup G₁ G₂ s) := by cases s <;> dsimp [SourceGroup] <;> infer_instance

/-- Commutative addition is inherited separately at each source sort. Its additive monoid is
`instAddMonoidSourceGroup`, so the two instance paths agree. -/
instance instAddCommMonoidSourceGroup {G₁ G₂ : Type} [AddCommMonoid G₁] [AddCommMonoid G₂]
    (s : Bool) : AddCommMonoid (SourceGroup G₁ G₂ s) where
  toAddMonoid := instAddMonoidSourceGroup s
  add_comm := by cases s <;> exact add_comm

/-- Linear interpretations use the module structure of the corresponding source group. Its
scalar action is `instSMulSourceGroup`, so the two instance paths agree. -/
instance instModuleSourceGroup {F G₁ G₂ : Type} [Semiring F] [AddCommMonoid G₁]
    [AddCommMonoid G₂] [Module F G₁] [Module F G₂] (s : Bool) :
    Module F (SourceGroup G₁ G₂ s) where
  toSMul := instSMulSourceGroup s
  one_smul := by cases s <;> exact one_smul F
  mul_smul := by cases s <;> exact mul_smul
  smul_zero := by cases s <;> exact smul_zero
  smul_add := by cases s <;> exact smul_add
  add_smul := by cases s <;> exact add_smul
  zero_smul := by cases s <;> exact zero_smul F

/-- A pair of chronological input lists, one for each source group. -/
@[expose] def sourceInputs {G₁ G₂ : Type} (xs : List G₁) (ys : List G₂) :
    Interaction.Groups (SourceGroup G₁ G₂)
  | false => xs
  | true => ys

/-- Read the output data and its first signature point, interpreting an empty list as zero. -/
@[expose] def sourceForgery {F M G₁ G₂ : Type} [Zero G₁]
    (out : Interaction.Explained F M (SourceGroup G₁ G₂)) : M × G₁ :=
  (out.value.data, (out.value.groups false).headD 0)

end GroupModel.LinearFunctional
