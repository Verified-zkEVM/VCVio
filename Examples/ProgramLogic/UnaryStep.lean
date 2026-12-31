/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.ProgramLogic.Tactics.Unary
public import VCVio.ProgramLogic.Unary.SimulateQ
public import VCVio.OracleComp.Constructions.Replicate.Basic
public import VCVio.OracleComp.Constructions.ReplicateMeasure
public import VCVio.OracleComp.Coercions.SubSpec.Basic
public import VCVio.OracleComp.Coercions.SubSpec.Measure

/-!
# Unary VCGen Step Examples

This file validates `vcstep`, one step of core `vcgen`, on triples and bounds
`pre ≤ wp oa post`: transformer primitives, the oracle primitives and `replicate`, explicit and
`@[spec]`-registered specifications, and `liftComp`.

The exhaustive transformer examples use core `vcgen` where its `@[spec]` rules close the goal,
and `pvcgen` where the precondition is the expectation of an opaque oracle computation, which
core `vcgen` has no rule for.
-/

@[expose] public section

open scoped Std.WP OracleComp.Lower WriterT.MonoidWP

open ENNReal OracleSpec OracleComp
open Lean.Order
open Std.WP
open OracleComp.ProgramLogic
open scoped OracleComp.ProgramLogic

universe u

variable {ι : Type u} {spec : OracleSpec ι}
variable [OracleSpec.UniformAnswerMeasure spec]
variable {α β : Type}

/-! ## Notation examples -/

example (oa : OracleComp spec α) (f : α → OracleComp spec β) (post : β → ℝ≥0∞) :
    wp⟦oa >>= f⟧ post = wp⟦oa⟧ (fun u => wp⟦f u⟧ post) :=
  wp_bind oa f post _

/-! ## `StateT (OracleComp spec)` transformer steps -/

example (post : Nat → Nat → ℝ≥0∞) :
    ⦃fun s => post s s⦄
      (MonadStateOf.get : StateT Nat (OracleComp spec) Nat)
    ⦃post⦄ := by
  vcstep

example (s' : Nat) (post : PUnit → Nat → ℝ≥0∞) :
    ⦃fun _ => post ⟨⟩ s'⦄
      (MonadStateOf.set s' : StateT Nat (OracleComp spec) PUnit)
    ⦃post⦄ := by
  vcstep

example (f : Nat → α × Nat) (post : α → Nat → ℝ≥0∞) :
    ⦃fun s => post (f s).1 (f s).2⦄
      (MonadStateOf.modifyGet f : StateT Nat (OracleComp spec) α)
    ⦃post⦄ := by
  vcstep

example (oa : OracleComp spec α) (post : α → Nat → ℝ≥0∞) :
    ⦃fun s => wp⟦oa⟧ (fun a => post a s)⦄
      (MonadLift.monadLift oa : StateT Nat (OracleComp spec) α)
    ⦃post⦄ := by
  vcstep

example (oa : OracleComp spec α) (post : Nat × α → Nat → ℝ≥0∞) :
    ⦃fun s => wp⟦oa⟧ (fun a => post (s, a) (s + 1))⦄
      (do
        let s ← (MonadStateOf.get : StateT Nat (OracleComp spec) Nat)
        MonadStateOf.set (s + 1)
        let a ← (MonadLift.monadLift oa : StateT Nat (OracleComp spec) α)
        pure (s, a))
    ⦃post⦄ := by
  pvcgen

example (s' : Nat) (oa : OracleComp spec α) (post : α → Nat → ℝ≥0∞) :
    ⦃fun _ => wp⟦oa⟧ (fun a => post a s')⦄
      (do
        MonadStateOf.set s'
        MonadLift.monadLift oa : StateT Nat (OracleComp spec) α)
    ⦃post⦄ := by
  vcgen

example (f : Nat → α × Nat) (post : α → Nat → ℝ≥0∞) :
    ⦃fun s => post (f s).1 (f s).2⦄
      (do
        let a ← (MonadStateOf.modifyGet f : StateT Nat (OracleComp spec) α)
        pure a)
    ⦃post⦄ := by
  vcgen

/-! ## `OptionT (OracleComp spec)` transformer steps -/

example (oa : OracleComp spec α) (post : α → ℝ≥0∞) (nonePost : Unit → ℝ≥0∞) :
    ⦃wp⟦oa⟧ post⦄ (MonadLift.monadLift oa : OptionT (OracleComp spec) α)
      ⦃post; estack⟨nonePost⟩⦄ := by
  pvcgen

example (oa : OracleComp spec α) (post : α → ℝ≥0∞) (nonePost : Unit → ℝ≥0∞) :
    ⦃wp⟦oa⟧ post⦄
      (do
        let a ← (MonadLift.monadLift oa : OptionT (OracleComp spec) α)
        pure a)
      ⦃post; estack⟨nonePost⟩⦄ := by
  pvcgen

example (post : α → ℝ≥0∞) (nonePost : Unit → ℝ≥0∞) :
    ⦃nonePost ()⦄ (failure : OptionT (OracleComp spec) α) ⦃post; estack⟨nonePost⟩⦄ := by
  vcgen

/-! ## `ExceptT (OracleComp spec)` transformer steps -/

example (oa : OracleComp spec α) (post : α → ℝ≥0∞) (errPost : String → ℝ≥0∞) :
    ⦃wp⟦oa⟧ post⦄ (MonadLift.monadLift oa : ExceptT String (OracleComp spec) α)
      ⦃post; estack⟨errPost⟩⦄ := by
  pvcgen

example (oa : OracleComp spec α) (post : α → ℝ≥0∞) (errPost : String → ℝ≥0∞) :
    ⦃wp⟦oa⟧ post⦄
      (do
        let a ← (MonadLift.monadLift oa : ExceptT String (OracleComp spec) α)
        pure a)
      ⦃post; estack⟨errPost⟩⦄ := by
  pvcgen

example (err : String) (post : α → ℝ≥0∞) (errPost : String → ℝ≥0∞) :
    ⦃errPost err⦄ (throw err : ExceptT String (OracleComp spec) α) ⦃post; estack⟨errPost⟩⦄ := by
  vcgen

/-! ## `ReaderT (OracleComp spec)` transformer steps -/

example (oa : OracleComp spec α) (post : α → String → ℝ≥0∞) :
    ⦃fun r => wp⟦oa⟧ (fun a => post a r)⦄
      (MonadLift.monadLift oa : ReaderT String (OracleComp spec) α)
    ⦃post⦄ := by
  vcgen

example (oa : OracleComp spec α) (post : String × α → String → ℝ≥0∞) :
    ⦃fun r => wp⟦oa⟧ (fun a => post (r, a) r)⦄
      (do
        let r ← (MonadReaderOf.read : ReaderT String (OracleComp spec) String)
        let a ← (MonadLift.monadLift oa : ReaderT String (OracleComp spec) α)
        pure (r, a))
    ⦃post⦄ := by
  pvcgen

/-! ## Mixed transformer stack steps -/

example (oa : OracleComp spec α) (post : Nat × α → Nat → ℝ≥0∞) (nonePost : Unit → ℝ≥0∞) :
    ⦃fun s => wp⟦oa⟧ (fun a => post (s, a) (s + 1))⦄
      (do
        let s ← (MonadStateOf.get : StateT Nat (OptionT (OracleComp spec)) Nat)
        (MonadStateOf.set (s + 1) : StateT Nat (OptionT (OracleComp spec)) PUnit)
        let a ← (MonadLift.monadLift (OptionT.lift oa) :
          StateT Nat (OptionT (OracleComp spec)) α)
        pure (s, a))
      ⦃post; estack⟨nonePost⟩⦄ := by
  pvcgen

/-! ## `WriterT (OracleComp spec)` transformer steps -/

example (oa : OracleComp spec α) (post : α → Multiplicative Nat → ℝ≥0∞) :
    ⦃fun w => wp⟦oa⟧ (fun a => post a w)⦄
      (MonadLift.monadLift oa : WriterT (Multiplicative Nat) (OracleComp spec) α)
    ⦃post⦄ := by
  vcgen

example (out : Multiplicative Nat) (post : PUnit → Multiplicative Nat → ℝ≥0∞) :
    ⦃fun w => post ⟨⟩ (w * out)⦄
      (MonadWriter.tell out : WriterT (Multiplicative Nat) (OracleComp spec) PUnit)
    ⦃post⦄ := by
  vcgen

example (oa : OracleComp spec α) (out : Multiplicative Nat)
    (post : PUnit × α → Multiplicative Nat → ℝ≥0∞) :
    ⦃fun w => wp⟦oa⟧ (fun a => post (PUnit.unit, a) (w * out))⦄
      (do
        MonadWriter.tell out
        let a ← (MonadLift.monadLift oa : WriterT (Multiplicative Nat) (OracleComp spec) α)
        pure (PUnit.unit, a))
    ⦃post⦄ := by
  pvcgen

example (oa : OracleComp spec α) (out : Multiplicative Nat)
    (post : Nat × α → Nat → Multiplicative Nat → ℝ≥0∞) :
    ⦃fun s w => wp⟦oa⟧ (fun a => post (s, a) (s + 1) (w * out))⦄
      ((do
        let s ← (MonadStateOf.get :
          StateT Nat (WriterT (Multiplicative Nat) (OracleComp spec)) Nat)
        (MonadStateOf.set (s + 1) :
          StateT Nat (WriterT (Multiplicative Nat) (OracleComp spec)) PUnit)
        (MonadLift.monadLift
          (MonadWriter.tell out : WriterT (Multiplicative Nat) (OracleComp spec) PUnit) :
          StateT Nat (WriterT (Multiplicative Nat) (OracleComp spec)) PUnit)
        let a ← (MonadLift.monadLift
          (MonadLift.monadLift oa : WriterT (Multiplicative Nat) (OracleComp spec) α) :
          StateT Nat (WriterT (Multiplicative Nat) (OracleComp spec)) α)
        (pure (s, a) :
          StateT Nat (WriterT (Multiplicative Nat) (OracleComp spec)) (Nat × α))) :
        StateT Nat (WriterT (Multiplicative Nat) (OracleComp spec)) (Nat × α))
    ⦃post⦄ := by
  pvcgen

example (oa : OracleComp spec α) (out : Multiplicative Nat)
    (post : String × α → String → Multiplicative Nat → ℝ≥0∞) :
    ⦃fun r w => wp⟦oa⟧ (fun a => post (r, a) r (w * out))⦄
      ((do
        let r ← (MonadReaderOf.read :
          ReaderT String (WriterT (Multiplicative Nat) (OracleComp spec)) String)
        (MonadLift.monadLift
          (MonadWriter.tell out : WriterT (Multiplicative Nat) (OracleComp spec) PUnit) :
          ReaderT String (WriterT (Multiplicative Nat) (OracleComp spec)) PUnit)
        let a ← (MonadLift.monadLift
          (MonadLift.monadLift oa : WriterT (Multiplicative Nat) (OracleComp spec) α) :
          ReaderT String (WriterT (Multiplicative Nat) (OracleComp spec)) α)
        (pure (r, a) :
          ReaderT String (WriterT (Multiplicative Nat) (OracleComp spec)) (String × α))) :
        ReaderT String (WriterT (Multiplicative Nat) (OracleComp spec)) (String × α))
    ⦃post⦄ := by
  pvcgen

/-! ## Oracle computations as bounds

A bound `pre ≤ wp oa post` is stepped as the triple `⦃pre⦄ oa ⦃post⦄`. -/

example (x : α) (post : α → ℝ≥0∞) :
    post x ≤ wp⟦(pure x : OracleComp spec α)⟧ post := by
  vcstep

example (f : α → β) (oa : OracleComp spec α) (post : β → ℝ≥0∞) :
    wp⟦oa⟧ (post ∘ f) ≤ wp⟦f <$> oa⟧ post := by
  vcstep

example (c : Prop) [Decidable c] (a b : OracleComp spec α) (post : α → ℝ≥0∞) :
    (if c then wp⟦a⟧ post else wp⟦b⟧ post) ≤ wp⟦if c then a else b⟧ post := by
  vcstep
  · intro hc; simp [hc]
  · intro hc; simp [hc]

example (c : Prop) [Decidable c]
    (a : c → OracleComp spec α) (b : ¬c → OracleComp spec α) (post : α → ℝ≥0∞) :
    (if h : c then wp⟦a h⟧ post else wp⟦b h⟧ post) ≤ wp⟦dite c a b⟧ post := by
  vcstep
  · intro hc; simp [hc]
  · intro hc; simp [hc]

example (oa : OracleComp spec α) (n : ℕ) (pre : ℝ≥0∞) (post : List α → ℝ≥0∞)
    (h : pre ≤ ProgramLogic.wp (oa >>= fun x => oa.replicate n >>= fun xs => pure (x :: xs)) post) :
    pre ≤ wp⟦oa.replicate (n + 1)⟧ post := by
  vcstep
  exact h

example (t : spec.Domain) (post : spec.Range t → ℝ≥0∞) :
    (∫⁻ u, post u ∂OracleSpec.AnswerMeasure.toMeasure t) ≤
      wp⟦(query t : OracleComp spec (spec.Range t))⟧ post := by
  vcstep

example [SampleableType α] (post : α → ℝ≥0∞) :
    (∑' x, post x) / Nat.card α ≤ wp⟦($ᵗ α : ProbComp α)⟧ post := by
  vcstep

example (impl : QueryImpl spec (OracleComp spec))
    (hImpl : ∀ (t : spec.Domain),
      impl t =ᵈ (liftM (OracleSpec.query t) : OracleComp spec (spec.Range t)))
    (oa : OracleComp spec α) (post : α → ℝ≥0∞) :
    wp⟦simulateQ impl oa⟧ post = wp⟦oa⟧ post := by
  simpa using OracleComp.ProgramLogic.wp_simulateQ_eq impl hImpl oa post _

/-! ## Explicit and registered specifications -/

/-- An irreducible wrapper around `pure true`, used to test specification lookup. -/
@[irreducible] def wrappedTrue : OracleComp spec Bool := pure true

@[local spec] theorem triple_wrappedTrue :
    ⦃ 1 ⦄ wrappedTrue (spec := spec) ⦃ fun y => if y = true then 1 else 0 ⦄ := by
  simpa [wrappedTrue] using
    (triple_pure (spec := spec) true (fun y => if y = true then 1 else 0))

example :
    ⦃ (1 : ℝ≥0∞) ⦄ (wrappedTrue (spec := spec))
      ⦃ fun y => if y = true then (1 : ℝ≥0∞) else 0 ⦄ := by
  vcstep

example :
    ⦃ (1 : ℝ≥0∞) ⦄ (wrappedTrue (spec := spec)) ⦃ fun _ => (1 : ℝ≥0∞) ⦄ := by
  vcstep
  intro y
  split <;> simp

example :
    Std.WP.Triple (wrappedTrue (spec := spec)) (1 : ℝ≥0∞)
      (fun y => if y = true then (1 : ℝ≥0∞) else 0) estack⟨⟩ := by
  vcstep

example :
    (1 : ℝ≥0∞) ⊑
      Std.WP.wp (wrappedTrue (spec := spec)) (fun y => if y = true then (1 : ℝ≥0∞) else 0)
        estack⟨⟩ := by
  vcstep

/-- An irreducible wrapper around `pure true`, used to test a specification with an
auxiliary hypothesis. -/
@[irreducible] def wrappedTrueStep : OracleComp spec Bool := pure true

theorem triple_wrappedTrueStep (_haux : True) :
    ⦃ 1 ⦄ wrappedTrueStep (spec := spec) ⦃ fun y => if y = true then 1 else 0 ⦄ := by
  simpa [wrappedTrueStep] using
    (triple_pure (spec := spec) true (fun y => if y = true then 1 else 0))

/-- The hypothesis of `triple_wrappedTrueStep` is a verification condition of the step, which
`vcstep` closes. -/
example :
    ⦃ 1 ⦄ wrappedTrueStep (spec := spec) ⦃ fun y => if y = true then 1 else 0 ⦄ := by
  vcstep with triple_wrappedTrueStep

/-! ## `liftComp` -/

section LiftComp

variable {ι' : Type} {superSpec : OracleSpec ι'}
variable [OracleSpec.UniformAnswerMeasure superSpec]
variable [h : spec ⊂ₒ superSpec] [spec ˡ⊂ₒ superSpec]

example (oa : OracleComp spec α) (post : α → ℝ≥0∞) :
    wp⟦liftComp oa superSpec⟧ post = wp⟦oa⟧ post := by
  simpa using OracleComp.ProgramLogic.wp_liftComp
    (spec := spec) (superSpec := superSpec) oa post _

end LiftComp
