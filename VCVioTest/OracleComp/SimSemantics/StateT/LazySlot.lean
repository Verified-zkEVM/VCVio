/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import VCVio.OracleComp.SimSemantics.StateT.LazySlot
public import VCVio.OracleComp.Constructions.SampleableType.Basic

/-!
# Checks for eager and lazy sampling of a state slot

Checks of `VCVio/OracleComp/SimSemantics/StateT/LazySlot.lean` at small handlers in `ProbComp`.
A handler whose steps are `OracleComp.getOrSample` meets the conditions of the optional-slot
statement, also through `mapLens`. A handler that only reports whether the slot is full has
different eager and lazy laws, so it violates the commuting condition. A handler that uses a key
at most once answers `none` at the second use, and meets the conditions of the once-only
statement.
-/

public section

open OracleComp OracleSpec
open scoped PFunctor

namespace VCVioTest.LazySlot

/-! ## An optional slot

The state is a number and a slot `Option Bool`, selected by the second-projection lens. The checks
fail if the optional-slot statement or its `mapLens` form gains a hypothesis that
`OracleComp.getOrSample` does not meet, or stops elaborating through an ordinary import. The last
check is the negative case: the commuting condition fails for a handler whose eager and lazy laws
differ. -/

/-- The slot of the state `ℕ × Option Bool`. -/
abbrev slot : PFunctor.Lens.State (ℕ × Option Bool) (Option Bool) :=
  PFunctor.Lens.State.snd ℕ (Option Bool)

/-- Answer with the coin in the slot, drawing it when the slot is empty. -/
def readImpl : QueryImpl (Unit →ₒ Bool) (StateT (ℕ × Option Bool) ProbComp) where
  toFun _ := getOrSample slot ($ᵗ Bool)

/-- Answer whether the slot is full, and keep the state. -/
def peekImpl : QueryImpl (Unit →ₒ Bool) (StateT (ℕ × Option Bool) ProbComp) where
  toFun _ := StateT.mk fun s ↦ pure (s.2.isSome, s)

/-- Two queries. -/
def twoQueries : OracleComp (Unit →ₒ Bool) (Bool × Bool) := do
  let a ← query (spec := Unit →ₒ Bool) ()
  let b ← query (spec := Unit →ₒ Bool) ()
  pure (a, b)

/-- Two reads of the slot have the same output law with the coin drawn before the run and with
the coin drawn at the first read. -/
example (n : ℕ) :
    (do let v ← ($ᵗ Bool : ProbComp Bool)
        (simulateQ readImpl twoQueries).run' (slot.put (some v) (n, none))) =ᵈ
      (simulateQ readImpl twoQueries).run' (n, none) :=
  evalDistEq_simulateQ_run'_put_some readImpl slot ($ᵗ Bool) (fun _ ↦ True)
    (fun _ _ _ _ _ ↦ trivial)
    (fun _ _ _ hs ↦ get_ne_none_of_mem_support_run_getOrSample slot _ hs)
    (fun t _ _ hs ↦ by
      rw [show readImpl t = getOrSample slot ($ᵗ Bool) from rfl,
        bind_run_getOrSample_put_some slot _ hs])
    twoQueries (n, none) trivial rfl

/-- The lens of the left inclusion of `Unit →ₒ Bool` into `(Unit →ₒ Bool) + (Unit →ₒ Bool)`. -/
abbrev leftLens :
    PFunctor.Lens (Unit →ₒ Bool).toPFunctor ((Unit →ₒ Bool) + (Unit →ₒ Bool)).toPFunctor :=
  Sum.inl ⇆ fun _ ↦ id

/-- With left queries answered by `readImpl` and right queries by `peekImpl`, a computation
transported by the left-inclusion lens meets the conditions at the queries it can make. The
conditions fail at the right queries (next checks). -/
example (n : ℕ) :
    (do let v ← ($ᵗ Bool : ProbComp Bool)
        (simulateQ (readImpl + peekImpl) (twoQueries.mapLens leftLens)).run'
          (slot.put (some v) (n, none))) =ᵈ
      (simulateQ (readImpl + peekImpl) (twoQueries.mapLens leftLens)).run' (n, none) := by
  have hstep (t : Unit) :
      (readImpl + peekImpl) (leftLens.toFunA t) = getOrSample slot ($ᵗ Bool) :=
    QueryImpl.add_apply_inl readImpl peekImpl t
  have h := evalDistEq_simulateQ_mapLens_run'_fillView (readImpl + peekImpl) leftLens slot
    Option.isNone (some <$> ($ᵗ Bool : ProbComp Bool)) (fun _ ↦ True)
    (fun _ _ _ _ _ ↦ trivial)
    (fun t s _ he z hz ↦ by
      rw [hstep] at hz
      have hs : slot.get s ≠ none := by simpa [Option.isSome_iff_ne_none] using he
      simpa [Option.isSome_iff_ne_none] using
        get_ne_none_of_mem_support_run_getOrSample slot _ hs z hz)
    (fun t s _ he ↦ by
      rw [hstep, bind_map_left, bind_run_getOrSample_put_some slot _ (by simpa using he)]
      exact EvalDistEq.rfl)
    twoQueries (n, none) trivial rfl
  rwa [bind_map_left] at h

/-- The eager and lazy output laws of one query of `peekImpl` differ: the answer is `true` when
the coin is drawn before the query and `false` when the slot stays empty. -/
private lemma peek_eager_ne_lazy :
    ¬ ((($ᵗ Bool : ProbComp Bool) >>= fun v ↦
          (simulateQ peekImpl (query (spec := Unit →ₒ Bool) ())).run' (slot.put (some v) (0, none)))
        =ᵈ (simulateQ peekImpl (query (spec := Unit →ₒ Bool) ())).run' ((0 : ℕ), none)) := by
  intro h
  have h' := h.prEvent_eq (fun b ↦ b = true)
  simp [peekImpl] at h'

/-- A step of `peekImpl` violates the commuting condition of
`OracleComp.evalDistEq_simulateQ_run'_put_some`. It keeps a full slot full and preserves the
trivial invariant, so with the commuting condition that statement would make the eager and lazy
laws of one query equal. -/
example :
    ¬ ∀ s : ℕ × Option Bool, slot.get s = none →
      (do let v ← ($ᵗ Bool : ProbComp Bool); (peekImpl ()).run (slot.put (some v) s)) =ᵈ
        (do
          let z ← (peekImpl ()).run s
          let s' ← fillView slot Option.isNone (some <$> ($ᵗ Bool : ProbComp Bool)) z.2
          pure (z.1, s')) := fun hcomm ↦
  peek_eager_ne_lazy <| evalDistEq_simulateQ_run'_put_some peekImpl slot ($ᵗ Bool) (fun _ ↦ True)
    (fun _ _ _ _ _ ↦ trivial)
    (fun _ s _ hs z hz ↦ by
      simp [peekImpl] at hz
      simpa [hz] using hs)
    (fun _ s _ hs ↦ hcomm s hs)
    (query (spec := Unit →ₒ Bool) ()) (0, none) trivial rfl

/-! ## A key used at most once

The state is a slot `OracleComp.LazyOnce Bool` and a natural number, and the first-projection lens
selects the slot. Each query uses the key through `OracleComp.LazyOnce.consume`. The checks fail if
`consume` answers a second use with a key, or if it stops computing through an ordinary import.
They also fail if the once-only statement gains a hypothesis that `consume` does not meet. -/

/-- The key slot of the state `LazyOnce Bool × ℕ`. -/
abbrev keySlot : PFunctor.Lens.State (LazyOnce Bool × ℕ) (LazyOnce Bool) :=
  PFunctor.Lens.State.fst (LazyOnce Bool) ℕ

/-- Use the key at every query. -/
def useImpl : QueryImpl (Unit →ₒ Option Bool) (StateT (LazyOnce Bool × ℕ) ProbComp) where
  toFun _ := LazyOnce.consume keySlot ($ᵗ Bool)

/-- Two uses of the key. -/
def twoUses : OracleComp (Unit →ₒ Option Bool) (Option Bool × Option Bool) := do
  let a ← query (spec := Unit →ₒ Option Bool) ()
  let b ← query (spec := Unit →ₒ Option Bool) ()
  pure (a, b)

/-- With the key not drawn yet, the first use draws it and the second use answers `none`. -/
example (n : ℕ) :
    (simulateQ useImpl twoUses).run' (.uninit, n) =
      (fun v ↦ (some v, none)) <$> ($ᵗ Bool : ProbComp Bool) := by
  simp [twoUses, useImpl, LazyOnce.consume]

/-- With the key drawn before the run, the first use answers it and the second use answers
`none`. -/
example (n : ℕ) (v : Bool) :
    (simulateQ useImpl twoUses).run' (.ready v, n) = pure (some v, none) := by
  simp [twoUses, useImpl, LazyOnce.consume]

/-- Two uses of the key have the same output law with the key drawn before the run and with the
key drawn at the first use. -/
example (n : ℕ) :
    (do let v ← ($ᵗ Bool : ProbComp Bool)
        (simulateQ useImpl twoUses).run' (keySlot.put (.ready v) (.uninit, n))) =ᵈ
      (simulateQ useImpl twoUses).run' (.uninit, n) :=
  LazyOnce.evalDistEq_simulateQ_run'_put_ready useImpl keySlot ($ᵗ Bool) (fun _ ↦ True)
    (fun _ _ _ _ _ ↦ trivial)
    (fun _ _ _ hs ↦ LazyOnce.get_ne_uninit_of_mem_support_run_consume keySlot _ hs)
    (fun _ s _ hs ↦ by
      rw [show useImpl () = LazyOnce.consume keySlot ($ᵗ Bool) from rfl,
        LazyOnce.bind_run_consume_put_ready keySlot _ hs])
    twoUses (.uninit, n) trivial rfl

end VCVioTest.LazySlot
