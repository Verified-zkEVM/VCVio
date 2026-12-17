/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsBalance
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.WireBench

/-!
# Trace accounting regressions for parallel SHAKE-128s

A local operation with no outcomes discards all incoming mass. A terminal
submission preserves all mass up to the final coverage test.

Renormalizing the discarded branch or charging a round on submission breaks these checks.
-/

public section
open Quantum SLHDSA.SHAKE128s
open CanonicalOverlay CanonicalOverlay.Wire
open scoped ENNReal

variable {B : ℕ} {A : QReg} (setup : Setup) (initial : SubState A)

example (y : Game.Forgery) :
    exits setup (QuantumComp.pure y : Program B A) initial .terminal =
      ENNReal.ofReal initial.matrix.trace.re := by
  have b := exits_add setup (QuantumComp.pure y : Program B A) initial
  change 0 + (0 + _) = _ at b
  simpa only [zero_add] using b

/-- Terminate by an operation with empty outcome space. -/
noncomputable def abortProgram (B : ℕ) (A : QReg) : Program B A :=
  QuantumComp.primBind
    (L := operations) ⟨⟨Empty, fun _ => A, DSubInstrument.fail⟩, inferInstanceAs (Finite Empty)⟩
    fun z => Empty.elim z

example : exits setup (abortProgram B A) initial .discard =
    ENNReal.ofReal initial.matrix.trace.re := by
  have b := exits_add setup (abortProgram B A) initial
  have vanish (kind : Exit) (h : kind ≠ .discard) :
      exits setup (abortProgram B A) initial kind = 0 := by
    have empty (f : Empty → ℝ≥0∞) : 0 + (∑' z, f z) = 0 := by simp
    cases kind with
    | discard => exact (h rfl).elim
    | projection => exact empty _
    | terminal => exact empty _
  rw [vanish .projection (by decide), vanish .terminal (by decide), add_zero, add_zero] at b
  exact b

example (p : PublicKey → Program B A)
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds (2 ^ 40))
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 64))
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests (2 ^ 64)) :
    meanMass p initial < 674769 / 10 ^ 14 ∧
      structuralMass p initial canonicalDomain < 238419 / 10 ^ 12 :=
  ⟨meanMass_adaptive_work64_depth40 p initial depth work sign,
    structuralMass_work64_depth40 p initial _ (Finset.Subset.refl _) depth work⟩
