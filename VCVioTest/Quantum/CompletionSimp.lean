/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Foundations.Completion

/-!
# Simplification of completed instruments

A single call to `simp` must compute the output of a preparation, the missing
trace and both kinds of branch. It must preserve the original post-state.

Removing a simplification rule for either branch leaves its projection unevaluated.
-/

public section

open Quantum MatrixMap

variable {A B : Type*} [Fintype A] [Fintype B] {α : Type*}

example (M : Matrix A A ℂ) (σ : Matrix B B ℂ) (ρ : Matrix A A ℂ) :
    measurePrepare M σ ρ = (M * ρ).trace • σ := by simp

example (op : SubInstrument A B α) (ρ : Matrix A A ℂ) :
    op.lossFunctional ρ = ρ.trace - (op.total ρ).trace := by simp

example (op : SubInstrument A B α) (σ₀ : SubState B) (ρ : Matrix A A ℂ) :
    op.lossBranch σ₀ ρ = (ρ.trace - (op.total ρ).trace) • σ₀.matrix := by simp

example (op : SubInstrument A B α) (σ₀ : SubState B) (i : α) :
    (op.complete σ₀).branch (some i) = op.branch i := by simp

example (op : SubInstrument A B α) (σ₀ : SubState B) (ρ : SubState A)
    (i : α) : (op.complete σ₀).post ρ (some i) = op.post ρ i := by simp

example (op : SubInstrument A B α) (σ₀ : SubState B) :
    (op.complete σ₀).branch none = op.lossBranch σ₀ := by simp
