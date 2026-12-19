/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.AllowedTable
public import VCVio.Quantum.Oracle.Compressed.TensorRight

/-!
# Simplification of table entries and query amplitudes

The public coordinate formulas and tensor map simplify without unfolding the implementation.

These examples detect any loss of simplification for cell amplitudes, tensors or restrictions.
-/

public section

open Quantum AllowedTable MatrixMap
open scoped Kronecker

variable {X Y C T : Type} [Fintype C] [DecidableEq Y] [Fintype Y]

example (M : C → Matrix Y Y ℂ) (f g : C → Y) :
    AllowedTable.piKron M f g = ∏ c, M c (f c) (g c) := by simp

example (A : Finset Y) : star (AllowedTable.cellUniform A) = AllowedTable.cellUniform A := by simp

example (a : Y) : cellAmp Finset.univ a = (Real.sqrt (Fintype.card Y))⁻¹ := by simp

example [DecidableEq X] (v : EuclideanSpace ℂ ((X × Y) × T)) (x : X)
    (p : (X × Y) × T) :
    (restrictInput v x).ofLp p = if p.1.1 = x then v.ofLp p else 0 := by simp

example [DecidableEq C] (c : C) (a b : Y) (r : {j // j ≠ c} → Y) :
    Function.update ((Equiv.funSplitAt c Y).symm (a, r)) c b =
      (Equiv.funSplitAt c Y).symm (b, r) := by simp

variable {D G : Type*}

example (M : Matrix G G ℂ) (ρ : Matrix D D ℂ) :
    tensorRight D M ρ = ρ ⊗ₖ M := by simp
