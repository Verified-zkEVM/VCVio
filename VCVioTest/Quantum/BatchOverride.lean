/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.BatchOverride

/-!
# Coherent batch regression tests

Duplicate lanes count once in the footprint, and constant lanes count zero.

Counting duplicate addresses twice or treating a constant route as a cell breaks these tests.
-/

public section

open Quantum.AllowedTable.Parallel

example : footprint (fun (_ : Unit) (_ : Fin 3) => Sum.inl (α := Fin 2) (β := Fin 2) 0) () =
    {0} := by decide

example : footprint (fun (_ : Unit) (_ : Fin 2) => Sum.inr (α := Fin 2) (β := Fin 2) 1) () =
    ∅ := by decide

example (route : Unit → Fin 0 → Fin 2 ⊕ Fin 2) : footprint route () = ∅ := by
  exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (footprint_card route ()))
