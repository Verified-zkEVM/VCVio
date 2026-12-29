/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.TaggedBatch

/-!
# Public tags on coherent batches

The examples cover absent and colliding tags, a batch of width zero,
and coherent access to a shared hidden tuple through an arbitrary sequence
of user addresses.

The tests detect a missing owner, an extra charge for an empty batch or a uniqueness assumption.
-/

public section

open Quantum Quantum.AllowedTable Quantum.AllowedTable.Parallel Matrix
open scoped ComplexOrder

example : tagOwners (fun _ : Fin 2 => false) (fun (_ : Unit) (_ : Fin 1) => true) () 0 = ∅ :=
  by decide

example : (tagOwners (fun _ : Fin 2 => true) (fun (_ : Unit) (_ : Fin 1) => true) () 0).card = 2 :=
  by decide

example (u : Fin 3) :
    ((Finset.univ.filter fun f : Fin 3 → Bool => f u = true).card : ℝ) /
      Fintype.card (Fin 3 → Bool) = 1 / 2 := by
  rw [coordinate_hit_fraction u (fun b : Bool => b)]
  rw [show (Finset.univ.filter fun b : Bool => b = true).card = 1 by decide]
  norm_num

example (owners : Unit → Fin 0 → Finset Bool)
    (ρ : Matrix ((Unit × Unit) × Unit) ((Unit × Unit) × Unit) ℂ) (u : Bool) :
    ownerMass owners ρ u = 0 := by simp [ownerMass]

/-- Each lane can read a different user or revisit the same one. Only one
hidden value out of eight changes its answer. The bound works for every
positive input, including superpositions of different address tuples. -/
example {n k : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] [AddCommGroup Y] (y : Y)
    (ρ : Matrix (((Fin k → Fin n) × (Fin k → Y)) × (Unit → Y))
      (((Fin k → Fin n) × (Fin k → Y)) × (Unit → Y)) ℂ) (hρ : ρ.PosSemidef) :
    (MatrixMap.conj (blockDiagonal (difference (fun _ : Unit => Finset.univ)
      (fun _ _ _ => (0 : Y))
      (fun (g : Fin n → Fin 8) _ (x : Fin k → Fin n) i => if g (x i) = 0 then y else 0)) *
      tensorColumn (AllowedTable.uniformState (Fin n → Fin 8)).ofLp) ρ).trace.re ≤
        ρ.trace.re * (k * (1 / 2 : ℝ)) := by
  let route : (Fin k → Fin n) → Fin k → Unit ⊕ Y := fun _ _ => .inr 0
  have h := tagged_trace_le (fun _ : Unit => (Finset.univ : Finset Y)) route
    (fun _ => Finset.univ_nonempty) (fun _ _ _ => (0 : Y)) (fun _ _ _ _ => rfl)
    (fun (g : Fin n → Fin 8) _ (x : Fin k → Fin n) i => if g (x i) = 0 then y else 0)
    (tag := id) Function.injective_id (fun x i => x i)
    (fun _ z _ _ => decide (z = 0)) (by
      intro g x i hg f
      have hn : g (x i) ≠ 0 := by simpa using hg (x i) rfl
      exact ite_eq_right hn)
    (δ := 1 / 8) (p := 0) (by norm_num) (by
      intro x i u _
      norm_num [show (Finset.univ.filter fun z : Fin 8 => z = 0).card = 1 by decide])
    (by intro x i; simp [laneLoss, route]) hρ
  norm_num at h ⊢
  exact h
