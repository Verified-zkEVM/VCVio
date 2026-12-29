/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.ScheduleSharpness

/-!
# Finite and asymptotic tests of tagged parallel search

The address space has n + 2 elements. With four addresses a single batch
finds the nonuniform component with probability three quarters at every
positive width.

The tests detect a lost width factor or a schedule bound that charges for idle rounds.
-/

public section
namespace VCVioTest.TaggedSearch
open Quantum Quantum.AllowedTable.Parallel.TaggedDepth Filter

/-- With no queries the input is already in the rejecting subspace. -/
theorem zero_depth (n k : ℕ) [NeZero k] :
    experiment n k 0 (fun g => read (g ())) = 0 := by
  simp [experiment_success, success_eq, ReflectionDepth.success_eq]

/-- A four-address search makes one coherent call of arbitrary positive width. -/
theorem four_addresses (k : ℕ) [NeZero k] :
    experiment 2 k 1 (fun g => read (g ())) = 3 / 4 := by
  rw [experiment_success, success_eq, ReflectionDepth.success_eq, Nat.cast_one, mul_one,
    Real.sin_two_mul, mul_pow, mul_pow, sin_sq, cos_sq]
  norm_num [q]

/-- Width four and depth three give work twelve and exact multiplier thirty-six. -/
theorem width_four (K : ℝ) :
    (∀ᶠ n in atTop, experiment n 4 3 (fun g => read (g ())) ≤ K * rate n 4) ↔
      36 ≤ K := by
  rw [experiment_le_iff]
  norm_num

end VCVioTest.TaggedSearch

namespace VCVioTest.WidthSchedule
open Quantum.ScheduleSearch Filter

/-- Widths one, four and nine give the exact multiplier `(1 + 2 + 3)² = 36`. -/
theorem irregular (K : ℝ) :
    (∀ᶠ N : ℕ in atTop, ∀ g : Fin N, accept (run [1,4,9] g) ≤ K * (4 / (N : ℝ))) ↔
      36 ≤ K := by
  rw [eventually_accept_run_le_iff]
  have a : Real.sqrt 4 = 2 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have b : Real.sqrt 9 = 3 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  norm_num [roots, a, b]

/-- Two zero-width rounds have zero acceptance. -/
theorem idle_rounds (N : ℕ) (g : Fin N) (hn : 1 < N) :
    accept (run [0,0] g) = 0 := by
  rw [accept_run_eq _ hn (by simp; omega)]
  simp [theta]

end VCVioTest.WidthSchedule

/-! ## Zero angle

The success probability at angle zero must simplify without unfolding the search.
-/

example (d : ℕ) : Quantum.ReflectionDepth.success d 0 = 0 := by simp
