/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsProjected

/-!
# Regression checks for parallel FORS accounting

Opposite response phases at a repeated address cancel. An empty batch cannot
raise the score. The mixed-state bound works with the SHAKE-128s ledger.

Counting repeated addresses before grouping phases breaks the cancellation example.
-/

public section

open Quantum Quantum.PhaseBatch Matrix SLHDSA.SHAKE128s
open CanonicalOverlay AdaptiveFors ForsCoverage
open scoped ENNReal ComplexOrder

theorem HashSigTest.ParallelFors.opposite_cancel {X Y : Type} [DecidableEq X] [AddCommGroup Y]
    (s : Finset X)
    (x : X) (χ : AddChar Y ℂ) :
    activeCount s ![(x, χ), (x, -χ)] = 0 := by
  have e : List.finRange 2 = [0, 1] := by decide
  simp only [activeCount, active, batchCharacter, e, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, cons_val_one, cons_val_fin_one,
    cons_val_zero, ne_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Decidable.not_not]
  intro y _
  change (if x = y then -χ else 0) + (if x = y then χ else 0) = 0
  by_cases he : x = y <;> simp [he]

variable {X : Type} [Fintype X] [DecidableEq X] (s : Finset X)
  (n : ℕ) (h : List HashOutput)

local notation "A" => X × DigestBits
local notation "D" => Database X DigestBits

example {ρ : Matrix ((Fin 0 → A) × D) ((Fin 0 → A) × D) ℂ} (hp : ρ.PosSemidef) :
    activeWeight s ρ ≤ 0 := by
  simpa using activeWeight_le s hp

example (k : ℕ) {ρ : Matrix ((Fin k → A) × D) ((Fin k → A) × D) ℂ} (hp : ρ.PosSemidef) :
    let K := kappaDatabaseScoreFactor (1 / 1024) liveParse 2 n (servedDisclosures h) s
    (QuantumRuntime.potential K
      (((compressedRuntime X DigestBits).batch.step ((), k)).branch () ρ)) ^ (2⁻¹ : ℝ) ≤
      (QuantumRuntime.potential K ρ) ^ (2⁻¹ : ℝ) +
      (ENNReal.ofReal (6 * (1 + 1 / 1024) * liveMean n h * activeWeight s ρ)) ^ (2⁻¹ : ℝ) := by
  rw [liveMean_eq]
  exact Batch.liveScore_active_le liveParse 2 n (servedDisclosures h) s
    (κ := 1 / 1024) (by norm_num [Set.mem_Icc]) k hp
