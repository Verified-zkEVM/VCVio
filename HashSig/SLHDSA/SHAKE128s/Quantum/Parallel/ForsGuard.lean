/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsEvaluate
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.GuardBudget
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.GuardBudget
import all HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsOverlay

/-!
# Paying for guard crossings by query points

Every lane can increase the masked occupancy by one unit of input trace.
The load-guard reserve therefore spends the width, independently of the
harmonic clock used to control the live score.
-/

public section
open Quantum QuantumRuntime
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open AdditiveOracle.Parallel AdaptiveFors ForsCoverage

variable {B : ℕ} {D S : Finset Bytes}
  (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
  (setup : Setup) (scope : SigningScope D setup.pk S)
local notation "DB" => Database D DigestBits
local notation "X" => QuantumGame.Address B
local notation "lanes" k => (Fin k → X × DigestBits)
local notation "raw" k => (Fin k → D × DigestBits)

/-- A routed and projected batch of width `k` increases the unsigned occupancy potential
by at most `k` times the incoming trace. -/
theorem occupancy_overlay_le
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (c : NonceCache) (h : List HashOutput) (k : ℕ) (E : QReg)
    (ρ : SubState (((lanes k) × E) × DB)) :
    let K := occupancyFactor (Y := DigestBits) (scope.unsigned c)
    potential K (overlayPost inside setup h k E ρ).matrix ≤
      potential K ρ.matrix + k * ENNReal.ofReal ρ.matrix.trace.re := by
  classical
  let A := QReg.of ((lanes k) × E)
  let C := QReg.of (((raw k) × (lanes k)) × E)
  let U := batchOutput D k A
  let pre : SubInstrument A C Unit := (before (baseAddress inside) (offsets setup h) k).frame E
  let post : SubInstrument C A Unit := (afterQuery (baseAddress inside) (offsets setup h) k).frame E
  let e : C ≃ (raw k) × A := Equiv.prodAssoc _ _ _
  let σ := localPost (A := A) (C := C) pre ρ
  let mid := projectedBatchPost setup h k (A := C) A e σ
  let K := occupancyFactor (Y := DigestBits) (scope.unsigned c)
  have local_le {R V : QReg} (op : SubInstrument R V Unit) (τ : SubState (R × DB)) :
      potential K ((op.frame DB).post τ ()).matrix ≤ potential K τ.matrix := by
    simpa only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton,
      DSubInstrument.matrix_post] using tsum_potential_frame_le K op τ.posSemidef
  refine (local_le (R := C) (V := A) post _).trans ?_
  refine (local_le (R := U) (V := C) (SubInstrument.relabel e.symm) mid).trans ?_
  refine (projected_fors_batch_le (κ := 1) ⟨zero_le_one, le_rfl⟩ setup separated scope c h
    0 k (A := C) A e σ.posSemidef).2.trans (add_le_add (local_le (R := A) (V := C) pre ρ)
      (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _))
  exact localPost_trace (A := A) (C := C) pre ρ

open Classical in
/-- The guard budget contracts across a complete public batch when the remaining
point reserve drops by the width. -/
theorem guard_overlay_le (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (Q n : ℕ) (c : NonceCache) (h : List HashOutput) (k : ℕ) (E : QReg)
    (ρ : SubState (((lanes k) × E) × DB)) :
    guardBudget (A := QReg.of ((lanes k) × E)) Q n (scope.unsigned c) h
        (overlayPost inside setup h k E ρ) ≤
      guardBudget (A := QReg.of ((lanes k) × E)) (Q + k) n (scope.unsigned c) h ρ := by
  have occ := occupancy_overlay_le inside setup scope separated c h k E ρ
  unfold guardBudget
  refine (add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (overlayPost_trace_le inside setup h k E ρ)) _) (mul_le_mul_right occ _)).trans_eq ?_
  rw [Nat.cast_add]
  ring

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
