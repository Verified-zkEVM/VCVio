/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsRuntime
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.SigningState
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.SigningState
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Occupancy

/-!
# FORS occupancy and signing after parallel queries

The occupancy reserve records the cost of reading a digest at a fresh uniform nonce.
The live score and the reserve are both bounded on the incoming state of a whole batch.
-/

public section

open Quantum Matrix
open scoped ENNReal ComplexOrder
namespace SLHDSA.SHAKE128s.AdaptiveFors.Batch
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y]

private theorem occupancy_slot (mask : Finset X) {k : ℕ} (i : Fin k)
    {ρ : Matrix ((Fin k → X × Y) × Database X Y) ((Fin k → X × Y) × Database X Y) ℂ}
    (pos : ρ.PosSemidef) :
    let K := occupancyFactor (Y := Y) mask
    QuantumRuntime.potential K ((((compressedRuntime X Y).step ()).lift
      (Subsystem.piWithMemory i (QReg.of (X × Y)) (QReg.of (Database X Y)))).branch () ρ) ≤
        QuantumRuntime.potential K ρ + ENNReal.ofReal ρ.trace.re := by
  let R := compressedRuntime X Y
  let A := QReg.of (Fin k → X × Y)
  let E := QReg.of ({j : Fin k // j ≠ i} → X × Y)
  let split : A ≃ (qromSpec X Y).In () × E := Equiv.funSplitAt i (X × Y)
  intro K
  let Q := R.queryStep () E split
  let restore := (SubInstrument.relabel split.symm).frame R.D
  have eq := R.queryStep_bind_relabel_symm (A := A) () E split
  have obs := congrArg (fun p : SubInstrument (A × R.D) (A × R.D) Unit =>
    QuantumRuntime.potential K (p.branch () ρ)) eq
  have frame := QuantumRuntime.tsum_potential_frame_le K (SubInstrument.relabel split.symm)
    (Q.posSemidef_branch_apply () pos)
  have bound : QuantumRuntime.potential K (restore.branch () (Q.branch () ρ)) ≤
      QuantumRuntime.potential K ρ + ENNReal.ofReal ρ.trace.re :=
    (by simpa [restore] using frame :
      QuantumRuntime.potential K (restore.branch () (Q.branch () ρ)) ≤
        QuantumRuntime.potential K (Q.branch () ρ)).trans
      (occupancyPotential_queryStep_le mask E split pos)
  apply le_trans (le_of_eq obs.symm)
  change QuantumRuntime.potential K ((Q.bind fun _ => restore).branch () ρ) ≤ _
  simpa only [SubInstrument.bind, DSubInstrument.branch_bind_unit, LinearMap.comp_apply] using bound

/-- A width-k compressed batch adds at most k times its incoming trace to the
expected number of occupied cells in a fixed mask. The slots may be entangled. -/
theorem occupancy_batch (mask : Finset X) (k : ℕ)
    {ρ : Matrix ((Fin k → X × Y) × Database X Y) ((Fin k → X × Y) × Database X Y) ℂ}
    (pos : ρ.PosSemidef) :
    let K := occupancyFactor (Y := Y) mask
    QuantumRuntime.potential K (((compressedRuntime X Y).batch.step ((), k)).branch () ρ) ≤
      QuantumRuntime.potential K ρ + k * ENNReal.ofReal ρ.trace.re := by
  intro K
  let slot := fun (i : Fin k) => ((compressedRuntime X Y).step ()).lift
    (Subsystem.piWithMemory i (QReg.of (X × Y)) (QReg.of (Database X Y)))
  suffices aux : ∀ (is : List (Fin k)) {σ : Matrix
      ((Fin k → X × Y) × Database X Y) ((Fin k → X × Y) × Database X Y) ℂ}, σ.PosSemidef →
      QuantumRuntime.potential K ((SubInstrument.sequenceUnit slot is).branch () σ) ≤
        QuantumRuntime.potential K σ + is.length * ENNReal.ofReal σ.trace.re by
    change QuantumRuntime.potential K
      ((SubInstrument.sequenceUnit slot (List.finRange k)).branch () ρ) ≤ _
    simpa only [List.length_finRange] using aux (List.finRange k) pos
  intro is
  induction is with
  | nil => intro σ hσ; simp [SubInstrument.pure]
  | cons i is ih =>
    intro σ hσ
    rw [SubInstrument.sequenceUnit_cons, SubInstrument.bind, DSubInstrument.branch_bind_unit,
      LinearMap.comp_apply]
    have hstep := occupancy_slot mask i hσ
    have ht := ENNReal.ofReal_le_ofReal ((slot i).trace_re_branch_apply_le () hσ)
    calc
      _ ≤ _ := ih ((slot i).posSemidef_branch_apply () hσ)
      _ ≤ (QuantumRuntime.potential K σ + ENNReal.ofReal σ.trace.re) +
          is.length * ENNReal.ofReal σ.trace.re := add_le_add hstep (by gcongr)
      _ = _ := by simp [Nat.cast_add, add_mul, add_assoc, add_left_comm, add_comm]

/-- The same batch charge holds with an entangled spectator and a caller-chosen
layout of the query registers. -/
theorem occupancy_batch_queryStep (mask : Finset X) (k : ℕ) {A : QReg}
    (E : QReg) (ports : A ≃ (Fin k → X × Y) × E)
    {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ} (pos : ρ.PosSemidef) :
    let K := occupancyFactor (Y := Y) mask
    QuantumRuntime.potential K
      ((((compressedRuntime X Y).batch.queryStep ((), k) E ports).branch ()) ρ) ≤
      QuantumRuntime.potential K ρ + k * ENNReal.ofReal ρ.trace.re := by
  intro K
  have eq := QuantumRuntime.potential_queryStep (compressedRuntime X Y).batch K
    ((), k) E ports () ρ
  apply eq.le.trans
  have bound := occupancy_batch mask k (QuantumRuntime.posSemidef_callInput ports pos)
  dsimp only at bound
  rw [QuantumRuntime.potential_callInput, QuantumRuntime.trace_callInput] at bound
  exact bound

open ForsCoverage

private theorem weight_add_occupancy_batch (mask : Finset X) (k : ℕ)
    (w : Database X Y → ℝ) {rate : ℝ} (hrate : 0 ≤ rate)
    {ρ : Matrix ((Fin k → X × Y) × Database X Y) ((Fin k → X × Y) × Database X Y) ℂ}
    (pos : ρ.PosSemidef) :
    let W := QReg.of (Fin k → X × Y)
    let post : Matrix ((Fin k → X × Y) × Database X Y) ((Fin k → X × Y) × Database X Y) ℂ :=
      ((compressedRuntime X Y).batch.step ((), k)).branch () ρ
    databaseWeight (W := W) (fun db => w db + rate * occupiedCount mask db) post ≤
      databaseWeight (W := W) w post +
        rate * (databaseWeight (W := W) (occupiedCount mask) ρ + k * ρ.trace.re) := by
  intro W post
  have nonneg (db : Database X Y) : 0 ≤ occupiedCount mask db :=
    by unfold occupiedCount; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have occ := occupancy_batch mask k pos
  have hr := databaseWeight_nonneg (W := W) _ nonneg pos
  have ht : 0 ≤ ρ.trace.re := pos.trace_nonneg.1
  have pop : databaseWeight (W := W) (occupiedCount mask) post ≤
      databaseWeight (W := W) (occupiedCount mask) ρ + k * ρ.trace.re := by
    apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hr (mul_nonneg (by positivity) ht))).mp
    rw [ENNReal.ofReal_add hr (mul_nonneg (by positivity) ht),
      ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast,
      ofReal_databaseWeight_eq_potential (W := W) _ nonneg post,
      ofReal_databaseWeight_eq_potential (W := W) _ nonneg ρ]
    exact occ
  have split : databaseWeight (W := W) (fun db => w db + rate * occupiedCount mask db) post =
      databaseWeight (W := W) w post +
        rate * databaseWeight (W := W) (occupiedCount mask) post := by
    simp only [databaseWeight, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [split]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left pop hrate)

/-- Convert an amplitude bound in extended reals to a bound on the final weight. -/
private theorem weight_le {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r)
    (h : (ENNReal.ofReal x) ^ (2⁻¹ : ℝ) ≤
      (ENNReal.ofReal y) ^ (2⁻¹ : ℝ) + (ENNReal.ofReal r) ^ (2⁻¹ : ℝ)) :
    x ≤ (√y + √r) ^ 2 := by
  apply (Real.sqrt_le_left (by positivity)).mp
  have b := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hx,
    ENNReal.toReal_ofReal hy, ENNReal.toReal_ofReal hr] at b
  simpa only [Real.sqrt_eq_rpow, one_div] using b

/-- One coherent batch followed by a fresh signing read. The candidate score is
charged against the pre-batch state, and the occupancy reserve retires the whole
nonce family. Only the address actually read leaves the set of eligible candidates. -/
theorem batch_then_sign_le {R : Type} [Fintype R] [Nonempty R] {κ : ℝ}
    (hκ : κ ∈ Set.Ioc 0 1)
    (k : ℕ) (parse : Y → View) (τ : ℝ) (n : ℕ) (d : Disclosures)
    (eligible mask : Finset X) (addr : R ↪ X) (counted : ∀ r, addr r ∈ mask)
    {ρ : Matrix ((Fin k → X × Y) × Database X Y) ((Fin k → X × Y) × Database X Y) ℂ}
    (pos : ρ.PosSemidef) :
    let W := QReg.of (Fin k → X × Y)
    let post : Matrix (W × Database X Y) (W × Database X Y) ℂ :=
      ((compressedRuntime X Y).batch.step ((), k)).branch () ρ
    let rate := kappaReserve κ / (Fintype.card R : ℝ)
    freshReadWeight (W := W) addr (fun r y db =>
      kappaDatabaseScore κ parse τ n (disclose d (parse y)) (eligible.erase (addr r)) db +
        rate * occupiedCount (mask \ Finset.univ.map addr) db) post ≤
      (√(databaseWeight (W := W) (kappaDatabaseScore κ parse τ (n + 1) d eligible) ρ) +
        √(6 * (1 + κ) * meanCandidatePotential parse (n + 1) d *
          PhaseBatch.activeWeight eligible ρ)) ^ 2 +
      rate * (databaseWeight (W := W) (occupiedCount mask) ρ + k * ρ.trace.re) := by
  intro W post rate
  have pp : post.PosSemidef :=
    ((compressedRuntime X Y).batch.step ((), k)).posSemidef_branch_apply () pos
  have hr : 0 ≤ rate := div_nonneg (kappaReserve_nonneg hκ.1) (Nat.cast_nonneg _)
  refine (freshReadWeight_kappaCoverage_le (W := W) hκ parse τ n d eligible mask addr
    counted pp).trans ((weight_add_occupancy_batch mask k _ hr pos).trans (add_le_add ?_ le_rfl))
  have hc : κ ∈ Set.Icc 0 1 := ⟨hκ.1.le, hκ.2⟩
  have nn db : 0 ≤ kappaDatabaseScore κ parse τ (n + 1) d eligible db :=
    (kappaDatabaseScore_mem_Icc hc ..).1
  have hm := meanCandidatePotential_nonneg parse (n + 1) d
  have hw : 0 ≤ PhaseBatch.activeWeight eligible ρ := by
    unfold PhaseBatch.activeWeight
    rw [MatrixMap.conj_apply]
    exact (pos.mul_mul_conjTranspose_same _).trace_re_nonneg
  have hk := hκ.1
  apply weight_le (databaseWeight_nonneg (W := W) _ nn pp)
    (databaseWeight_nonneg (W := W) _ nn pos) (by positivity)
  rw [ofReal_databaseWeight_eq_potential (W := W) _ nn post,
    ofReal_databaseWeight_eq_potential (W := W) _ nn ρ]
  exact liveScore_active_le parse τ (n + 1) d eligible hc k pos

end SLHDSA.SHAKE128s.AdaptiveFors.Batch
