/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.ReadoutEffect
public import VCVio.Quantum.Oracle.Compressed.Parallel
public import VCVio.Quantum.Comp.HistorySimulation
public import VCVio.Quantum.Comp.HistoryEffectHybrid
public import VCVio.Quantum.Comp.HistoryEventHybrid

/-!
# Terminal readouts of history runs against the compressed oracle

A history run whose ports are programs against the random oracle can be run against the compressed
runtime, the purified runtime, or the oracle of one fixed function `F`. Compression intertwines the
purified run with the compressed run, and reading the function register at `F` intertwines it with
the run against `F` (`QuantumComp.intertwines_runWithHistory`).

Hence a terminal effect on the compressed database that, on the compression of every purified leaf
state, weighs each function `F` by its diagonal block exactly when a classical decision accepts the
leaf at `F`, has as its mass the uniform average over `F` of the accepted mass of the run against
`F` (`Quantum.historyEffectMass_compressedRuntime_eq_sum`). The stock readouts
(`Quantum.trace_conj_one_kronecker_readoutKraus_compress_purified`) have this form.
-/

public section

open Matrix
open scoped ENNReal ComplexOrder Kronecker

namespace Quantum

universe u v u' v' u₁ v₁ w z

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {L' : LocalSig.{u', v'}}
  {Z : QReg → Type w} {H : Type z} {A : QReg}
  (localHistory : ∀ {A : QReg} (o : L.Op A), L.Outcome o → H → H)
  (queryHistory : ∀ i, spec.Result i → H → H) (I : L.Interp) (I' : L'.Interp)
  (port : ∀ {A : QReg} (i : spec.Port) (E : QReg), (A ≃ spec.In i × E) → H →
    QuantumComp₂ L' (qromSpec X Y) A (QReg.of (spec.Out i × E)) (spec.Result i))

/-- The history run of a program whose ports are programs against the random oracle, run against
the runtime `R`. -/
noncomputable abbrev portHistoryRun (R : QuantumRuntime (qromSpec X Y))
    (x : QuantumComp L spec Z A) (h : H) :
    DSubInstrument (A × R.D) (H × (Σ u, Z u)) (fun b => b.2.1 × R.D) :=
  QuantumComp.runWithHistory R.D localHistory queryHistory (fun o _ => (I o).frame R.D)
    (fun i E e h => R.run₂ I' (port i E e h)) x h

/-- Compression intertwines the purified history run with the compressed history run. -/
theorem intertwines_portHistoryRun_purified_compressed (x : QuantumComp L spec Z A) (h : H) :
    DSubInstrument.Intertwines
      ((MatrixMap.conj (compressAll X Y * basisMatrix Database.ofFun)).amplifyLeft A)
      (fun b : H × (Σ u, Z u) =>
        (MatrixMap.conj (compressAll X Y * basisMatrix Database.ofFun)).amplifyLeft b.2.1)
      (portHistoryRun localHistory queryHistory I I' port (purifiedRuntime X Y) x h)
      (portHistoryRun localHistory queryHistory I I' port (compressedRuntime X Y) x h) :=
  QuantumComp.intertwines_runWithHistory localHistory queryHistory _
    (fun o _ => DSubInstrument.Intertwines.frame_amplifyLeft (I o) _)
    (fun i E e h a => QuantumRuntime.simulation₂ (R₁ := purifiedRuntime X Y)
      (R₂ := compressedRuntime X Y) I'
      (fun i r => intertwines_purifiedRuntime_compressedRuntime_step i r) (port i E e h) a) x h

/-- Reading the function register at `F` intertwines the purified history run with the history
run against the oracle of `F`. -/
theorem intertwines_portHistoryRun_purified_additive (F : X → Y) (x : QuantumComp L spec Z A)
    (h : H) :
    DSubInstrument.Intertwines ((MatrixMap.conj (evalRow F)).amplifyLeft A)
      (fun b : H × (Σ u, Z u) => (MatrixMap.conj (evalRow F)).amplifyLeft b.2.1)
      (portHistoryRun localHistory queryHistory I I' port (purifiedRuntime X Y) x h)
      (portHistoryRun localHistory queryHistory I I' port (additiveOracleRuntime F) x h) :=
  QuantumComp.intertwines_runWithHistory localHistory queryHistory _
    (fun o _ => DSubInstrument.Intertwines.frame_amplifyLeft (I o) _)
    (fun i E e h a => QuantumRuntime.simulation₂ (R₁ := purifiedRuntime X Y)
      (R₂ := additiveOracleRuntime F) (V := MatrixMap.conj (evalRow F)) I' (fun i r => by
      change (MatrixMap.conj (oracleUnitary F)).amplify Unit ∘ₗ
          (MatrixMap.conj (evalRow F)).amplifyLeft (X × Y) =
        (MatrixMap.conj (evalRow F)).amplifyLeft (X × Y) ∘ₗ
          MatrixMap.conj (tableOracle (id : (X → Y) → X → Y))
      rw [MatrixMap.amplify_conj, MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul,
        ← MatrixMap.conj_mul, oracleUnitary_kronecker_one_mul_one_kronecker_evalRow])
      (port i E e h) a) x h

variable [Nonempty Y]

/-- **Terminal readouts against the compressed oracle.** If the terminal effect `O b` of every leaf
weighs, on the compression of every purified leaf state, each function `F` by its diagonal block
exactly when `accept F b` holds, then the effect mass of the compressed history run is the uniform
average over `F` of the accepted mass of the history run against the oracle of `F`. -/
theorem historyEffectMass_compressedRuntime_eq_sum
    (O : ∀ b : H × (Σ u, Z u), Matrix (b.2.1 × Database X Y) (b.2.1 × Database X Y) ℂ)
    (accept : (X → Y) → H × (Σ u, Z u) → Bool)
    (readout : ∀ b (π : Matrix (b.2.1 × (X → Y)) (b.2.1 × (X → Y)) ℂ),
      (MatrixMap.conj (O b)
          ((MatrixMap.conj (compressAll X Y * basisMatrix Database.ofFun)).amplifyLeft b.2.1
            π)).trace =
        ∑ F : X → Y, if accept F b then ((MatrixMap.conj (evalRow F)).amplifyLeft b.2.1 π).trace
          else 0)
    (x : QuantumComp L spec Z A) (h : H) (ρ : SubState A) :
    QuantumComp.historyEffectMass localHistory queryHistory (compressedRuntime X Y).D
        (fun o _ => (I o).frame _) (fun i E e h => (compressedRuntime X Y).run₂ I' (port i E e h))
        O x h (ρ.matrix ⊗ₖ (SubState.basis (Database.empty : Database X Y)).matrix) =
      ∑ F : X → Y, ((Fintype.card Y : ℝ≥0∞) ^ Fintype.card X)⁻¹ *
        QuantumComp.historyEventMass localHistory queryHistory (additiveOracleRuntime F).D
          (fun o _ => (I o).frame _)
          (fun i E e h => (additiveOracleRuntime F).run₂ I' (port i E e h))
          (accept F) x h (ρ.matrix ⊗ₖ (SubState.basis ()).matrix) := by
  classical
  -- The compressed leaf states are the compressions of the purified leaf states.
  have compressed (b : H × (Σ u, Z u)) :
      (portHistoryRun localHistory queryHistory I I' port (compressedRuntime X Y) x h).branch b
          (ρ.matrix ⊗ₖ (SubState.basis (Database.empty : Database X Y)).matrix) =
        (MatrixMap.conj (compressAll X Y * basisMatrix Database.ofFun)).amplifyLeft b.2.1
          ((portHistoryRun localHistory queryHistory I I' port (purifiedRuntime X Y) x h).branch b
            (ρ.matrix ⊗ₖ (uniformFunctionState X Y).matrix)) := by
    rw [← conj_compressAll_mul_basisMatrix_uniformFunctionState,
      ← MatrixMap.amplifyLeft_kronecker]
    exact LinearMap.congr_fun
      (intertwines_portHistoryRun_purified_compressed localHistory queryHistory I I' port x h b) _
  -- The leaf states against `F` are the blocks of `F`, rescaled.
  have additive (F : X → Y) (b : H × (Σ u, Z u)) :
      ((MatrixMap.conj (evalRow F)).amplifyLeft b.2.1
          ((portHistoryRun localHistory queryHistory I I' port (purifiedRuntime X Y) x h).branch b
            (ρ.matrix ⊗ₖ (uniformFunctionState X Y).matrix))).trace =
        (((Fintype.card Y : ℝ)⁻¹ ^ Fintype.card X : ℝ) : ℂ) *
          ((portHistoryRun localHistory queryHistory I I' port (additiveOracleRuntime F) x h).branch
            b (ρ.matrix ⊗ₖ (SubState.basis ()).matrix)).trace := by
    have hi : (portHistoryRun localHistory queryHistory I I' port (additiveOracleRuntime F) x
          h).branch b ((MatrixMap.conj (evalRow F)).amplifyLeft A
            (ρ.matrix ⊗ₖ (uniformFunctionState X Y).matrix)) =
        (MatrixMap.conj (evalRow F)).amplifyLeft b.2.1
          ((portHistoryRun localHistory queryHistory I I' port (purifiedRuntime X Y) x h).branch b
            (ρ.matrix ⊗ₖ (uniformFunctionState X Y).matrix)) :=
      LinearMap.congr_fun
        (intertwines_portHistoryRun_purified_additive localHistory queryHistory I I' port F x h b) _
    rw [MatrixMap.amplifyLeft_kronecker, conj_evalRow_uniformFunctionState, kronecker_smul] at hi
    erw [LinearMap.map_smul] at hi
    rw [← hi]
    erw [Matrix.trace_smul]
    rw [smul_eq_mul]
    push_cast
    rfl
  have hN : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hc : (0 : ℝ) ≤ (Fintype.card Y : ℝ)⁻¹ ^ Fintype.card X :=
    pow_nonneg (inv_nonneg.mpr hN.le) _
  have nonneg (F : X → Y) (b : H × (Σ u, Z u)) :
      0 ≤ ((portHistoryRun localHistory queryHistory I I' port (additiveOracleRuntime F) x h).branch
        b (ρ.matrix ⊗ₖ (SubState.basis ()).matrix)).trace.re :=
    (DSubInstrument.posSemidef_branch_apply
      (portHistoryRun localHistory queryHistory I I' port (additiveOracleRuntime F) x h) b
      (ρ.posSemidef.kronecker (SubState.basis ()).posSemidef)).trace_re_nonneg
  have hcE : ENNReal.ofReal ((Fintype.card Y : ℝ)⁻¹ ^ Fintype.card X) =
      ((Fintype.card Y : ℝ≥0∞) ^ Fintype.card X)⁻¹ := by
    rw [ENNReal.ofReal_pow (inv_nonneg.mpr hN.le), ENNReal.ofReal_inv_of_pos hN,
      ENNReal.ofReal_natCast, ENNReal.inv_pow]
  have leaf (b : H × (Σ u, Z u)) :
      ENNReal.ofReal (MatrixMap.conj (O b)
        ((portHistoryRun localHistory queryHistory I I' port (compressedRuntime X Y) x h).branch b
          (ρ.matrix ⊗ₖ (SubState.basis (Database.empty : Database X Y)).matrix))).trace.re =
        ∑ F : X → Y, ((Fintype.card Y : ℝ≥0∞) ^ Fintype.card X)⁻¹ *
          (if accept F b then ENNReal.ofReal
            ((portHistoryRun localHistory queryHistory I I' port (additiveOracleRuntime F) x
              h).branch b (ρ.matrix ⊗ₖ (SubState.basis ()).matrix)).trace.re else 0) := by
    rw [compressed]
    erw [readout]
    rw [Complex.re_sum]
    simp only [apply_ite Complex.re, additive, Complex.re_ofReal_mul, Complex.zero_re]
    rw [ENNReal.ofReal_sum_of_nonneg fun F _ => by
      split_ifs
      · exact mul_nonneg hc (nonneg F b)
      · exact le_rfl]
    refine Finset.sum_congr rfl fun F _ => ?_
    split_ifs
    · rw [ENNReal.ofReal_mul hc, hcE]
    · simp
  rw [QuantumComp.historyEffectMass_eq_tsum]
  simp only [QuantumComp.historyEventMass_eq_branchWeight, DSubInstrument.branchWeight_eq_tsum]
  rw [tsum_congr leaf, Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  simp only [ENNReal.tsum_mul_left]

end Quantum
