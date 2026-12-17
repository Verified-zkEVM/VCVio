/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SliceReadout
import all VCVio.Quantum.Oracle.Compressed.TotalTable
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Memo

/-!
# A uniform fixed table for the entire parallel execution

The diagonal blocks of the initial uniform register have equal weight.
Homogeneity moves that weight through each stopped execution, including
classical branches with zero surviving trace.
-/

public section
open Quantum Matrix OracleComp OracleSpec
open scoped ENNReal ComplexOrder Kronecker
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumRuntime QuantumComp ForsCoverage AdditiveOracle.Parallel

variable {B : ℕ} {D : Finset Bytes} {A : QReg}
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D) (setup : Setup)
    (tape : Bytes → HashOutput) (memo : Bytes → Digest) (key : Digest)
    (accept : RowEvent D) (H : D → DigestBits)
local notation "Addr" => QuantumGame.Address B
local notation "Table" => (D → DigestBits)

open Classical in
/-- Fresh FORS coverage of the parsed submission on the underlying raw table. -/
@[expose] noncomputable def coverageRow (D : Finset Bytes) : RowEvent D :=
  fun F y h log => decide (FreshCoveredDigest setup (rawBase D F) (loggedNonce log) h y log)

/-- Reading the compiled coverage effect recovers the fixed-table event. -/
theorem coverageTest_readsRows : ReadsRows (coverageTest setup D) (coverageRow setup D) := by
  classical
  intro U y c h log π hp
  let call := terminalCoverageCall D U setup (loggedNonce log) h y log
  let op := (purifiedRuntime D DigestBits).run₂ .instruments call
  have eq := LinearMap.congr_fun (QuantumRuntime.simulation₂
    (R₁ := purifiedRuntime D DigestBits) (R₂ := compressedRuntime D DigestBits)
    (V := compressTotalTable D DigestBits) .instruments intertwines_compressTotalTable_step
    call true) π
  unfold coverageTest
  rw [freshCoveredFinish_mk]
  erw [eq]
  refine (trace_mass_rows (A := U) (op.posSemidef_branch_apply true hp)).trans ?_
  refine tsum_congr fun F => ?_
  erw [evalRow_branch F call true π]
  unfold call
  rw [run₂_terminalCoverageCall]
  unfold coverageRow
  cases decide (FreshCoveredDigest setup (rawBase D F) (loggedNonce log) h y log)
  · rw [SubInstrument.branch_pure_of_ne (by decide : true ≠ false)]
    change ENNReal.ofReal (0 : Matrix (U × Unit) (U × Unit) ℂ).trace.re = 0
    simp
  · rw [SubInstrument.branch_pure_self]
    rfl

/-- Fixed-table mass scales linearly even at a signing or submission alias. -/
theorem fixedSlice_smul (p : Program B A) (h : List HashOutput) (log : Game.SigningLog)
    (ρ : Matrix (A × Unit) (A × Unit) ℂ) (r : ℝ) (hr : 0 ≤ r) :
    fixedSlice inside setup tape memo key accept H p h log ((r : ℂ) • ρ) =
      ENNReal.ofReal r * fixedSlice inside setup tape memo key accept H p h log ρ := by
  induction p using QuantumComp.inductionOn generalizing h log with
  | pure A y =>
    have eq (σ : Matrix (A × Unit) (A × Unit) ℂ) :
        fixedSlice inside setup tape memo key accept H (QuantumComp.pure y) h log σ =
          if submittedNonce y = some key then ENNReal.ofReal σ.trace.re
          else if accept H y h log then ENNReal.ofReal σ.trace.re else 0 := rfl
    rw [eq, eq, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, ENNReal.ofReal_mul hr]
    split_ifs <;> simp
  | primBind A o next ih =>
    let op := (LocalSig.Interp.instruments o.val).frame Unit
    rw [show ∀ σ, fixedSlice inside setup tape memo key accept H (primBind o next) h log σ =
      ∑' z, fixedSlice inside setup tape memo key accept H (next z) h log (op.branch z σ)
      from fun _ => rfl]
    change _ = ENNReal.ofReal r * ∑' z,
      fixedSlice inside setup tape memo key accept H (next z) h log (op.branch z ρ)
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun z => by rw [map_smul, ih]
  | queryBind A i E e next ih =>
    cases i with
    | inl k =>
      let pre := (SubInstrument.relabel e).frame Unit
      let op := ((parallelOracleQuery (fixedAnswer setup tape key H (B := B)) k).frame E).frame Unit
      have eq (σ : Matrix (A × Unit) (A × Unit) ℂ) :
          fixedSlice inside setup tape memo key accept H (queryBind (.inl k) E e next) h log σ =
            fixedSlice inside setup tape memo key accept H (next ()) h log
              (op.branch () (pre.branch () σ)) := rfl
      erw [eq, eq, map_smul, map_smul, ih]
      rfl
    | inr m =>
      let op := fixedSign inside setup memo H m E e h
      have eq (σ : Matrix (A × Unit) (A × Unit) ℂ) :
          fixedSlice inside setup tape memo key accept H (queryBind (.inr m) E e next) h log σ =
            if m.frame.map memo = some key then ENNReal.ofReal σ.trace.re
            else ∑' z : SigningResult, fixedSlice inside setup tape memo key accept H (next z.2)
              (referenceLedger Addr (.inr m) z h) (log ++ [⟨m, z.2⟩]) (op.branch z σ) := rfl
      erw [eq, eq]
      split
      · rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, ENNReal.ofReal_mul hr]
      · rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun z => by erw [map_smul, ih z.2]

/-- Starting with an empty compressed database gives the uniform average of
whole executions, with a single fixed raw table shared across all rounds. -/
theorem sliceRun_uniform (test : Terminal D) (read : ReadsRows test accept)
    (p : Program B A) (initial : SubState A) :
    sliceRun inside setup tape memo key test p [] []
      (initial.prod (SubState.basis Database.empty)).matrix =
    expectMass ($ᵗ Table) fun F => fixedSlice inside setup tape memo key accept F p [] []
      (initial.prod (SubState.basis ())).matrix := by
  let π := initial.matrix ⊗ₖ (uniformFunctionState D DigestBits).matrix
  have hp := initial.posSemidef.kronecker (uniformFunctionState D DigestBits).posSemidef
  have init : (initial.prod (SubState.basis (Database.empty : Database D DigestBits))).matrix =
      (compressTotalTable D DigestBits).amplifyLeft A π := by
    rw [SubState.matrix_prod, MatrixMap.amplifyLeft_kronecker, compressTotalTable,
      conj_compressAll_mul_basisMatrix_uniformFunctionState]
  rw [init, sliceRun_rows inside setup tape memo key accept test read p [] [] hp]
  unfold expectMass
  refine tsum_congr fun F => ?_
  rw [SampleableType.prEvent_uniformSample_eq_singleton, MatrixMap.amplifyLeft_kronecker,
    conj_evalRow_uniformFunctionState, kronecker_smul, SubState.matrix_prod]
  have positive : (0 : ℝ) < Fintype.card DigestBits := Nat.cast_pos.mpr Fintype.card_pos
  have eq : ((Fintype.card DigestBits : ℂ)⁻¹ ^ Fintype.card D) =
      (((Fintype.card DigestBits : ℝ)⁻¹ ^ Fintype.card D : ℝ) : ℂ) := by push_cast; rfl
  rw [eq, fixedSlice_smul _ _ _ _ _ _ _ _ _ _ _ _ (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos positive,
    ENNReal.ofReal_natCast, Fintype.card_fun (α := D) (β := DigestBits),
    Nat.cast_pow, ENNReal.inv_pow]

/-- The compiled coverage test on the stopped run reads the logged digest
on the same fixed table used for all signing measurements. -/
theorem sliceRun_coverage_uniform (p : Program B A) (initial : SubState A) :
    sliceRun inside setup tape memo key (coverageTest setup D) p [] []
      (initial.prod (SubState.basis Database.empty)).matrix =
    expectMass ($ᵗ Table) fun F =>
      fixedSlice inside setup tape memo key (coverageRow setup D) F p [] []
        (initial.prod (SubState.basis ())).matrix :=
  sliceRun_uniform inside setup tape memo key _ _ (coverageTest_readsRows setup) p initial

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
