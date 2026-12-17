/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsTrace
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsUnstopped

/-!
# Trace and total-table invariants for adaptive parallel calls

Local outcomes and signing preserve the compressed total-table support.
The entire signing instrument preserves the incoming trace after summing
over the private digest as well as the public bytes.
-/

public section
open Quantum
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumRuntime ForsCoverage AdditiveOracle.Parallel

variable {B : ℕ} {D : Finset Bytes} {A : QReg}
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D) (setup : Setup)
local notation "DB" => Database D DigestBits

/-- A dependent local instrument leaves the private table total at each outcome. -/
theorem total_frame {I : Type} {U : I → Type} [∀ i, Fintype (U i)]
    (op : DSubInstrument A I U) (ρ : SubState (A × DB)) (total : CompressedTotalTable ρ.matrix)
    (i : I) : CompressedTotalTable ((op.frame DB).post ρ i).matrix := by
  obtain ⟨σ, eq⟩ := compressedTotalTable_iff.mp total
  rw [DSubInstrument.matrix_post, eq]
  exact compressedTotalTable_iff.mpr ⟨_, LinearMap.congr_fun
    (DSubInstrument.Intertwines.frame_amplifyLeft op (compressTotalTable D DigestBits) i) σ⟩

/-- A call preserves totality independently of which signing records are live. -/
theorem total_overlay (h : List HashOutput) (k : ℕ) (E : QReg)
    (ρ : SubState (((Fin k → QuantumGame.Address B × DigestBits) × E) × DB))
    (total : CompressedTotalTable ρ.matrix) :
    CompressedTotalTable (overlayPost inside setup h k E ρ).matrix := by
  classical
  rw [overlayPost_matrix]
  exact total_routed _ _ k E (total.conj_of_commute_uniformAt _
    (commute_goodProjector_uniformAt _))

/-- Every signing branch uses a compressed execution on the same total table. -/
theorem total_sign (m : Message) (E : QReg) (e : A ≃ Unit × E)
    (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × DB))
    (total : CompressedTotalTable ρ.matrix) (z : SigningResult) :
    CompressedTotalTable (deferredPortPost inside setup (.inr m) E e c h ρ z).matrix := by
  erw [deferredPortPost_eq, DSubInstrument.matrix_post, branch_run₂]
  exact total.run_compressedRuntime .instruments _ _

/-- The compiled signing port preserves the trace for any installed nonce tape. -/
theorem sign_trace (m : Message) (E : QReg) (e : A ≃ Unit × E)
    (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × DB)) :
    ∑' z : SigningResult, ENNReal.ofReal
      (deferredPortPost inside setup (.inr m) E e c h ρ z).matrix.trace.re =
        ENNReal.ofReal ρ.matrix.trace.re := by
  let addr := baseAddress inside
  let R := QuantumRuntime.mk (QReg.of DB) (SubState.basis Database.empty)
    (projectedSteps D addr setup c.installed h)
  have step : (R.step (.inr m)).Lossless := by
    change (projectedSteps D addr setup c.installed h (.inr m)).Lossless
    rw [projectedSteps_inr]
    exact signStep_lossless D setup c.installed m
  have ll := R.lossless_queryStep step E e
  let op := R.queryStep (A := A) (.inr m) E e
  calc
    _ = ∑' z, ENNReal.ofReal ((op.branch z ρ.matrix).trace.re) := by
      refine tsum_congr fun z => ?_
      erw [← projectedPost_inr_eq_deferredPortPost D inside addr setup c h m E e ρ z,
        matrix_projectedPost]
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun b => op.trace_re_branch_apply_nonneg b ρ.posSemidef)
        (op.isCPTNIFamily.summable_trace_re_apply ρ.posSemidef),
        ← op.isCPTNIFamily.re_tsum_trace_apply, ll.tsum_trace_eq]

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
