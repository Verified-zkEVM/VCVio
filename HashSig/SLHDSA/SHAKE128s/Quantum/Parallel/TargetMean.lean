/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.TargetHistory
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.TargetZero
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.VerifierMean
import all HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.VerifierMean
import all HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ProjectionMean

/-!
# Mean structural target charge

The canonical domain contains each structural input named by a first read.
The public-root fibres share the projection budget even when different
public keys induce different workspace and signing histories.
-/

public section
open Quantum OracleComp OracleSpec MeasureTheory
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open SLHDSA.SHAKE128s.CanonicalGraph ForsCoverage RandomizerGate

local notation "Draw" => (Digest × Digest) × (Cells × Padding)
variable {A : QReg} {B : ℕ} (p : PublicKey → Program B A) (initial : SubState A)

/-- Terminal target budget in terms of total direct work. -/
@[expose] noncomputable def targetPrice (Q : ℕ) : ℝ≥0∞ :=
  2 * (projectionRate * Q + 3824 / 2 ^ 128)

private theorem target_cells_le (prf seed : Digest) (padding : Padding) {Q : ℕ}
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q) :
    let env : Cells → Setup := fun x => ⟨prf, seed, (x, padding)⟩
    ∑ x, atRoot p initial projectedTarget (env x) (env x).pk ≤
      ∑ _ : Cells, targetPrice Q := by
  intro env
  let root := fun x => (env x).pk.root
  rw [← Finset.sum_fiberwise _ root, ← Finset.sum_fiberwise Finset.univ root
    (fun _ => targetPrice Q)]
  refine Finset.sum_le_sum fun r _ => ?_
  let s := Finset.univ.filter fun x => root x = r
  let pk : PublicKey := ⟨seed, r⟩
  have he (x) (hx : x ∈ s) : (env x).pk = pk := by
    have eq : (env x).pk.root = r := (Finset.mem_filter.mp hx).2
    unfold pk
    rw [← eq]
    rfl
  let D := domain pk (p pk)
  let start := initial.prod (SubState.basis (Database.empty : Database D DigestBits))
  by_cases bad : HashSeparation.Possible (seed, r)
  · refine Finset.sum_le_sum fun x hx => ?_
    have b : HashSeparation.Possible ((env x).publicSeed, (env x).pk.root) := by
      rw [he x hx]
      exact bad
    unfold atRoot
    rw [projectedTarget_zero _ _ b]
    exact zero_le
  have sep (x) (hx : x ∈ s) : ¬ HashSeparation.Possible (seed, (env x).pk.root) := by
    rw [he x hx]
    exact bad
  have total := compressedTotalTable_prod_init (X := ↥D) (Y := DigestBits) initial
  rw [compressedRuntime_init] at total
  have b := sum_projectedTarget_le (inside pk (p pk)) prf seed padding
    (canonical_subset_domain pk (p pk)) s sep
    (fun h x i v hi => by
      have eq : root (Function.update x i v) = root x :=
        congrArg PublicKey.root (pk_redraw (env x) h i v hi)
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, eq])
    (frames (p pk)) (p pk) (work pk) (fun _ => none) [] [] (fun _ => start)
    (fun _ => total) (fun _ _ _ _ => rfl)
  refine le_trans (le_of_eq ?_) (b.trans (Finset.sum_le_sum fun x _ => ?_))
  · exact Finset.sum_congr rfl fun x hx =>
      congrArg (atRoot p initial projectedTarget (env x)) (he x hx)
  · rw [show QuantumRuntime.potential (projectedPotential D (env x) []) start.matrix = 0 from
      potential_projectedPotential_kronecker_single_empty D (env x) [] initial.matrix, zero_add]
    have tr := ENNReal.ofReal_le_one.mpr start.trace_re_le_one
    exact mul_le_mul_right (add_le_add (mul_le_mul_right (mul_le_of_le_one_right' tr) _)
      (mul_le_of_le_one_right' tr)) _

/-- The projected structural hit probability requires only a total work cap. -/
theorem meanGraph_projectedTarget_le {Q : ℕ}
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q) :
    meanGraph p initial .projected projectedTarget ≤ targetPrice Q := by
  let : MeasurableSpace Draw := ⊤
  calc
    _ ≤ ∫⁻ _ : Draw, targetPrice Q ∂𝒟[$ᵗ Draw] := by
      unfold meanGraph
      simp only [lintegral_evalDist_eq_tsum, SampleableType.prEvent_uniformSample_eq_singleton,
        tsum_fintype, ← Finset.mul_sum]
      refine mul_le_mul_right ?_ _
      refine sum_draw_le (U := Digest × Digest) (V := Cells) (W := Padding) _ _
        fun seeds pad => ?_
      exact target_cells_le p initial seeds.1 seeds.2 pad work
    _ ≤ _ := by
      rw [lintegral_const]
      exact mul_le_of_le_one_right (by positivity) (measure_le_one _ _)

/-- The full uncovered verifier allowance, including exceptional prefixes. -/
@[expose] noncomputable def verifierPrice (Q : ℕ) : ℝ≥0∞ :=
  targetPrice Q + (3824 / 2 ^ 128 + 1 / 2 ^ 165)

/-- Both verifier charges are measured on the same adaptive projected history. -/
theorem meanGraph_uncovered_le_price {Q : ℕ}
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q) :
    meanGraph p initial .projected uncoveredTest ≤ verifierPrice Q :=
  (meanGraph_uncovered_le p initial).trans
    (add_le_add (meanGraph_projectedTarget_le p initial work) le_rfl)

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
