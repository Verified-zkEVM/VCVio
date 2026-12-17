/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.HiddenHistory
import all HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ProjectionMean

/-!
# Expected hidden-match weight for public parallel programs

A public key fixes the program and its address window. Within each root
fibre the direct point cap prices hidden matches on the projected execution.
-/

public section
open Quantum OracleComp OracleSpec MeasureTheory
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open SLHDSA.SHAKE128s.CanonicalGraph ForsCoverage

local notation "Draw" => (Digest × Digest) × (Cells × Padding)
variable {A : QReg} {B : ℕ} (p : PublicKey → Program B A) (initial : SubState A)

/-- Total hidden-row weight from the empty database and ledger. -/
@[expose] noncomputable def hiddenWeight (setup : Setup) (p : Program B A) (initial : SubState A) :=
  hiddenRun (inside setup.pk p) setup (frames p) p (fun _ => none) []
    (initial.prod (SubState.basis Database.empty))

/-- Expected sum of incoming hidden-row weights under the canonical draw. -/
@[expose] noncomputable def meanHidden : ℝ≥0∞ :=
  letI : MeasurableSpace Draw := ⊤
  ∫⁻ z, let setup : Setup := ⟨z.1.1, z.1.2, z.2⟩
        hiddenWeight setup (p setup.pk) initial ∂𝒟[$ᵗ Draw]

open Classical in
/-- Hidden weight summed over the graph cells at fixed seeds and padding. -/
theorem sum_hiddenWeight_le (prf seed : Digest) (padding : Padding) {Q : ℕ}
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q) :
    let env : Cells → Setup := fun x => ⟨prf, seed, (x, padding)⟩
    ∑ x, hiddenWeight (env x) (p (env x).pk) initial ≤
      ∑ _x : Cells, (1 / 2 ^ 128 * (Q : ℝ≥0∞)) := by
  intro env
  let root := fun x => (env x).pk.root
  rw [← Finset.sum_fiberwise _ root, ← Finset.sum_fiberwise Finset.univ root
    (fun _ => 1 / 2 ^ 128 * (Q : ℝ≥0∞))]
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
  have total := compressedTotalTable_prod_init (X := ↥D) (Y := DigestBits) initial
  rw [compressedRuntime_init] at total
  have b := sum_hiddenRun_le (inside pk (p pk)) prf seed padding s
    (fun h x i v hi => by
      have eq : root (Function.update x i v) = root x :=
        congrArg PublicKey.root (pk_redraw (env x) h i v hi)
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, eq])
    (frames (p pk)) (p pk) (work pk) (fun _ => none) [] (fun _ => start)
    (fun _ => total) (fun _ _ _ _ => rfl)
  refine le_trans (le_of_eq ?_) (b.trans (Finset.sum_le_sum fun x _ => ?_))
  · refine Finset.sum_congr rfl fun x hx => ?_
    exact congrArg (fun key => hiddenRun (inside key (p key)) (env x) (frames (p key))
      (p key) (fun _ => none) [] (initial.prod (SubState.basis Database.empty)))
      (he x hx)
  · exact mul_le_mul_right (mul_le_of_le_one_right'
      (ENNReal.ofReal_le_one.mpr start.trace_re_le_one)) _

/-- No exceptional-key allowance is needed for the hidden-match term. -/
theorem meanHidden_le {Q : ℕ} (work : ∀ pk, (p pk).IsQueryChargeBound points Q) :
    meanHidden p initial ≤ 1 / 2 ^ 128 * Q := by
  classical
  let : MeasurableSpace Draw := ⊤
  calc
    _ ≤ ∫⁻ _z, 1 / 2 ^ 128 * (Q : ℝ≥0∞) ∂𝒟[$ᵗ Draw] := by
      unfold meanHidden
      simp only [lintegral_evalDist_eq_tsum, SampleableType.prEvent_uniformSample_eq_singleton,
        tsum_fintype, ← Finset.mul_sum]
      refine mul_le_mul_right ?_ _
      rw [Finset.mul_sum]
      refine sum_draw_le (U := Digest × Digest) (V := Cells) (W := Padding) _ _ fun seeds pad => ?_
      exact sum_hiddenWeight_le p initial seeds.1 seeds.2 pad work
    _ ≤ _ := by
      rw [lintegral_const]
      exact mul_le_of_le_one_right (by positivity) (measure_le_one _ _)

/-- Combined projection and fourfold hidden-match charge on the same projected run. -/
theorem meanProjection_add_four_meanHidden_le {Q : ℕ}
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q) :
    meanProjection p initial + 4 * meanHidden p initial ≤
      (projectionRate + 4 * (1 / 2 ^ 128)) * Q + 1 / 2 ^ 165 := by
  refine (add_le_add (meanProjection_le p initial work)
    (mul_le_mul_right (meanHidden_le p initial work) 4)).trans_eq ?_
  rw [add_mul, mul_assoc, add_right_comm]

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
