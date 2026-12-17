/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ProjectionAverage
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsMean

/-!
# Mean projection deficit of a parallel SHAKE-128s program

Conditioning on the public root fixes the adversary's program and the
finite address domain. The cells in each such fibre are closed under all
redraws at unavailable coordinates. The exceptional public pairs are paid
once, independently of the number of signing requests.
-/

public section
open Quantum OracleComp OracleSpec MeasureTheory
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open SLHDSA.SHAKE128s.CanonicalGraph ForsCoverage

local notation "Draw" => (Digest × Digest) × (Cells × Padding)
variable {A : QReg} {B : ℕ} (p : PublicKey → Program B A) (initial : SubState A)

/-- Expected trace discarded by the direct-call projectors under the canonical draw. -/
@[expose] noncomputable def meanProjection : ℝ≥0∞ :=
  letI : MeasurableSpace Draw := ⊤
  ∫⁻ z, let setup : Setup := ⟨z.1.1, z.1.2, z.2⟩
        exits setup (p setup.pk) initial .projection ∂𝒟[$ᵗ Draw]

open Classical in
/-- Projection mass summed over the graph cells at fixed seeds and padding. -/
theorem sum_exits_projection_le (prf seed : Digest) (padding : Padding) {Q : ℕ}
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q) :
    let env : Cells → Setup := fun x => ⟨prf, seed, (x, padding)⟩
    ∑ x, exits (env x) (p (env x).pk) initial .projection ≤
      ∑ x, (projectionRate * Q +
        if HashSeparation.Possible (seed, (env x).pk.root) then 1 else 0) := by
  intro env
  let root := fun x => (env x).pk.root
  rw [← Finset.sum_fiberwise _ root, ← Finset.sum_fiberwise Finset.univ root
    (fun x => projectionRate * Q +
        if HashSeparation.Possible (seed, (env x).pk.root) then 1 else 0)]
  refine Finset.sum_le_sum fun r _ => ?_
  let s := Finset.univ.filter fun x => root x = r
  let pk : PublicKey := ⟨seed, r⟩
  have he (x) (hx : x ∈ s) : (env x).pk = pk := by
    have eq : (env x).pk.root = r := (Finset.mem_filter.mp hx).2
    unfold pk
    rw [← eq]
    rfl
  by_cases bad : HashSeparation.Possible (seed, r)
  · refine Finset.sum_le_sum fun x hx => ?_
    have one : exits (env x) (p (env x).pk) initial .projection ≤ 1 := by
      have b := exits_add (env x) (p (env x).pk) initial
      exact le_trans (le_trans le_self_add le_add_self)
        (b.le.trans (ENNReal.ofReal_le_one.mpr initial.trace_re_le_one))
    have b : HashSeparation.Possible (seed, (env x).pk.root) := by rw [he x hx]; exact bad
    rw [ite_eq_left b]
    exact one.trans le_add_self
  have sep (x) (hx : x ∈ s) : ¬ HashSeparation.Possible (seed, (env x).pk.root) := by
    rw [he x hx]
    exact bad
  let D := domain pk (p pk)
  let start := initial.prod (SubState.basis (Database.empty : Database D DigestBits))
  have total := compressedTotalTable_prod_init (X := ↥D) (Y := DigestBits) initial
  rw [compressedRuntime_init] at total
  have b := sum_exitMass_projection_le (inside pk (p pk)) prf seed padding s sep
    (fun h x i v hi => by
      have eq : root (Function.update x i v) = root x :=
        congrArg PublicKey.root (pk_redraw (env x) h i v hi)
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, eq])
    (frames (p pk)) (p pk) (work pk) (fun _ => none) [] (fun _ => start)
    (fun _ => total) (fun _ _ _ _ => rfl)
  refine le_trans (le_of_eq ?_) (b.trans (Finset.sum_le_sum fun x _ => ?_))
  · refine Finset.sum_congr rfl fun x hx => ?_
    exact congrArg (fun key => exitMass (inside key (p key)) (env x) (frames (p key))
      (p key) .projection (fun _ => none) [] (initial.prod (SubState.basis Database.empty)))
      (he x hx)
  · rw [show QuantumRuntime.potential (projectedPotential D (env x) []) start.matrix = 0 from
      potential_projectedPotential_kronecker_single_empty D (env x) [] initial.matrix, zero_add]
    exact le_trans (mul_le_mul_right (mul_le_of_le_one_right'
      (ENNReal.ofReal_le_one.mpr start.trace_re_le_one)) _) le_self_add

private theorem sum_draw_le {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
    (f g : U × V × W → ℝ≥0∞)
    (h : ∀ u w, ∑ v, f (u, v, w) ≤ ∑ v, g (u, v, w)) :
    ∑ z, f z ≤ ∑ z, g z := by
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun u _ => ?_
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset W))]
  exact Finset.sum_le_sum fun w _ => h u w

/-- Arbitrary adaptive signing and local trace loss are allowed. Only direct
work is charged, with one exceptional-prefix term on the entire draw. -/
theorem meanProjection_le {Q : ℕ} (work : ∀ pk, (p pk).IsQueryChargeBound points Q) :
    meanProjection p initial ≤ projectionRate * Q + 1 / 2 ^ 165 := by
  classical
  let : MeasurableSpace Draw := ⊤
  let bad (z : Draw) := HashSeparation.Possible (z.1.2, z.2.1 (.structural topRoot))
  have charge : Pr{let z ← $ᵗ Draw}[bad z] ≤ 1 / 2 ^ 165 := by
    refine (public_pair_law HashSeparation.Possible).le.trans ?_
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using HashSeparation.prob_possible_le
  rw [prEvent_eq_evalDist_of_discrete] at charge
  calc
    _ ≤ ∫⁻ z, projectionRate * Q + {z | bad z}.indicator (fun _ => (1 : ℝ≥0∞)) z ∂𝒟[$ᵗ Draw] := by
      unfold meanProjection
      simp only [lintegral_evalDist_eq_tsum, SampleableType.prEvent_uniformSample_eq_singleton,
        tsum_fintype, ← Finset.mul_sum]
      refine mul_le_mul_right ?_ _
      refine sum_draw_le (U := Digest × Digest) (V := Cells) (W := Padding) _ _
        fun seeds pad => ?_
      simpa only [Set.indicator, Set.mem_ofPred_eq, bad, Setup.pk] using!
        sum_exits_projection_le p initial seeds.1 seeds.2 pad work
    _ ≤ _ := by
      rw [lintegral_add_left measurable_const, lintegral_const,
        lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
      exact add_le_add (mul_le_of_le_one_right (by positivity) (measure_le_one _ _)) charge

/-- At most `2^64` direct evaluations give mean projection loss below `1.0843 × 10⁻¹⁹`, without a
cap on signing attempts. -/
theorem meanProjection_work64
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 64)) :
    meanProjection p initial < 10843 / 10 ^ 23 := by
  refine (meanProjection_le p initial work).trans_lt ?_
  refine (add_le_add (mul_le_mul_left projectionRate_le_sharp _) le_rfl).trans_lt ?_
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

/-- At most `2^80` direct evaluations give mean projection loss below `7.1055 × 10⁻¹⁵`, without a
cap on signing attempts. -/
theorem meanProjection_work80
    (work : ∀ pk, (p pk).IsQueryChargeBound points (2 ^ 80)) :
    meanProjection p initial < 71055 / 10 ^ 19 := by
  refine (meanProjection_le p initial work).trans_lt ?_
  refine (add_le_add (mul_le_mul_left projectionRate_le_sharp _) le_rfl).trans_lt ?_
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
