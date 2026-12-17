/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.VerifierHistory
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ProgramForgery
import all HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ProjectionMean

/-!
# Parallel forgery reduced to separated structural targets

Averaging over the public root and the graph charges the exceptional prefix
and the verifier's unopened reads independently of the program budgets.
-/

public section
open Quantum OracleComp OracleSpec MeasureTheory
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open SLHDSA.SHAKE128s.CanonicalGraph ForsCoverage RandomizerGate

local notation "Draw" => (Digest × Digest) × (Cells × Padding)
variable {A : QReg} {B : ℕ} (p : PublicKey → Program B A) (initial : SubState A)

private noncomputable def atRoot (test : Setup → ∀ D, Terminal D)
    (env : Setup) (pk : PublicKey) : ℝ≥0∞ :=
  graphRun (inside pk (p pk)) env (frames (p pk)) .projected (test env _) (p pk)
    (fun _ => none) [] [] (initial.prod (SubState.basis Database.empty)).matrix

private theorem cells_le (prf seed : Digest) (padding : Padding) :
    let env : Cells → Setup := fun x => ⟨prf, seed, (x, padding)⟩
    ∑ x, atRoot p initial uncoveredTest (env x) (env x).pk ≤
      ∑ x, (atRoot p initial projectedTarget (env x) (env x).pk + verifierRate (env x)) := by
  intro env
  let root := fun x => (env x).pk.root
  rw [← Finset.sum_fiberwise _ root, ← Finset.sum_fiberwise Finset.univ root
    (fun x => atRoot p initial projectedTarget (env x) (env x).pk + verifierRate (env x))]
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
  have b := sum_uncovered_le (inside pk (p pk)) prf seed padding s
    (fun h x i v hi => by
      have eq : root (Function.update x i v) = root x :=
        congrArg PublicKey.root (pk_redraw (env x) h i v hi)
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, eq])
    (frames (p pk)) (p pk) (fun _ => none) [] [] (fun _ => start) (fun _ _ _ _ => rfl)
  refine le_trans (le_of_eq ?_) (b.trans (Finset.sum_le_sum fun x hx => ?_))
  · exact Finset.sum_congr rfl fun x hx =>
      congrArg (atRoot p initial uncoveredTest (env x)) (he x hx)
  · exact add_le_add (congrArg (atRoot p initial projectedTarget (env x)) (he x hx).symm).le
      (mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr start.trace_re_le_one))

/-- Hidden hits and exceptional prefixes have a uniform allowance even at unlimited depth. -/
theorem meanGraph_uncovered_le :
    meanGraph p initial .projected uncoveredTest ≤
      meanGraph p initial .projected projectedTarget + (3824 / 2 ^ 128 + 1 / 2 ^ 165) := by
  classical
  let : MeasurableSpace Draw := ⊤
  let bad (z : Draw) := HashSeparation.Possible (z.1.2, z.2.1 (.structural topRoot))
  have charge : Pr{let z ← $ᵗ Draw}[bad z] ≤ 1 / 2 ^ 165 := by
    refine (public_pair_law HashSeparation.Possible).le.trans ?_
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using HashSeparation.prob_possible_le
  rw [prEvent_eq_evalDist_of_discrete] at charge
  let obs := fun z : Draw =>
    let env : Setup := ⟨z.1.1, z.1.2, z.2⟩
    atRoot p initial projectedTarget env env.pk
  calc
    _ ≤ ∫⁻ z, obs z + (3824 / 2 ^ 128 +
        {z | bad z}.indicator (fun _ => (1 : ℝ≥0∞)) z) ∂𝒟[$ᵗ Draw] := by
      unfold meanGraph
      simp only [lintegral_evalDist_eq_tsum, SampleableType.prEvent_uniformSample_eq_singleton,
        tsum_fintype, ← Finset.mul_sum]
      refine mul_le_mul_right ?_ _
      refine sum_draw_le (U := Digest × Digest) (V := Cells) (W := Padding) _ _
        fun seeds pad => ?_
      simpa only [Set.indicator, Set.mem_ofPred_eq, bad, Setup.pk, obs, atRoot, verifierRate]
        using! cells_le p initial seeds.1 seeds.2 pad
    _ ≤ _ := by
      rw [lintegral_add_left measurable_from_top, lintegral_add_left measurable_const,
        lintegral_const, lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
      exact add_le_add le_rfl (add_le_add
        (mul_le_of_le_one_right (by positivity) (measure_le_one _ _)) charge)

/-- Only structural target hits remain symbolic in the parallel FIPS bound. -/
theorem publicForgery_le_projectedTarget
    {d Q s : ℕ}
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds d)
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q)
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests s)
    (cap : s ≤ 2 ^ 64) {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1)
    (m : ℕ) (hm : m + d ≤ 5183219916972321704) :
    publicForgery p initial (closeRandomizerDomain (jointDomain p)) ≤
      (((2 ^ 128 : ℝ≥0∞)⁻¹ * ((s + 1 : ℕ) + 1 : ℝ≥0∞) +
        ((adaptivePrice κ m d Q +
          (meanGraph p initial .projected projectedTarget + (3824 / 2 ^ 128 + 1 / 2 ^ 165))) ^
            (2⁻¹ : ℝ) +
          graphCharge d Q ^ (2⁻¹ : ℝ)) ^ 2) ^ (2⁻¹ : ℝ) +
        ((2 ^ 128 : ℝ≥0∞)⁻¹ * (d * (4 * Q))) ^ (2⁻¹ : ℝ)) ^ 2 + 1 / 2 ^ 165 := by
  refine (publicForgery_le p initial depth work sign cap hκ m hm).trans ?_
  have b := meanGraph_uncovered_le p initial
  gcongr

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
