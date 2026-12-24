/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.GroupModel.GenericHardness
public import VCVio.CryptoFoundations.GroupModel.Decisional
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Generic hardness of decisional Diffie–Hellman

A generic computation induces an ordinary DDH adversary by running on the four challenge
handles (`DDHAdversary.ofGeneric`). With at most `q` group operations its advantage is at most
`3 * (q + 5).choose 2 / |F|`; equality queries are free. The real and random polynomial
tables have the same linear relations and degrees two and one, respectively.

## References

* V. Shoup, *Lower bounds for discrete logarithms and related problems*, EUROCRYPT 1997.
* U. Maurer, *Abstract models of computation in cryptography*, IMA International Conference on
  Cryptography and Coding 2005.
-/

public section

open OracleComp OracleSpec MeasureTheory MvPolynomial
open scoped ENNReal

namespace GroupModel

variable {F G : Type}

/-- Run a generic Boolean computation on the generator and three DDH challenge elements. -/
@[expose] def DDHAdversary.ofGeneric [CommSemiring F] [AddCommMonoid G] [Module F G]
    [DecidableEq G]
    (A : OracleComp (genSpec F groupSig) Bool) : DiffieHellman.DDHAdversary F G :=
  fun g X Y T => Prod.fst <$> runGen (Model.group G) (fun _ => id) A
    (fun _ => [g, X, Y, T])

/-- Four monomials whose exponents have the weights `0`, `1`, `2`, `3`, for the variable weights
`1`, `2`, `3`, are linearly independent. -/
private theorem linearIndependent_monomial_of_weight [Field F] (e : Fin 4 → Fin 3 →₀ ℕ)
    (he : ∀ i, e i 0 + 2 * e i 1 + 3 * e i 2 = i) :
    LinearIndependent F fun i => monomial (e i) (1 : F) := by
  simpa [Function.comp_def] using (basisMonomials (Fin 3) F).linearIndependent.comp e
    fun i j h => Fin.ext (by rw [← he i, ← he j, h])

private theorem ddh_left_independent [Field F] :
    LinearIndependent F
      ([1, X 0, X 1, X 0 * X 1] : List (MvPolynomial (Fin 3) F)).get := by
  convert linearIndependent_monomial_of_weight (F := F)
    ![0, .single 0 1, .single 1 1, .single 0 1 + .single 1 1]
    (by intro i; fin_cases i <;> simp) using 1
  funext i
  fin_cases i <;> simp [X, monomial_mul_monomial]

private theorem ddh_right_independent [Field F] :
    LinearIndependent F
      ([1, X 0, X 1, X 2] : List (MvPolynomial (Fin 3) F)).get := by
  convert linearIndependent_monomial_of_weight (F := F)
    ![0, .single 0 1, .single 1 1, .single 2 1] (by intro i; fin_cases i <;> simp) using 1
  funext i
  fin_cases i <;> simp [X]

/-- The real DDH table `[1, X₀, X₁, X₀ * X₁]` and the random DDH table
`[1, X₀, X₁, X₂]` have the same linear relation kernel over any field. -/
theorem ddhTables_sameKernel [Field F] :
    SameKernel (F := F) (ι := Fin 3)
      (fun _ : Unit => [1, X 0, X 1, X 0 * X 1])
      (fun _ : Unit => [1, X 0, X 1, X 2]) :=
  sameKernel_of_linearIndependent (fun _ => rfl)
    (fun _ => ddh_left_independent) (fun _ => ddh_right_independent)

/-- The real DDH table has total degree at most two in each entry, and the random DDH
table has total degree at most one in each entry. -/
theorem ddhTables_degreeLE [Field F] :
    DegreeLE (F := F) (ι := Fin 3) (fun _ => 2)
      (fun _ : Unit => [1, X 0, X 1, X 0 * X 1]) ∧
    DegreeLE (F := F) (ι := Fin 3) (fun _ => 1)
      (fun _ : Unit => [1, X 0, X 1, X 2]) := by
  constructor <;> intro s p hp <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl | rfl | rfl
  case left.inr.inr.inr => exact (totalDegree_mul _ _).trans (by simp)
  all_goals simp

private theorem uniform_fin_three [SampleableType F] :
    (do let a ← $ᵗ F; let b ← $ᵗ F; let c ← $ᵗ F
        pure (![a, b, c] : Fin 3 → F)) =ᵈ ($ᵗ (Fin 3 → F) : ProbComp _) := by
  have hb : Function.Bijective fun p : F × F × F => (![p.1, p.2.1, p.2.2] : Fin 3 → F) :=
    ⟨fun a b h => by simpa [Prod.ext_iff] using h,
      fun f => ⟨(f 0, f 1, f 2), by ext i; fin_cases i <;> rfl⟩⟩
  simpa [SampleableType.uniformSample_prod_eq_bind] using
    SampleableType.map_uniformSample_evalDistEq_of_bijective hb

private theorem runGen_ddh [Field F] [DecidableEq F] [AddCommGroup G] [Module F G]
    [DecidableEq G] (g : G) (hg : g ≠ 0) (x : Fin 3 → F)
    (A : OracleComp (genSpec F groupSig) Bool) (p : MvPolynomial (Fin 3) F) :
    DDHAdversary.ofGeneric A g (x 0 • g) (x 1 • g) (MvPolynomial.eval x p • g) =
      Prod.fst <$> runGen (symbolic F groupSig (Fin 3))
        (fun _ p => MvPolynomial.eval x p) A (fun _ => [1, X 0, X 1, p]) := by
  have ht : mapTbl (fun _ : Unit => evalAt g x) (fun _ => [1, X 0, X 1, p]) =
      (fun _ => [g, x 0 • g, x 1 • g, MvPolynomial.eval x p • g]) := by
    funext u
    simp [mapTbl, evalAt_apply]
  rw [DDHAdversary.ofGeneric, ← ht]
  exact (congrArg _ (runGen_group_mapTbl_evalAt g hg x A _)).trans (Functor.map_map ..)

private theorem real_experiment_evalDistEq [Field F] [DecidableEq F] [SampleableType F]
    [AddCommGroup G] [Module F G] [DecidableEq G]
    (g : G) (hg : g ≠ 0) (A : OracleComp (genSpec F groupSig) Bool) :
    DiffieHellman.ddhRealExperiment g (DDHAdversary.ofGeneric A) =ᵈ
      (do let x ← $ᵗ (Fin 3 → F)
          Prod.fst <$> runGen (symbolic F groupSig (Fin 3))
            (fun _ p => MvPolynomial.eval x p) A (fun _ => [1, X 0, X 1, X 0 * X 1])) := by
  refine .trans (EvalDistEq.bind_right _ fun a => EvalDistEq.bind_right _ fun b =>
    (OracleComp.EvalDistEq.bind_const ($ᵗ F) _).symm) ?_
  simpa [← runGen_ddh g hg] using (uniform_fin_three (F := F)).bind_left fun x =>
    DDHAdversary.ofGeneric A g (x 0 • g) (x 1 • g) ((x 0 * x 1) • g)

private theorem random_experiment_evalDistEq [Field F] [DecidableEq F] [SampleableType F]
    [AddCommGroup G] [Module F G] [DecidableEq G]
    (g : G) (hg : g ≠ 0) (A : OracleComp (genSpec F groupSig) Bool) :
    DiffieHellman.ddhRandomExperiment g (DDHAdversary.ofGeneric A) =ᵈ
      (do let x ← $ᵗ (Fin 3 → F)
          Prod.fst <$> runGen (symbolic F groupSig (Fin 3))
            (fun _ p => MvPolynomial.eval x p) A (fun _ => [1, X 0, X 1, X 2])) := by
  simpa [DiffieHellman.ddhRandomExperiment, ← runGen_ddh g hg] using
    (uniform_fin_three (F := F)).bind_left fun x =>
      DDHAdversary.ofGeneric A g (x 0 • g) (x 1 • g) (x 2 • g)

/-- A generic DDH adversary using at most `q` group operations has advantage at most
`3 * (q + 5).choose 2 / |F|` in the ordinary real and random experiments.
Equality queries are free. -/
theorem ddhAdvantage_ofGeneric_le [Field F] [Fintype F] [SampleableType F]
    [AddCommGroup G] [Module F G] [DecidableEq G]
    (g : G) (hg : g ≠ 0) (A : OracleComp (genSpec F groupSig) Bool)
    (q : ℕ) (hq : IsQueryBoundP A (fun i => isGroupOp i = true) q) :
    DiffieHellman.ddhAdvantage g (DDHAdversary.ofGeneric (G := G) A) ≤
      (3 * (q + 5).choose 2 : ℕ) / (Fintype.card F : ℝ≥0∞) := by
  classical
  let : MeasurableSpace ((Fin 3 → F) × Bool) := ⊤
  have hm := (measureETVDist_map_le _ _ Prod.snd Measurable.of_discrete).trans
    (measureETVDist_runGen_sameKernel_uniform_le A hq _ _
      ddhTables_degreeLE.1 ddhTables_degreeLE.2 ddhTables_sameKernel)
  simp only [map_bind, bind_pure_comp, Functor.map_map] at hm
  rw [DiffieHellman.ddhAdvantage, (real_experiment_evalDistEq g hg A).evalDist_eq,
    (random_experiment_evalDistEq g hg A).evalDist_eq]
  refine ((measure_absDiff_apply_le_measureETVDist _ _
    (MeasurableSet.singleton true)).trans hm).trans_eq ?_
  simp only [Finset.univ_unique, Finset.sum_singleton, List.length_cons, List.length_nil]
  rw [show 0 + 1 + 1 + 1 + 1 + q + 1 = q + 5 by omega]
  push_cast [div_eq_mul_inv]
  ring

end GroupModel
