/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Derivative.Count
public import VCVio.EvalDist.IndepProduct
public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.OracleComp.EvalDist.Measure

/-!
# Polynomial law for a sum of finite scores

The computations can have arbitrary payloads. Only the projection that contributes
to the score needs a finite range. Each coordinate may have its own law.
-/

public section

open Finset Polynomial OracleComp
open scoped ENNReal

namespace ProbComp

/-- Cumulative score mass through the inclusive cutoff. -/
@[expose] noncomputable def massThrough (p : ℝ≥0∞[X]) (s : ℕ) : ℝ≥0∞ :=
  ∑ j ∈ range (s + 1), p.coeff j

/-- The first coefficients of a weighted count sum the weights of all affordable shapes. -/
theorem massThrough_count {I : Type} [Fintype I] (size : I → ℕ) (w : I → ℝ≥0∞) (s : ℕ) :
    massThrough ((PFunctor.ofArity size).countWith w) s =
      ∑ v, if size v ≤ s then w v else 0 := by
  simp only [massThrough, PFunctor.countWith_ofArity, finsetSum_coeff, coeff_monomial,
    Finsupp.single_apply]
  rw [sum_comm]
  simp [mem_range]

/-- The probability of meeting a total budget is read from the product of the individual
score polynomials. The hypothesis concerns only the observed score in each coordinate. -/
theorem prEvent_sum_mOfFn {A I : Type} [Finite I] (n : ℕ) (draw : Fin n → ProbComp A)
    (read : A → I) (size : I → ℕ) (w : Fin n → I → ℝ≥0∞)
    (law : ∀ i v, Pr{let x ← draw i}[read x = v] = w i v) (s : ℕ) :
    Pr{let x ← Fin.mOfFn n draw}[∑ i, size (read (x i)) ≤ s] =
      massThrough (∏ i, (PFunctor.ofArity size).countWith (w i)) s := by
  classical
  let _ := Fintype.ofFinite I
  let obs := (fun (x : Fin n → A) i => read (x i)) <$> Fin.mOfFn n draw
  have hobs (v : Fin n → I) :
      Pr{let y ← obs}[y = v] = ∏ i, w i (v i) := by
    unfold obs
    rw [prEvent_map]
    refine (prEvent_congr_of_support (Fin.mOfFn n draw) _
      (fun x => ∀ i, read (x i) = v i)
      (fun _ _ => funext_iff)).trans ?_
    rw [prEvent_forall_coord_mOfFn n draw (fun i a => read a = v i)]
    simp only [law]
  rw [← PFunctor.countWith_ofArity_pi (β := fun _ : Fin n => I)
    (fun _ : Fin n => size) w, massThrough_count]
  have h : Pr{let y ← obs}[∑ i, size (y i) ≤ s] =
      Pr{let x ← Fin.mOfFn n draw}[∑ i, size (read (x i)) ≤ s] := by
    unfold obs
    rw [prEvent_map]
  rw [← h]
  conv_lhs => rw [← bind_pure obs]
  rw [prEvent_bind_eq_sum_fintype]
  simp only [hobs, prEvent_pure, mul_ite, mul_one, mul_zero]

end ProbComp
