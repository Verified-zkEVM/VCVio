/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.Asymptotics.ComputationalComplexity
public import PolyFun.PFunctor.Free.Measure.Path
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Families with no polynomial run

`oneLongBranch n` flips one coin and, on heads, `2 ^ n` more. It has no polynomial run in any step
class, at any boundary that gives the input at parameter `n` a size of at most `n`
(`not_isPolyRealizableWithSilentOn_oneLongBranch`). The statement mentions no probability, so a
semantics in which heads has probability zero changes nothing.

The test fails if `SecurityFamily.IsPolyRealizableWithSilentOn` stops bounding the rounds of some
allowed branch, if its bound may depend on the parameter in another way than through the encoded
input, or if it stops being about the members of the family.

The last example bounds the expected number of queries of a member through the query bound of the
family, under any measure on the answers.
-/

public section

universe u v

namespace VCVioTest.ComputationalComplexity

open PFunctor PFunctor.DynSystem OracleComp OracleComp.SecurityFamily
open scoped ENNReal

/-- `k` coin flips whose results are dropped. -/
def flips : ℕ → OracleComp coinSpec Unit
  | 0 => pure ()
  | k + 1 => do
    let _ ← coinSpec.query ()
    flips k

/-- One coin flip, and `2 ^ n` more on heads. -/
def oneLongBranch (n : ℕ) (_ : Unit) : OracleComp coinSpec Unit := do
  let heads ← coinSpec.query ()
  if heads then flips (2 ^ n) else pure ()

theorem le_of_isTotalQueryBound_flips {k m : ℕ} (h : IsTotalQueryBound (flips k) m) : k ≤ m := by
  induction k generalizing m with
  | zero => exact Nat.zero_le m
  | succ k ih =>
    rw [flips, isTotalQueryBound_query_bind_iff] at h
    have := ih (h.2 true)
    omega

theorem two_pow_le_of_isTotalQueryBound_oneLongBranch {n m : ℕ}
    (h : IsTotalQueryBound (oneLongBranch n ()) m) : 2 ^ n ≤ m := by
  rw [oneLongBranch, isTotalQueryBound_query_bind_iff] at h
  exact (le_of_isTotalQueryBound_flips (h.2 true)).trans (Nat.sub_le m 1)

/-- A polynomial is below `2 ^ n` somewhere. -/
theorem exists_mul_succ_pow_lt_two_pow (c d : ℕ) : ∃ n : ℕ, c * (n + 1) ^ d < 2 ^ n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt d (one_lt_two (α := ℝ))).eventually_lt_const
    (show (0 : ℝ) < 1 / (2 * (c + 1)) by positivity)
  obtain ⟨n, hn, hpos⟩ := (h.and (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hpos
  refine ⟨m, ?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, pow_succ] at hn
  have : (c : ℝ) * (m + 1) ^ d < 2 ^ m := by
    push_cast at hn
    nlinarith [pow_pos (show (0 : ℝ) < (m : ℝ) + 1 by positivity) d]
  exact_mod_cast this

/-- No step class and no boundary whose input at parameter `n` has size at most `n` gives
`oneLongBranch` a polynomial run. -/
theorem not_isPolyRealizableWithSilentOn_oneLongBranch {C : StepClass.{0, v}}
    [C.HasProd] [C.HasSum] [C.HasOption] [C.HasSize]
    (bd : DynComputation.Boundary C ((Spec fun _ : ℕ => coinSpec).toPFunctor + y.{0, 0})
      (Input fun _ => Unit) (Output fun _ => Unit))
    (hsize : ∀ n, StepClass.HasSize.size bd.input ⟨n, ()⟩ ≤ n) :
    ¬IsPolyRealizableWithSilentOn C bd (fun _ _ _ => True) (fun _ => Set.univ) oneLongBranch := by
  intro h
  obtain ⟨bound, ⟨c, d, hpoly⟩, hbound⟩ := h.exists_isTotalQueryBound
  have hle (n : ℕ) : 2 ^ n ≤ c * (n + 1) ^ d :=
    (two_pow_le_of_isTotalQueryBound_oneLongBranch (hbound n () trivial)).trans <|
      (hpoly ⟨n, ()⟩).trans <|
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ (hsize n)) d)
  obtain ⟨n, hn⟩ := exists_mul_succ_pow_lt_two_pow c d
  exact (hle n).not_gt hn

/-- The query bound of a family bounds the expected length of each member's path. -/
example {ι : ℕ → Type u} {spec : (n : ℕ) → OracleSpec.{u, u} (ι n)} {α β : ℕ → Type u}
    [DecidableEq (Spec spec).Domain] {C : StepClass.{u, v}}
    [C.HasProd] [C.HasSum] [C.HasOption] [C.HasSize]
    {bd : DynComputation.Boundary C ((Spec spec).toPFunctor + y.{u, u}) (Input α) (Output β)}
    {program : (n : ℕ) → α n → OracleComp (spec n) (β n)}
    (h : IsPolyRealizableWithSilentOn C bd (fun _ _ _ => True) (fun _ => Set.univ) program)
    [∀ n t, MeasurableSpace ((spec n).toPFunctor.B t)] [∀ n, (spec n).toPFunctor.AnswerMeasure]
    [∀ n t, DiscreteMeasurableSpace ((spec n).toPFunctor.B t)] :
    ∃ bound : Input α → ℕ, StepClass.IsPolyBounded bd.input bound ∧
      ∀ n x, FreeM.expectedQueryCount (program n x).toFreeM ≤ (bound ⟨n, x⟩ : ℝ≥0∞) := by
  obtain ⟨bound, hpoly, hbound⟩ := h.exists_isTotalQueryBound
  exact ⟨bound, hpoly, fun n x =>
    FreeM.expectedQueryCount_le_of_isTotalRollBound _
      ((OracleComp.isTotalQueryBound_iff_isRollBound _ _).mp (hbound n x trivial))⟩

end VCVioTest.ComputationalComplexity
