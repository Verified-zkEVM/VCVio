/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.Constructions.UniformSelectMeasure
public import ToMathlib.ProbabilityTheory.FinRatPMF.Measure
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# Sampling a finite rational law with a single uniform request

Scale the weights by their least common denominator and give each entry one ticket per unit
of its integer weight. Repeated entries contribute separately and a zero entry contributes
no tickets. The table can be large. The construction gives an exact distribution and a query
bound, with no claim on the cost of constructing the table.
-/

public section

open MeasureTheory
open scoped NNRat NNReal ENNReal

namespace FinRatPMF.Raw

variable {α : Type}

private def denominator (p : Raw α) : ℕ :=
  (p.toList.map (fun a => a.2.den) : Multiset ℕ).lcm

private theorem denominator_pos (p : Raw α) : 0 < denominator p := by
  apply Nat.pos_of_ne_zero
  rw [denominator, Multiset.lcm_ne_zero_iff, Multiset.mem_coe]
  intro h
  obtain ⟨a, _, ha⟩ := List.mem_map.mp h
  exact a.2.den_pos.ne' ha

private def tickets (n : ℕ) (xs : List (α × ℚ≥0)) : List α :=
  xs.flatMap fun a => List.replicate (n / a.2.den * a.2.num) a.1

private theorem count_tickets (n : ℕ) (xs : List (α × ℚ≥0)) (h : ∀ a ∈ xs, a.2.den ∣ n)
    (f : α → Bool) :
    ((tickets n xs).countP f : ℚ≥0) =
      n * ((xs.filter fun a => f a.1).map Prod.snd).sum := by
  induction xs with
  | nil => simp [tickets]
  | cons a xs ih =>
    have hdiv : ((a.2.den : ℕ) : ℚ≥0) ≠ 0 := by exact_mod_cast a.2.den_pos.ne'
    have hw : ((n / a.2.den * a.2.num : ℕ) : ℚ≥0) = n * a.2 := by
      rw [Nat.cast_mul, Nat.cast_div (h a (by simp)) hdiv, div_mul_eq_mul_div,
        mul_div_assoc, NNRat.num_div_den]
    specialize ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [tickets, List.flatMap_cons, List.countP_append, List.countP_replicate,
      Nat.cast_add] at ih ⊢
    cases hf : f a.1 <;> simp [hf, hw, ih, mul_add]

private theorem count_law (p : Raw α) (f : α → Bool) :
    ((tickets (denominator p) p.toList).countP f : ℚ≥0) =
      denominator p * ((p.toList.filter fun a => f a.1).map Prod.snd).sum :=
  count_tickets _ _ (fun a ha =>
    Multiset.dvd_lcm (Multiset.mem_coe.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩))) f

private theorem length_tickets (p : Raw α) :
    (tickets (denominator p) p.toList).length = denominator p - 1 + 1 := by
  have h := count_law p fun _ => true
  have hs : (p.toList.map Prod.snd).sum = 1 := p.sum_eq_one
  rw [Nat.sub_add_cancel (denominator_pos p)]
  simpa [hs] using h

/-- Compile a normalized finite rational distribution to a uniform finite draw. -/
def sample (p : Raw α) : ProbComp α :=
  let xs : List.Vector α (denominator p - 1 + 1) :=
    ⟨tickets (denominator p) p.toList, length_tickets p⟩
  $! xs

/-- Sampling preserves the measure on every measurable event. -/
theorem evalDist_sample [MeasurableSpace α] (p : Raw α) : 𝒟[p.sample] = p.toMeasure := by
  classical
  ext s hs
  refine (prEvent_eq_evalDist p.sample (fun x => x ∈ s) ?_).symm.trans ?_
  · exact measurableSet_setOfPred.mp hs
  refine (ProbComp.prEvent_uniformSelectListVector
    (n := denominator p - 1) (α := α) ⟨_, length_tickets p⟩ (fun x => x ∈ s)).trans ?_
  rw [List.Vector.toList_mk, toMeasure_apply p hs]
  rw [← Nat.cast_one (R := ℝ≥0∞), ← Nat.cast_add, Nat.sub_add_cancel (denominator_pos p)]
  symm
  apply (ENNReal.eq_div_iff (by exact_mod_cast (denominator_pos p).ne') (by simp)).2
  have h := congrArg (fun q : ℚ≥0 => ((q : ℝ≥0) : ℝ≥0∞)) (count_law p fun x => decide (x ∈ s))
  simpa using h.symm

/-- One private draw suffices, including for a law with repeated outcomes. -/
theorem sample_isChargeBound (p : Raw α) :
    p.sample.IsChargeBound (fun _ => (1 : ℕ)) 1 := by
  exact ⟨le_rfl, fun _ => le_rfl⟩

/-- A request carries its answer type and the finite law to be sampled. -/
abbrev drawSpec : OracleSpec.{1, 0} (Σ X : Type, Raw X) := OracleSpec.ofFn (·.1)

/-- Interpret each request independently by a private uniform draw. -/
@[expose, simps] def drawImpl : QueryImpl drawSpec ProbComp := ⟨fun t => t.2.sample⟩

end FinRatPMF.Raw
