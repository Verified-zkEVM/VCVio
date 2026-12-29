/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.CryptoFoundations.MerkleTree.MultiExtractability.OnlineBound
public import VCVio.OracleComp.QueryTracking.RandomizedPrefix
public import PolyFun.PFunctor.Free.Measure.EvalDist
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.UniformOn
public import VCVio.EvalDist.Defs.Measure.Core

/-!
# Structural cache coherence and measure-based stopping bounds

Repeated hits retain log consistency without equality on response values. A direct
uniform measure interpretation supplies the query law of the stopping bounds.
The dependency check traverses theorem types and proofs, including definitions,
to prevent the measure inductions from using discrete probability facts indirectly.
-/

public section

open OracleSpec OracleComp MeasureTheory

run_cmd do
  let env ← Lean.getEnv
  let mut pending := [``OracleComp.measure_adaptivePrefixRunFrom_le,
    ``MerkleTreeMultiExtractability.measure_onlineAdaptivePrefixRunFrom_logged_le]
  let mut visited : Std.HashSet Lean.Name := {}
  while let name :: rest := pending do
    pending := rest
    unless visited.contains name do
      visited := visited.insert name
      for forbidden in [`PMF] do
        if forbidden.isPrefixOf name then
          throwError "measure induction depends on the discrete probability declaration {name}"
      if let some info := env.find? name then
        pending := info.getUsedConstantsAsSet.toList ++ pending

namespace VCVioTest.AdaptiveMeasure

example {Y : Type} (value : Y) :
    ∀ entry ∈ ([⟨0, value⟩, ⟨0, value⟩] : (ℕ →ₒ Y).QueryLog),
      ((∅ : (ℕ →ₒ Y).QueryCache).cacheQuery 0 value) entry.1 = some entry.2 := by
  have hfirst := QueryCache.log_consistent_cacheQuery_append
    (∅ : (ℕ →ₒ Y).QueryCache) [] 0 value rfl (by simp)
  exact QueryCache.log_consistent_append _ [⟨0, value⟩] 0 value
    (QueryCache.cacheQuery_self ..) hfirst

example {Y : Type} (value : Y) :
    ∃ keys : Finset ℕ, keys.card ≤ 1 ∧ ∀ input,
      ((∅ : (ℕ →ₒ Y).QueryCache).cacheQuery 7 value) input ≠ none → input ∈ keys := by
  exact QueryCache.domain_bound_cacheQuery ∅ 7 value 0 ⟨∅, by simp, by simp⟩

noncomputable local instance : (ℕ →ₒ Bool).toPFunctor.AnswerMeasure :=
  PFunctor.AnswerMeasure.uniformOfFiniteNonempty _

example (t : ℕ) : 𝒟[(liftM ((ℕ →ₒ Bool).query t) : OracleComp (ℕ →ₒ Bool) Bool)] =
    ProbabilityTheory.uniformOn Set.univ := by
  exact PFunctor.FreeM.evalDist_lift (P := (ℕ →ₒ Bool).toPFunctor) t

/-! ## A cache-sensitive prefix bound -/

abbrev cells := Bool →ₒ Fin 8

/-- Two calls, either to the same key or to two distinct keys. -/
def twoReads (i : Bool) : OracleComp cells Unit := do
  let _ ← PFunctor.FreeM.lift (P := cells.toPFunctor) false
  let _ ← PFunctor.FreeM.lift (P := cells.toPFunctor) i
  pure ()

-- Only the second miss has a previous answer to collide with.
example : adaptivePrefixCost (fun _ => 0) 0 (twoReads false) 2 0 ∅ = 0 := by
  simp [twoReads, adaptivePrefixCost, PFunctor.FreeM.wpFold_bind,
    PFunctor.FreeM.wpFold_lift, adaptivePrefixStep]

example : adaptivePrefixCost (fun _ => 0) 0 (twoReads true) 2 0 ∅ = 1 := by
  let : Fintype (Fin 8) := Fintype.ofFinite _
  simp [twoReads, adaptivePrefixCost, PFunctor.FreeM.wpFold_bind,
    PFunctor.FreeM.wpFold_lift, adaptivePrefixStep, Finset.sup_const Finset.univ_nonempty]

example : adaptivePrefixPotential (fun _ => 0) 0 2 0 = 1 := by decide +kernel

-- A two-leaf tree has three nodes and a verifier path of length one.
private def targets (k : ℕ) := min 3 (2 * k + 1)

example : adaptivePrefixCost targets 1 (twoReads false) 2 0 ∅ = 3 := by
  let : Fintype (Fin 8) := Fintype.ofFinite _
  simp [targets, twoReads, adaptivePrefixCost, PFunctor.FreeM.wpFold_bind,
    PFunctor.FreeM.wpFold_lift, adaptivePrefixStep, Finset.sup_const Finset.univ_nonempty]

example : adaptivePrefixCost targets 1 (twoReads true) 2 0 ∅ = 4 := by
  let : Fintype (Fin 8) := Fintype.ofFinite _
  simp [targets, twoReads, adaptivePrefixCost, PFunctor.FreeM.wpFold_bind,
    PFunctor.FreeM.wpFold_lift, adaptivePrefixStep, Finset.sup_const Finset.univ_nonempty]

example : adaptivePrefixPotential targets 1 2 0 = 6 := by decide +kernel

open OracleComp.RandomizedPrefix

/-- The first call fills one cell. A private bit then selects a repeated or fresh read. -/
private def mixedReads : Program Bool (Fin 8) Unit := do
  let _ ← (Spec Bool (Fin 8)).query (.inr false)
  let b ← (Spec Bool (Fin 8)).query (.inl 1)
  let _ ← (Spec Bool (Fin 8)).query (.inr (b.val == 1))
  pure ()

example : cost (fun j _ => j) mixedReads
    (fun _ m j _ _ => (targets j * (m + 1) : ℕ)) 2 0 ∅ [] * (8 : ENNReal)⁻¹ = 7 / 16 := by
  let f := fun (y : Fin 8) (b : Fin 2) =>
    costStep (D := Bool) (Y := Fin 8) (fun j _ => j) (.inr (b.val == 1))
      (fun _ m j _ _ => (targets j * (m + 1) : ℕ)) 1 1
      ((∅ : Cache Bool (Fin 8)).cacheQuery false y) [⟨false, y⟩]
  change ((↑(0 : ℕ) : ENNReal) + ⨆ y, ∫⁻ b, f y b ∂𝒟[ProbComp.uniformFin 1]) * _ = _
  have h (y : Fin 8) : ∫⁻ b, f y b ∂𝒟[ProbComp.uniformFin 1] = (7 : ENNReal) / 2 := by
    rw [ProbComp.lintegral_evalDist_uniformFin, Fin.sum_univ_two]
    have hz : f y 0 = 3 := by
      change (↑(3 : ℕ) : ENNReal) = 3
      norm_num
    rw [hz]
    norm_num [f, costStep, targets]
  simp only [h, iSup_const, Nat.cast_zero, zero_add]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div]

-- A zero hash budget still admits private draws.
example : IsQueryBoundP (liftM ((Spec Bool (Fin 8)).query (.inl 1)) >>=
    fun _ => pure () : Program Bool (Fin 8) Unit) (·.isRight) 0 := by
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨by simp, fun _ => isQueryBoundP_pure ..⟩

end VCVioTest.AdaptiveMeasure
