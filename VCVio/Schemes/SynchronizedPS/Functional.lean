/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kobi Gurkan, Quang Dao
-/

module
public import VCVio.Schemes.SynchronizedPS.Execution
public import VCVio.CryptoFoundations.GroupModel.LinearFunctional.WeightedTraceExtraction
public import VCVio.CryptoFoundations.GroupModel.LinearFunctional.TraceExtraction

/-! # Two verification-gap functionals for synchronized PS

The first functional accounts for the first secret and the second for the message-weighted
second secret. When the signing log contains at most one request per period, a fresh target
forces at least one target-period coordinate to be nonzero. This is the algebraic separation
underlying the hash reduction in Gurkan's synchronized PS proof.
-/

public section

open GroupModel.Interaction GroupModel.LinearFunctional

namespace SynchronizedPS.AGM

/-- The coefficient of one period in a unit-weighted signing message. -/
@[expose] def periodWeight {F T : Type} [Zero F] [One F] [DecidableEq T]
    (tm : T × F) (t : T) : F := if tm.1 = t then 1 else 0

/-- The two signing functionals obtained from the chronological explanation after removing
its generator position and all hash-reply positions. -/
@[expose] def signingFunctional {F T : Type} [Semiring F] [DecidableEq T]
    (weighted : Bool) (coeff : List F) (tr : List (T ⊕ (T × F))) (t : T) : F :=
  evaluate coeff.tail (tr.map (Sum.elim (fun _ => 0)
    (fun tm => periodWeight tm t * if weighted then tm.2 else 1)))

/-- Target weight minus signing weight, for either of the two secret-key coordinates. -/
@[expose] def verificationGap {F T : Type} [Ring F] [DecidableEq T]
    (weighted : Bool) (coeff : List F) (tr : List (T ⊕ (T × F))) (tm : T × F) (t : T) : F :=
  periodWeight tm t * (if weighted then tm.2 else 1) - signingFunctional weighted coeff tr t

private theorem target_gap_ne_zero {F T : Type} [Field F] [DecidableEq T]
    (coeff : List F) (signed : List (T × F)) (tm : T × F)
    (hperiod : AggregateSignatureAlg.Synchronized.OnePerPeriod signed) (hfresh : tm ∉ signed) :
    1 - evaluate coeff (signed.map (fun m => periodWeight m tm.1)) ≠ 0 ∨
      tm.2 - evaluate coeff (signed.map (fun m => periodWeight m tm.1 * m.2)) ≠ 0 := by
  induction signed generalizing coeff with
  | nil => simp [evaluate]
  | cons m rest ih =>
    obtain ⟨hm, hp⟩ := List.nodup_cons.mp hperiod
    obtain ⟨hne, hf⟩ := not_or.mp (List.mem_cons.not.mp hfresh)
    by_cases ht : m.1 = tm.1
    · have hrest : ∀ n ∈ rest, periodWeight n tm.1 = (0 : F) := fun n hn =>
        ite_eq_right fun heq => hm (List.mem_map.mpr ⟨n, hn, heq.trans ht.symm⟩)
      rw [List.map_cons, List.map_cons, evaluate_cons, evaluate_cons,
        evaluate_eq_zero _ _ (List.forall_mem_map.2 hrest),
        evaluate_eq_zero _ _ (List.forall_mem_map.2 fun n hn => by rw [hrest n hn, zero_mul])]
      simp only [periodWeight, ht, ↓reduceIte, smul_eq_mul, mul_one, one_mul, add_zero, sub_ne_zero]
      by_cases hc : coeff.headD 0 = 1
      · exact Or.inr fun h => hne (Prod.ext ht.symm (by rw [h, hc, one_mul]))
      · exact Or.inl (Ne.symm hc)
    · simpa only [List.map_cons, evaluate_cons, periodWeight, ht, ↓reduceIte,
        mul_zero, zero_mul, smul_zero, zero_add] using ih coeff.tail hp hf

/-- A fresh target and a synchronized signing log force a nonzero coordinate at the target
period in at least one of the two verification-gap functionals. -/
theorem verificationGap_ne_zero {F T : Type} [Field F] [DecidableEq T]
    (coeff : List F) (tr : List (T ⊕ (T × F))) (tm : T × F)
    (hperiod : AggregateSignatureAlg.Synchronized.OnePerPeriod (weightedSignedMessages tr))
    (hfresh : tm ∉ weightedSignedMessages tr) :
    verificationGap false coeff tr tm tm.1 ≠ 0 ∨
      verificationGap true coeff tr tm tm.1 ≠ 0 := by
  have h := target_gap_ne_zero (signingCoefficients coeff.tail tr)
    (weightedSignedMessages tr) tm hperiod hfresh
  simpa only [verificationGap, signingFunctional, evaluate_signingCoefficients,
    periodWeight, Bool.false_eq_true, ↓reduceIte, mul_one, one_mul] using h

/-- Scalar table evaluation of the signing functional, with optional message weighting. -/
@[expose] def signingScalar {F T : Type} [Semiring F] (weighted : Bool)
    (coeff : List F) (tr : List (T ⊕ (T × F))) (ρ : T → F) : F :=
  evaluate coeff.tail (tr.map (Sum.elim (fun _ => 0)
    (fun tm => ρ tm.1 * if weighted then tm.2 else 1)))

/-- Both secret coefficients of the aggregate representation are chronological signing sums. -/
theorem representation_secret {F T : Type} [CommSemiring F] (weighted : Bool)
    (coeff : List F) (tr : List (T ⊕ (T × F))) (ρ : T → F) :
    (if weighted then (representation coeff tr ρ).2.2 else (representation coeff tr ρ).2.1) =
      signingScalar weighted coeff tr ρ := by
  cases weighted
  · refine (evaluate_map ((LinearMap.fst F F F).comp (LinearMap.snd F F (F × F))) _ _).symm.trans ?_
    simp [signingScalar, evaluate_cons, Sum.comp_elim]
    rfl
  · refine (evaluate_map ((LinearMap.snd F F F).comp (LinearMap.snd F F (F × F))) _ _).symm.trans ?_
    simp [signingScalar, evaluate_cons, Sum.comp_elim]
    rfl

/-- Finite scalar tables interpret the signing functional coordinate by coordinate. -/
theorem signingScalar_table {F T : Type} [CommSemiring F] [DecidableEq T]
    (weighted : Bool) (S : Finset T) (ρ : S → F) (coeff : List F)
    (tr : List (T ⊕ (T × F))) :
    signingScalar weighted coeff tr (extendTable S 0 ρ) =
      ∑ i : S, signingFunctional weighted coeff tr i.val * ρ i := by
  have hv (tm : T × F) : extendTable S 0 ρ tm.1 * (if weighted then tm.2 else 1) =
      ∑ i : S, (periodWeight tm i.val * (if weighted then tm.2 else 1)) * ρ i := by
    rw [← sum_labelWeight_mul S tm.1 ρ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _
  simp only [signingScalar, signingFunctional, evaluate_signingCoefficients, hv,
    evaluate_weighted_map]

/-- Each verification denominator is the finite-table evaluation of its gap functional. -/
theorem verificationGap_table {F T : Type} [CommRing F] [DecidableEq T]
    (weighted : Bool) (S : Finset T) (ρ : S → F) (coeff : List F)
    (tr : List (T ⊕ (T × F))) (tm : T × F) :
    extendTable S 0 ρ tm.1 * (if weighted then tm.2 else 1) -
      signingScalar weighted coeff tr (extendTable S 0 ρ) =
        ∑ i : S, verificationGap weighted coeff tr tm i.val * ρ i := by
  rw [signingScalar_table, ← sum_labelWeight_mul S tm.1 ρ, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [verificationGap, labelWeight, periodWeight]
  ring

/-- Select the message-weighted functional exactly when the first target-period gap vanishes. -/
@[expose] def selectedWeight {F T : Type} [Field F] [DecidableEq F] [DecidableEq T]
    (coeff : List F) (tr : List (T ⊕ (T × F))) (tm : T × F) : Bool :=
  decide (verificationGap false coeff tr tm tm.1 = 0)

/-- The selected verification gap has a nonzero target coordinate on every fresh synchronized
signing trace. The selection depends only on the public trace and explanation coefficients. -/
theorem selectedWeight_gap_ne_zero {F T : Type} [Field F] [DecidableEq F] [DecidableEq T]
    (coeff : List F) (tr : List (T ⊕ (T × F))) (tm : T × F)
    (hperiod : AggregateSignatureAlg.Synchronized.OnePerPeriod (weightedSignedMessages tr))
    (hfresh : tm ∉ weightedSignedMessages tr) :
    verificationGap (selectedWeight coeff tr tm) coeff tr tm tm.1 ≠ 0 := by
  unfold selectedWeight
  by_cases hx : verificationGap false coeff tr tm tm.1 = 0
  · simpa [hx] using verificationGap_ne_zero coeff tr tm hperiod hfresh
  · simp [hx]

/-- Verification of a sound representation yields the two-secret scalar equation. -/
theorem scalar_relation {F : Type} [Field F] (x y c ρ m a b d : F)
    (h : a + b * x + d * y = (x + y * m + c) * ρ) :
    x * (ρ - b) + y * (ρ * m - d) = a - c * ρ := by
  linear_combination -h

/-- The relation `x * dx + y * dy = k` determines `x` as `(k - y * dy) / dx` whenever `dx ≠ 0`.
With the two secrets swapped, it determines `y`. -/
theorem quotient_eq {F : Type} [Field F] (x y dx dy k : F)
    (h : x * dx + y * dy = k) (hd : dx ≠ 0) : (k - y * dy) / dx = x := by
  rw [← h, add_sub_cancel_right, mul_div_cancel_right₀ _ hd]

end SynchronizedPS.AGM
