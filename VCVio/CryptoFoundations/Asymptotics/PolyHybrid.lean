/-
Copyright (c) 2026 Aleksei Voskresenskii. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
-/

module

public import VCVio.CryptoFoundations.Asymptotics.Security
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.OracleComp.EvalDist.Measure
import VCVio.OracleComp.EvalDist.Sum

/-!
# Polynomial-length hybrid arguments

`SecurityGame.secureAgainst_of_hybrid` handles a constant number of hybrids. When the number of
hops `k n` grows polynomially in the security parameter `n`, a reduction samples an index
`j ∈ Fin (k n)` and plays the `j`-th adjacent hop.

Because exact uniform sampling over an arbitrary `k` is not a fixed-length fair-coin procedure,
`truncatedRejectIndex k T` rounds up to `K = 2 ^ Nat.clog 2 k < 2 * k` and performs at most `T`
independent draws of `Nat.clog 2 k` fair coins (`drawPow2`). On the first draw below `k` it
returns that index; if all `T` draws fail (or `k = 0`), it returns `none`, for which the reduction
outputs a constant bit with zero advantage.

* The worst-case query cost is strictly bounded by `T * Nat.clog 2 k` fair-coin draws
  (`isTotalQueryBound_truncatedRejectIndex`).
* With rejection rate `δ = (K - k) / K < 1 / 2`, the signed average advantage over
  `truncatedRejectIndex k T` is exactly `(1 - δ ^ T) * (w 0 - w k) / k`
  (`expectedSignedHop_truncatedRejectIndex`).
* The loss factor `k / (1 - δ ^ T)` exceeds `k` by less than `k / (2 ^ T - 1)`
  (`truncatedReject_excess_lt`); `T = 1` recovers single-draw zero-padding with loss `K < 2 * k`,
  and `T = 20` gives excess ratio below `1 / 1048575`.
* `SecurityGame.secureAgainst_of_poly_hybrid` works with signed differences in `ℝ` rather than
  truncated subtraction in `ℝ≥0∞`, handles `k n = 0`, and assumes negligibility of the single
  random-index adversary rather than uniform negligibility across hops.
-/

public section

open OracleComp OracleSpec ENNReal Filter

namespace SecurityGame

/-! ## Exact fair-coin sampling over powers of two -/

/-- Sample uniformly from `Fin (2 ^ m)` using exactly `m` fair coin flips (`unifSpec.query 1`). -/
@[expose] def drawPow2 : (m : ℕ) → ProbComp (Fin (2 ^ m))
  | 0 => pure ⟨0, by simp⟩
  | m + 1 => do
      let b ← ($ᵗ (Fin 2) : ProbComp (Fin 2))
      let x ← drawPow2 m
      return ⟨if b.val = 1 then x.val + 2 ^ m else x.val, by
        have hx := x.isLt
        have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
        split <;> omega⟩

/-- `drawPow2 m` makes at most `m` queries to `unifSpec` in the worst case. -/
theorem isTotalQueryBound_drawPow2 : ∀ m : ℕ, IsTotalQueryBound (drawPow2 m) m
  | 0 => by simp [drawPow2]
  | m + 1 => by
      have hb : IsTotalQueryBound ($ᵗ (Fin 2) : ProbComp (Fin 2)) 1 := by
        rw [isTotalQueryBound_def]
        exact ⟨by decide, fun _ => trivial⟩
      rw [drawPow2]
      refine (isTotalQueryBound_bind hb fun _ =>
        isTotalQueryBound_bind (isTotalQueryBound_drawPow2 m) fun _ =>
          isTotalQueryBound_pure _ 0).mono (by omega)

/-- Every element of `Fin (2 ^ m)` is returned by `drawPow2 m` with probability `(2 ^ m)⁻¹`. -/
theorem prEvent_drawPow2_eq_singleton : ∀ (m : ℕ) (y : Fin (2 ^ m)),
    Pr{let x ← drawPow2 m}[x = y] = ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹
  | 0, y => by
      have hy : y = ⟨0, by simp⟩ := Fin.ext (by omega)
      subst hy
      simp [drawPow2]
  | m + 1, y => by
      unfold drawPow2
      rw [prEvent_bind_eq_tsum]
      have hcoin : ∀ b : Fin 2, Pr{let x ← ($ᵗ (Fin 2) : ProbComp (Fin 2))}[x = b] =
          (2 : ℝ≥0∞)⁻¹ := fun b => by
        have h := SampleableType.prEvent_uniformSample_eq_singleton (α := Fin 2) b
        simpa only [Fintype.card_fin, Nat.cast_ofNat] using h
      rw [tsum_fintype, Fin.sum_univ_two]
      have hyLt : y.val < 2 ^ m + 2 ^ m := by
        have := y.isLt
        have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
        omega
      have hterm : ∀ (b : Fin 2),
          Pr{let x ← (do
            let x ← drawPow2 m
            pure (⟨if b.val = 1 then x.val + 2 ^ m else x.val, by
              have hx := x.isLt
              have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
              split <;> omega⟩ : Fin (2 ^ (m + 1))))}[x = y] =
          if b.val = 1 ↔ 2 ^ m ≤ y.val then ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
        intro b
        rw [prEvent_bind_eq_tsum]
        fin_cases b
        · by_cases hge : 2 ^ m ≤ y.val
          · simp only [zero_ne_one, hge, iff_true, ↓reduceIte]
            refine tsum_eq_zero_iff.2 fun x => ?_
            have hne : (⟨x.val, by
                have hx := x.isLt
                have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
                omega⟩ : Fin (2 ^ (m + 1))) ≠ y := fun h => by
              have hv : x.val = y.val := congrArg Fin.val h
              have := x.isLt
              omega
            simp [hne]
          · let x0 : Fin (2 ^ m) := ⟨y.val, by omega⟩
            rw [tsum_eq_single x0]
            · simp [hge, x0, prEvent_drawPow2_eq_singleton m]
            · intro x hx
              have hne : (⟨x.val, by
                  have hx' := x.isLt
                  have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
                  omega⟩ : Fin (2 ^ (m + 1))) ≠ y := fun h =>
                hx (Fin.ext (by have hv : x.val = y.val := congrArg Fin.val h; omega))
              simp [hne]
        · by_cases hge : 2 ^ m ≤ y.val
          · let x0 : Fin (2 ^ m) := ⟨y.val - 2 ^ m, by omega⟩
            rw [tsum_eq_single x0]
            · simp [hge, x0, Nat.sub_add_cancel hge, prEvent_drawPow2_eq_singleton m]
            · intro x hx
              have hne : (⟨x.val + 2 ^ m, by
                  have hx' := x.isLt
                  have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
                  omega⟩ : Fin (2 ^ (m + 1))) ≠ y := fun h =>
                hx (Fin.ext (by
                  have hv : x.val + 2 ^ m = y.val := congrArg Fin.val h
                  change x.val = y.val - 2 ^ m
                  omega))
              simp [hne]
          · simp only [true_iff, hge, ↓reduceIte]
            refine tsum_eq_zero_iff.2 fun x => ?_
            have hne : (⟨x.val + 2 ^ m, by
                have hx := x.isLt
                have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
                omega⟩ : Fin (2 ^ (m + 1))) ≠ y := fun h => by
              have hv : x.val + 2 ^ m = y.val := congrArg Fin.val h
              omega
            simp [hne]
      rw [hcoin 0, hcoin 1, hterm 0, hterm 1]
      by_cases hge : 2 ^ m ≤ y.val
      · simp only [Fin.isValue, Fin.val_zero, Fin.val_one, zero_ne_one, hge, iff_true,
          ↓reduceIte, mul_zero, zero_add]
        rw [pow_succ, mul_comm, Nat.cast_mul,
          ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by finiteness))]
        norm_num
      · simp only [Fin.isValue, Fin.val_zero, Fin.val_one, zero_ne_one, hge, iff_false,
          ↓reduceIte]
        rw [pow_succ, mul_comm, Nat.cast_mul,
          ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by finiteness))]
        norm_num

/-! ## Truncated rejection sampling over `[0, k)` -/

/-- Rounding `k > 0` up to `K = 2 ^ Nat.clog 2 k` stays strictly below `2 * k`. -/
theorem pow_clog_two_bounds {k : ℕ} (hk : 0 < k) :
    k ≤ 2 ^ Nat.clog 2 k ∧ 2 ^ Nat.clog 2 k < 2 * k := by
  refine ⟨Nat.le_pow_clog (by decide) k, ?_⟩
  by_cases h1 : k = 1
  · subst h1; norm_num
  · have hpos : 0 < Nat.clog 2 k := by
      by_contra h0
      have hz : Nat.clog 2 k = 0 := Nat.eq_zero_of_not_pos h0
      have hle := Nat.le_pow_clog (by decide : 1 < 2) k
      rw [hz, pow_zero] at hle
      omega
    have hlt : 2 ^ (Nat.clog 2 k - 1) < k := by
      by_contra hge
      have hle : k ≤ 2 ^ (Nat.clog 2 k - 1) := Nat.le_of_not_lt hge
      have hc := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 hle
      omega
    have hpow : 2 ^ Nat.clog 2 k = 2 * 2 ^ (Nat.clog 2 k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ, mul_comm]
    omega

/-- The rejection probability `δ = (K - k) / K` when `K = 2 ^ Nat.clog 2 k` is strictly `< 1 / 2`.
-/
theorem rejectRate_lt_half {k : ℕ} (hk : 0 < k) :
    (((2 ^ Nat.clog 2 k - k : ℕ) : ℝ) / ((2 ^ Nat.clog 2 k : ℕ) : ℝ)) < 1 / 2 := by
  obtain ⟨hle, hlt⟩ := pow_clog_two_bounds hk
  have hKpos : (0 : ℝ) < (2 ^ Nat.clog 2 k : ℕ) := by positivity
  rw [div_lt_div_iff₀ hKpos (by norm_num : (0 : ℝ) < 2)]
  have : (2 ^ Nat.clog 2 k - k : ℕ) * 2 < 1 * 2 ^ Nat.clog 2 k := by omega
  exact_mod_cast this

/-- Strict worst-case `T`-round truncated rejection sampling over `Fin k`. For `k = 0` or `T = 0`,
immediately returns `none`. Otherwise performs up to `T` draws from `drawPow2 (Nat.clog 2 k)`. -/
@[expose] def truncatedRejectIndex (k : ℕ) : (T : ℕ) → ProbComp (Option (Fin k))
  | 0 => pure none
  | T + 1 =>
      if _hk : 0 < k then do
        let r ← drawPow2 (Nat.clog 2 k)
        if hr : r.val < k then
          return some ⟨r.val, hr⟩
        else
          truncatedRejectIndex k T
      else
        pure none

/-- `truncatedRejectIndex k T` uses at most `T * Nat.clog 2 k` fair-coin queries in the worst
case. -/
theorem isTotalQueryBound_truncatedRejectIndex (k : ℕ) :
    ∀ T : ℕ, IsTotalQueryBound (truncatedRejectIndex k T) (T * Nat.clog 2 k)
  | 0 => by simp [truncatedRejectIndex]
  | T + 1 => by
      by_cases hk : 0 < k
      · rw [truncatedRejectIndex, dite_eq_left hk, Nat.add_mul, one_mul, add_comm]
        refine isTotalQueryBound_bind (isTotalQueryBound_drawPow2 _) fun r => ?_
        split
        · exact (isTotalQueryBound_pure _ _).mono (Nat.zero_le _)
        · exact isTotalQueryBound_truncatedRejectIndex k T
      · rw [truncatedRejectIndex, dite_eq_right hk]
        simp

/-- Probability of rejecting in a single draw from `drawPow2 (Nat.clog 2 k)` for `k > 0`. -/
private theorem prEvent_drawPow2_ge {k : ℕ} (hk : 0 < k) :
    Pr{let r ← drawPow2 (Nat.clog 2 k)}[¬ r.val < k] =
      ((2 ^ Nat.clog 2 k - k : ℕ) : ℝ≥0∞) * ((2 ^ Nat.clog 2 k : ℕ) : ℝ≥0∞)⁻¹ := by
  let K := 2 ^ Nat.clog 2 k
  have hle : k ≤ K := (pow_clog_two_bounds hk).1
  have hsum : Pr{let r ← drawPow2 (Nat.clog 2 k)}[¬ r.val < k] =
      ∑ r : Fin K, if ¬ r.val < k then Pr{let x ← drawPow2 (Nat.clog 2 k)}[x = r] else 0 := by
    rw [show Pr{let r ← drawPow2 (Nat.clog 2 k)}[¬ r.val < k] =
        ∑' r : Fin K, Pr{let x ← drawPow2 (Nat.clog 2 k)}[x = r] *
          (if ¬ r.val < k then (1 : ℝ≥0∞) else 0) by
      have h := prEvent_bind_eq_tsum (drawPow2 (Nat.clog 2 k)) (fun r => pure r)
        (fun r : Fin K => ¬ r.val < k)
      simpa only [bind_pure, prEvent_pure] using h]
    rw [tsum_fintype]
    refine Finset.sum_congr rfl fun r _ => by split <;> simp
  rw [hsum]
  have hcard : (Finset.univ.filter fun r : Fin K => ¬ r.val < k).card = K - k := by
    have hcomp : (Finset.univ.filter fun r : Fin K => r.val < k).card = k := by
      have : (Finset.univ.filter fun r : Fin K => r.val < k).card =
          (Finset.univ : Finset (Fin k)).card :=
        Finset.card_bij (fun r hr => ⟨r.val, (Finset.mem_filter.1 hr).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hle⟩, by simp [j.isLt], Fin.ext rfl⟩)
      simpa using this
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K)))
      (p := fun r : Fin K => r.val < k)
    simp only [Finset.card_univ, Fintype.card_fin] at htot
    omega
  calc ∑ r : Fin K, (if ¬ r.val < k then Pr{let x ← drawPow2 (Nat.clog 2 k)}[x = r] else 0)
      = ∑ r ∈ Finset.univ.filter (fun r : Fin K => ¬ r.val < k),
          ((K : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ => ?_
        split
        · exact prEvent_drawPow2_eq_singleton _ r
        · rfl
    _ = ((K - k : ℕ) : ℝ≥0∞) * ((K : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]

/-- Exact probability that all `T` draws fail: `δ ^ T`, where `δ = (K - k) / K`. -/
theorem prEvent_truncatedRejectIndex_none_toReal {k : ℕ} (hk : 0 < k) :
    ∀ T : ℕ, (Pr{let x ← truncatedRejectIndex k T}[x = none]).toReal =
      (((2 ^ Nat.clog 2 k - k : ℕ) : ℝ) / ((2 ^ Nat.clog 2 k : ℕ) : ℝ)) ^ T
  | 0 => by simp [truncatedRejectIndex]
  | T + 1 => by
      let K := 2 ^ Nat.clog 2 k
      have hKpos : K ≠ 0 := by positivity
      rw [truncatedRejectIndex, dite_eq_left hk, prEvent_bind_eq_tsum, tsum_fintype]
      have hterm : ∀ r : Fin K,
          Pr{let x ← drawPow2 (Nat.clog 2 k)}[x = r] *
            Pr{let y ← (if hr : r.val < k then pure (some ⟨r.val, hr⟩)
              else truncatedRejectIndex k T)}[y = none] =
          if ¬ r.val < k then
            Pr{let x ← drawPow2 (Nat.clog 2 k)}[x = r] *
              Pr{let y ← truncatedRejectIndex k T}[y = none]
          else 0 := fun r => by
        by_cases hr : r.val < k <;> simp [hr]
      simp_rw [hterm]
      rw [show (∑ r : Fin K,
          if ¬ r.val < k then
            Pr{let x ← drawPow2 (Nat.clog 2 k)}[x = r] *
              Pr{let y ← truncatedRejectIndex k T}[y = none]
          else 0) =
          (∑ r : Fin K,
            if ¬ r.val < k then Pr{let x ← drawPow2 (Nat.clog 2 k)}[x = r] else 0) *
            Pr{let y ← truncatedRejectIndex k T}[y = none] by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by split <;> simp]
      rw [show (∑ r : Fin K,
          if ¬ r.val < k then Pr{let x ← drawPow2 (Nat.clog 2 k)}[x = r] else 0) =
          Pr{let r ← drawPow2 (Nat.clog 2 k)}[¬ r.val < k] by
        have h := prEvent_bind_eq_tsum (drawPow2 (Nat.clog 2 k)) (fun r => pure r)
          (fun r : Fin K => ¬ r.val < k)
        rw [tsum_fintype] at h
        simpa only [bind_pure, prEvent_pure, mul_ite, mul_one, mul_zero] using h.symm]
      rw [prEvent_drawPow2_ge hk, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, ENNReal.toReal_natCast, ← div_eq_mul_inv,
        prEvent_truncatedRejectIndex_none_toReal hk T, pow_succ']

/-- Exact probability of returning a given index `j : Fin k`: `(1 - δ ^ T) / k`. -/
theorem prEvent_truncatedRejectIndex_some_toReal {k : ℕ} (hk : 0 < k) (j : Fin k) :
    ∀ T : ℕ, (Pr{let x ← truncatedRejectIndex k T}[x = some j]).toReal =
      (1 - (((2 ^ Nat.clog 2 k - k : ℕ) : ℝ) / ((2 ^ Nat.clog 2 k : ℕ) : ℝ)) ^ T) / (k : ℝ)
  | 0 => by simp [truncatedRejectIndex]
  | T + 1 => by
      let K := 2 ^ Nat.clog 2 k
      have hle : k ≤ K := (pow_clog_two_bounds hk).1
      have hKpos : (0 : ℝ) < K := by positivity
      have hkpos : (0 : ℝ) < k := by positivity
      let jK : Fin K := ⟨j.val, lt_of_lt_of_le j.isLt hle⟩
      rw [truncatedRejectIndex, dite_eq_left hk, prEvent_bind_eq_tsum, tsum_fintype]
      have hsplit : (∑ r : Fin K,
          Pr{let x ← drawPow2 (Nat.clog 2 k)}[x = r] *
            Pr{let y ← (if hr : r.val < k then pure (some ⟨r.val, hr⟩)
              else truncatedRejectIndex k T)}[y = some j]) =
          ((K : ℕ) : ℝ≥0∞)⁻¹ +
            (((K - k : ℕ) : ℝ≥0∞) * ((K : ℕ) : ℝ≥0∞)⁻¹) *
              Pr{let y ← truncatedRejectIndex k T}[y = some j] := by
        have hpart : ∀ r : Fin K,
            Pr{let x ← drawPow2 (Nat.clog 2 k)}[x = r] *
              Pr{let y ← (if hr : r.val < k then pure (some ⟨r.val, hr⟩)
                else truncatedRejectIndex k T)}[y = some j] =
            (if r = jK then ((K : ℕ) : ℝ≥0∞)⁻¹ else 0) +
            (if ¬ r.val < k then Pr{let x ← drawPow2 (Nat.clog 2 k)}[x = r] *
              Pr{let y ← truncatedRejectIndex k T}[y = some j] else 0) := fun r => by
          by_cases hr : r.val < k
          · have hneq : (some (⟨r.val, hr⟩ : Fin k) = some j) ↔ r = jK := by
              constructor
              · intro h
                have hv : r.val = j.val := congrArg Fin.val (Option.some.inj h)
                exact Fin.ext hv
              · intro h
                have hv : r.val = j.val := congrArg Fin.val h
                exact congrArg some (Fin.ext hv)
            simp only [hr, ↓reduceDIte, prEvent_pure, not_true_eq_false, ↓reduceIte, add_zero]
            by_cases he : r = jK
            · rw [ite_eq_left (hneq.2 he), ite_eq_left he, mul_one, prEvent_drawPow2_eq_singleton]
            · rw [ite_eq_right (mt hneq.1 he), ite_eq_right he, mul_zero]
          · have hne : r ≠ jK := fun he => hr (he ▸ j.isLt)
            simp [hr, hne]
        simp_rw [hpart]
        rw [Finset.sum_add_distrib]
        congr 1
        · simp
        · rw [show (∑ r : Fin K,
              if ¬ r.val < k then
                Pr{let x ← drawPow2 (Nat.clog 2 k)}[x = r] *
                  Pr{let y ← truncatedRejectIndex k T}[y = some j]
              else 0) =
              (∑ r : Fin K,
                if ¬ r.val < k then Pr{let x ← drawPow2 (Nat.clog 2 k)}[x = r] else 0) *
                Pr{let y ← truncatedRejectIndex k T}[y = some j] by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => by split <;> simp]
          congr 1
          rw [← prEvent_drawPow2_ge hk]
          have h := prEvent_bind_eq_tsum (drawPow2 (Nat.clog 2 k)) (fun r => pure r)
            (fun r : Fin K => ¬ r.val < k)
          rw [tsum_fintype] at h
          simpa only [bind_pure, prEvent_pure, mul_ite, mul_one, mul_zero] using h.symm
      rw [hsplit, ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
        ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, ENNReal.toReal_natCast,
        prEvent_truncatedRejectIndex_some_toReal hk j T]
      set δ : ℝ := ((K - k : ℕ) : ℝ) / (K : ℝ)
      have hδ : 1 - δ = (k : ℝ) / (K : ℝ) := by
        have hsub : ((K - k : ℕ) : ℝ) = (K : ℝ) - (k : ℝ) := Nat.cast_sub hle
        rw [show δ = ((K : ℝ) - (k : ℝ)) / (K : ℝ) by simpa [δ] using congrArg (· / (K : ℝ)) hsub]
        field_simp [hKpos.ne']
        ring
      rw [show ((K - k : ℕ) : ℝ) * (K : ℝ)⁻¹ = δ by simp [δ, div_eq_mul_inv],
        show (K : ℝ)⁻¹ = (1 - δ) / (k : ℝ) by rw [hδ]; field_simp [hkpos.ne', hKpos.ne']]
      rw [pow_succ']
      field_simp [hkpos.ne']
      ring

/-- The loss factor `k / (1 - δ ^ T)` has excess ratio `δ ^ T / (1 - δ ^ T) < 1 / (2 ^ T - 1)`
whenever `k > 0` and `T > 0`. At `T = 20`, this is strictly below `1 / 1048575`. -/
theorem truncatedReject_excess_lt {k T : ℕ} (hk : 0 < k) (hT : 0 < T) :
    let δ : ℝ := ((2 ^ Nat.clog 2 k - k : ℕ) : ℝ) / ((2 ^ Nat.clog 2 k : ℕ) : ℝ)
    δ ^ T / (1 - δ ^ T) < 1 / ((2 : ℝ) ^ T - 1) := by
  intro δ
  have hδ0 : 0 ≤ δ := by positivity
  have hδhalf : δ < 1 / 2 := rejectRate_lt_half hk
  have hpow : δ ^ T < (1 / 2 : ℝ) ^ T := pow_lt_pow_left₀ hδhalf hδ0 (Nat.ne_of_gt hT)
  have hhalf_eq : (1 / 2 : ℝ) ^ T = 1 / (2 : ℝ) ^ T := by simp
  rw [hhalf_eq] at hpow
  have h2gt : (1 : ℝ) < (2 : ℝ) ^ T := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hT)
  have hd1 : 0 < 1 - δ ^ T := by
    have : 1 / (2 : ℝ) ^ T < 1 := (div_lt_one (by positivity)).2 h2gt
    linarith
  have hd2 : 0 < (2 : ℝ) ^ T - 1 := by linarith
  rw [div_lt_div_iff₀ hd1 hd2]
  have hmul : δ ^ T * (2 : ℝ) ^ T < 1 := by
    have := (lt_div_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ T by positivity)).1 hpow
    linarith
  linarith

/-- The loss factor `k / (1 - δ ^ T)` is always at most `2 * k` for `T ≥ 1`. -/
theorem truncatedReject_loss_le_two_mul {k T : ℕ} (hk : 0 < k) (hT : 1 ≤ T) :
    let δ : ℝ := ((2 ^ Nat.clog 2 k - k : ℕ) : ℝ) / ((2 ^ Nat.clog 2 k : ℕ) : ℝ)
    (k : ℝ) / (1 - δ ^ T) ≤ 2 * (k : ℝ) := by
  intro δ
  have hδ0 : 0 ≤ δ := by positivity
  have hδhalf : δ < 1 / 2 := rejectRate_lt_half hk
  have hpow : δ ^ T ≤ 1 / 2 := by
    calc δ ^ T ≤ (1 / 2 : ℝ) ^ T := pow_le_pow_left₀ hδ0 hδhalf.le T
      _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hT
      _ = 1 / 2 := pow_one _
  have hd : 1 / 2 ≤ 1 - δ ^ T := by linarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-! ## Signed telescoping for growing hybrid chains -/

/-- Expected signed hop difference under `truncatedRejectIndex k T` (returning `0` on `none`). -/
noncomputable def expectedSignedHop (w : ℕ → ℝ) (k T : ℕ) : ℝ :=
  ∑ j : Fin k, (Pr{let x ← truncatedRejectIndex k T}[x = some j]).toReal *
    (w j.val - w (j.val + 1))

/-- Exact signed telescoping identity: for `k > 0`, the expected signed advantage over
`truncatedRejectIndex k T` equals `(1 - δ ^ T) * (w 0 - w k) / k`. -/
theorem expectedSignedHop_eq (w : ℕ → ℝ) {k : ℕ} (hk : 0 < k) (T : ℕ) :
    let δ : ℝ := ((2 ^ Nat.clog 2 k - k : ℕ) : ℝ) / ((2 ^ Nat.clog 2 k : ℕ) : ℝ)
    expectedSignedHop w k T = (1 - δ ^ T) * (w 0 - w k) / (k : ℝ) := by
  intro δ
  unfold expectedSignedHop
  simp_rw [prEvent_truncatedRejectIndex_some_toReal hk _ T, ← Finset.mul_sum]
  have htel : ∑ j : Fin k, (w j.val - w (j.val + 1)) = w 0 - w k := by
    rw [Fin.sum_univ_eq_sum_range (fun i => w i - w (i + 1))]
    exact Finset.sum_range_sub' w k
  rw [htel]
  ring

/-- For `k > 0` and `T ≥ 1`, `|w 0 - w k| ≤ 2 * k * |expectedSignedHop w k T|`. -/
theorem abs_sub_le_two_mul_expectedSignedHop (w : ℕ → ℝ) {k T : ℕ} (hk : 0 < k) (hT : 1 ≤ T) :
    |w 0 - w k| ≤ 2 * (k : ℝ) * |expectedSignedHop w k T| := by
  set δ : ℝ := ((2 ^ Nat.clog 2 k - k : ℕ) : ℝ) / ((2 ^ Nat.clog 2 k : ℕ) : ℝ)
  have hδ0 : 0 ≤ δ := by positivity
  have hδhalf : δ < 1 / 2 := rejectRate_lt_half hk
  have hd_pos : 0 < 1 - δ ^ T := by
    have : δ ^ T ≤ 1 / 2 := (pow_le_pow_left₀ hδ0 hδhalf.le T).trans
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hT).trans_eq (pow_one _))
    linarith
  have hkpos : (0 : ℝ) < k := by positivity
  have heq : expectedSignedHop w k T = (1 - δ ^ T) * (w 0 - w k) / (k : ℝ) :=
    expectedSignedHop_eq w hk T
  have hsolve : |w 0 - w k| = (k : ℝ) / (1 - δ ^ T) * |expectedSignedHop w k T| := by
    rw [heq, abs_div, abs_mul, abs_of_pos hd_pos, abs_of_pos hkpos]
    field_simp [hd_pos.ne', hkpos.ne']
  rw [hsolve]
  exact mul_le_mul_of_nonneg_right (truncatedReject_loss_le_two_mul hk hT) (abs_nonneg _)

/-! ## Growing-number-of-hybrids security theorems -/

/-- **Polynomial-length hybrid argument (signed distinguishing form).**
For every adversary `A` in `isPPT`, let `w A n j` be the real acceptance probability of hybrid `j`
at security parameter `n`, across `k n ≤ p.eval n` hops. If `reduce A` lies in `isPPT'` and its
advantage dominates `|expectedSignedHop (w A n) (k n) (T n)|` (where `T n ≥ 1` is the truncation
round budget, e.g. `1` for zero-padding or `20` for excess `< 1 / 1048575`), then security of `g'`
against `isPPT'` implies security of `g` against `isPPT`.

This does not require uniform negligibility across individual hops, handles `k n = 0`, and avoids
`ℝ≥0∞` subtraction truncation. -/
theorem secureAgainst_of_poly_hybrid {Adv Adv' : Type*}
    {g : SecurityGame Adv} {g' : SecurityGame Adv'}
    {isPPT : Adv → Prop} {isPPT' : Adv' → Prop}
    {reduce : Adv → Adv'}
    {k T : ℕ → ℕ} {p : Polynomial ℕ}
    {w : Adv → ℕ → ℕ → ℝ}
    (hk : ∀ n, k n ≤ p.eval n)
    (hT : ∀ n, 1 ≤ T n)
    (hreduce : ∀ A, isPPT A → isPPT' (reduce A))
    (hadv : ∀ A, isPPT A → ∀ n, g.advantage A n ≤ ENNReal.ofReal |w A n 0 - w A n (k n)|)
    (hhop : ∀ A, isPPT A → ∀ n,
      ENNReal.ofReal |expectedSignedHop (w A n) (k n) (T n)| ≤ g'.advantage (reduce A) n)
    (hsecure : g'.secureAgainst isPPT') :
    g.secureAgainst isPPT := by
  intro A hA
  refine negligible_of_le (fun n => ?_)
    (negligible_polynomial_mul (hsecure (reduce A) (hreduce A hA)) (2 * p))
  by_cases hkn : k n = 0
  · refine (hadv A hA n).trans ?_
    simp [hkn]
  · have hkpos : 0 < k n := Nat.pos_of_ne_zero hkn
    calc g.advantage A n
        ≤ ENNReal.ofReal |w A n 0 - w A n (k n)| := hadv A hA n
      _ ≤ ENNReal.ofReal (2 * (k n : ℝ) * |expectedSignedHop (w A n) (k n) (T n)|) :=
          ENNReal.ofReal_le_ofReal (abs_sub_le_two_mul_expectedSignedHop (w A n) hkpos (hT n))
      _ = ((2 * k n : ℕ) : ℝ≥0∞) * ENNReal.ofReal |expectedSignedHop (w A n) (k n) (T n)| := by
          rw [ENNReal.ofReal_mul (by positivity)]
          simp [ENNReal.ofReal_natCast, ENNReal.ofReal_mul]
      _ ≤ ↑((2 * p).eval n) * g'.advantage (reduce A) n := by
          refine mul_le_mul' ?_ (hhop A hA n)
          simp only [Polynomial.eval_mul, Polynomial.eval_ofNat]
          exact_mod_cast Nat.mul_le_mul_left 2 (hk n)

/-- **Polynomial-length hybrid argument (one-sided mean-loss form).**
When `g.advantage A n` is bounded by `g₀.advantage A n` plus the sum of `k n ≤ p.eval n`
nonnegative hop errors whose mean `(k n)⁻¹ * ∑ j < k n, ε A n j` is bounded by a reduced
adversary's advantage (with `k n = 0` handled trivially), security transfers directly. -/
theorem secureAgainst_of_poly_hybrid_mean {Adv Adv' : Type*}
    {g g₀ : SecurityGame Adv} {g' : SecurityGame Adv'}
    {isPPT : Adv → Prop} {isPPT' : Adv' → Prop}
    {reduce : Adv → Adv'}
    {k : ℕ → ℕ} {p : Polynomial ℕ}
    {ε : Adv → ℕ → ℕ → ℝ≥0∞}
    (hk : ∀ n, k n ≤ p.eval n)
    (hreduce : ∀ A, isPPT A → isPPT' (reduce A))
    (hchain : ∀ A, isPPT A → ∀ n,
      g.advantage A n ≤ g₀.advantage A n + ∑ j ∈ Finset.range (k n), ε A n j)
    (hmean : ∀ A, isPPT A → ∀ n, 0 < k n →
      (∑ j ∈ Finset.range (k n), ε A n j) ≤ (k n : ℝ≥0∞) * g'.advantage (reduce A) n)
    (hg₀ : g₀.secureAgainst isPPT)
    (hsecure : g'.secureAgainst isPPT') :
    g.secureAgainst isPPT := by
  intro A hA
  refine negligible_of_le (fun n => ?_)
    (negligible_add (hg₀ A hA) (negligible_polynomial_mul (hsecure (reduce A) (hreduce A hA)) p))
  refine (hchain A hA n).trans (add_le_add_right ?_ _)
  by_cases hkn : k n = 0
  · simp [hkn]
  · refine (hmean A hA n (Nat.pos_of_ne_zero hkn)).trans ?_
    exact mul_le_mul' (by exact_mod_cast hk n) le_rfl

/-! ## Counterexamples to naive formulations -/

/-- Truncated subtraction in `ℝ≥0∞` fails to telescope on `p = (1, 0, 1)`. -/
theorem ennreal_tsub_no_telescope :
    ((1 : ℝ≥0∞) - 1) ≠ ((1 : ℝ≥0∞) - 0) + ((0 : ℝ≥0∞) - 1) := by
  norm_num

/-- Uniform negligibility of individual hops is not necessary for `expectedSignedHop` to vanish:
for `p = (0, 1, 0)` the max hop gap is `1`, yet the averaged signed hop and endpoint gap are `0`. -/
theorem uniform_hop_not_necessary (T : ℕ) :
    let w : ℕ → ℝ := fun j => if j = 1 then 1 else 0
    |w 0 - w 1| = 1 ∧ expectedSignedHop w 2 T = 0 ∧ w 0 - w 2 = 0 := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  rw [expectedSignedHop_eq _ (by decide) T]
  norm_num

end SecurityGame
