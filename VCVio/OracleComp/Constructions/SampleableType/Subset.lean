/-
Copyright (c) 2024 ArkLib Contributors, 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Alexander Hicks, Quang Dao
-/

module

public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Uniform sampling with and without replacement

Fix a set of passing positions. A uniform subset of size `t` passes with probability
`choose |good| t / choose |I| t`. A vector of `t` independent draws passes with
probability `(|good| / |I|) ^ t`. The first probability is at most the second.
A sampler on the subtype of size-`t` subsets witnesses that the size is feasible.
-/

public section

open OracleComp Finset
open scoped ENNReal

variable {I : Type}

/-- The probability that every coordinate of a uniform vector belongs to a fixed set. -/
theorem SampleableType.prEvent_uniformSample_pi_mem [Fintype I] [SampleableType I]
    (good : Finset I) (t : ℕ) :
    Pr{let xs ← $ᵗ (_root_.Fin t → I)}[∀ i, xs i ∈ good] =
      ((good.card : ℝ≥0∞) / Fintype.card I) ^ t := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  have hf : univ.filter (fun xs : _root_.Fin t → I => ∀ i, xs i ∈ good) =
      Fintype.piFinset (fun _ : _root_.Fin t => good) := by
    ext xs
    simp [Fintype.mem_piFinset]
  rw [hf, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fun, Fintype.card_fin]
  push_cast
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]

/-- Probability that a uniform set of a prescribed size lies in a fixed set. -/
theorem SampleableType.prEvent_uniformSample_subset [Fintype I] (good : Finset I) (k : ℕ)
    [SampleableType {s : Finset I // s.card = k}] :
    Pr{let s ← $ᵗ {s : Finset I // s.card = k}}[s.val ⊆ good] =
      (good.card.choose k : ℝ≥0∞) / (Fintype.card I).choose k := by
  classical
  rw [SampleableType.prEvent_uniformSample, Fintype.card_finset_len,
    ← card_powersetCard k good]
  congr 2
  apply card_bij (fun s _ => s.val)
  · intro s hs
    exact mem_powersetCard.mpr ⟨(mem_filter.mp hs).2, s.property⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro s hs
    obtain ⟨h, hk⟩ := mem_powersetCard.mp hs
    exact ⟨⟨s, hk⟩, by simp [h], rfl⟩

-- Removing passing positions cannot increase their fraction.
private theorem choose_mul_pow_le {a n : ℕ} (h : a ≤ n) (t : ℕ) :
    a.choose t * n ^ t ≤ n.choose t * a ^ t := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos t)
  rw [← mul_assoc, ← mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose,
    ← Nat.descFactorial_eq_factorial_mul_choose]
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : (a - t) * n ≤ (n - t) * a := by
      by_cases ht : t ≤ a
      · rw [Nat.sub_mul, Nat.sub_mul, mul_comm n a]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul_left t h) _
      · simp [Nat.sub_eq_zero_of_le (by omega : a ≤ t)]
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ', pow_succ',
      mul_mul_mul_comm, mul_mul_mul_comm (n - t)]
    exact Nat.mul_le_mul hstep ih

/-- Distinct uniform queries accept at most as often as independent queries. -/
theorem SampleableType.prEvent_uniformSample_subset_le_pi [SampleableType I]
    (good : Finset I) (t : ℕ)
    [SampleableType {s : Finset I // s.card = t}] :
    Pr{let s ← $ᵗ {s : Finset I // s.card = t}}[s.val ⊆ good] ≤
      Pr{let xs ← $ᵗ (_root_.Fin t → I)}[∀ i, xs i ∈ good] := by
  let _ := Fintype.ofFinite I
  have ht : t ≤ Fintype.card I := by
    obtain ⟨s, hs⟩ := Classical.choice (inferInstance : Nonempty {s : Finset I // s.card = t})
    exact hs ▸ card_le_univ s
  have hn : (Fintype.card I : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have hp : ((Fintype.card I).choose t : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.choose_pos ht).ne'
  rw [SampleableType.prEvent_uniformSample_subset, SampleableType.prEvent_uniformSample_pi_mem,
    ENNReal.div_le_iff hp (by finiteness), div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow,
    mul_comm _ (↑((Fintype.card I).choose t) : ℝ≥0∞), ← mul_assoc, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl (pow_ne_zero _ hn)) (.inl (by finiteness))]
  exact_mod_cast choose_mul_pow_le (card_le_univ good) t

/-- The same comparison holds after sampling a history that fixes the passing set.
The history type need not be finite. -/
theorem SampleableType.prEvent_uniformSample_subset_le_pi_bind {H : Type} [SampleableType I]
    (hist : ProbComp H) (good : H → Finset I) (t : ℕ)
    [SampleableType {s : Finset I // s.card = t}] :
    Pr{let h ← hist; let s ← $ᵗ {s : Finset I // s.card = t}}[s.val ⊆ good h] ≤
      Pr{let h ← hist; let xs ← $ᵗ (_root_.Fin t → I)}[∀ i, xs i ∈ good h] :=
  prEvent_bind_mono_of_support hist _ _ fun h _ =>
    SampleableType.prEvent_uniformSample_subset_le_pi (good h) t
