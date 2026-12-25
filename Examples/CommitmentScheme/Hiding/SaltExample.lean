/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.CommitmentScheme.Hiding.Independent

/-!
# A four-salt test for commitment hiding

A client reads the same key before and after receiving its challenge. The real game
agrees with that value when the hidden salt is zero. An independent challenge agrees
with probability one half for every salt. Enumerate all four salts, sixteen Boolean
tables and two spare bits, using the same sample space in both experiments.
-/

public section

namespace SaltExample

open HidingAdversary OracleComp OracleSpec Finset
open scoped ENNReal

/-- Check that both reads at salt zero agree with the challenge. -/
@[expose] def reader : HidingAdversary Unit (Fin 4) Bool Bool 2 where
  choose := do
    let b ← (CMOracle Unit (Fin 4) Bool).query ((), 0)
    pure ((), b)
  distinguish b c := do
    let b' ← (CMOracle Unit (Fin 4) Bool).query ((), 0)
    pure (b == c && b' == c)
  totalBound := by
    intro s
    simp only [bind_assoc, pure_bind, isTotalQueryBound_query_bind_iff]
    exact ⟨by decide, fun _ => ⟨by decide, fun _ => ⟨by decide, fun _ => by trivial⟩⟩⟩

-- Use the same finite-table sampler as the general hiding theorem.
attribute [local instance 2000] instSampleableTypePiFintype

/-- Eighty of 128 equally likely inputs give equality in the real game. -/
theorem real_accepts :
    Pr{let w ← $ᵗ (Fin 4 × World Unit (Fin 4) Bool)}[reader.real w.1 w.2 = true] =
      (5 : ℝ≥0∞) / 8 := by
  rw [SampleableType.prEvent_uniformSample]
  have h : (univ.filter (fun w : Fin 4 × World Unit (Fin 4) Bool =>
      reader.real w.1 w.2 = true)).card = 80 := by decide +kernel
  rw [h, show Fintype.card (Fin 4 × World Unit (Fin 4) Bool) = 128 by decide +kernel]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num

/-- Exactly half of the inputs give equality in the independent experiment. -/
theorem ideal_accepts :
    Pr{let w ← $ᵗ (Fin 4 × World Unit (Fin 4) Bool)}[reader.ideal w.2 = true] =
      (1 : ℝ≥0∞) / 2 := by
  rw [SampleableType.prEvent_uniformSample]
  have h : (univ.filter (fun w : Fin 4 × World Unit (Fin 4) Bool =>
      reader.ideal w.2 = true)).card = 64 := by decide +kernel
  rw [h, show Fintype.card (Fin 4 × World Unit (Fin 4) Bool) = 128 by decide +kernel]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num

/-- A client reading salt zero sees a match in five eighths of the real runs. -/
theorem cached_real :
    Pr{let b ← hidingMixedReal reader}[b = true] = (5 : ℝ≥0∞) / 8 := by
  have h := real_accepts
  rw [SampleableType.uniformSample_prod_eq_bind] at h
  rw [prEvent_eq_evalDist_singleton, ← reader.mixed_real_eq_cached, ← prEvent_eq_evalDist_singleton]
  refine Eq.trans ?_ h
  simp only [← bind_pure_comp, bind_assoc, pure_bind]

/-- For the same client a fresh independent challenge matches in half the runs. -/
theorem cached_independent :
    Pr{let b ← reader.independent}[b = true] = (1 : ℝ≥0∞) / 2 := by
  have h := ideal_accepts
  rw [SampleableType.uniformSample_prod_eq_bind] at h
  rw [prEvent_eq_evalDist_singleton, ← reader.ideal_eq_independent]
  rw [← OracleComp.evalDist_bind_const ($ᵗ Fin 4), ← prEvent_eq_evalDist_singleton]
  refine Eq.trans ?_ h
  simp only [← bind_pure_comp, bind_assoc, pure_bind]

/-- Charging the two reads separately gives one half. -/
theorem budget :
    measureETVDist (hidingMixedReal reader) reader.independent ≤ (2 : ℝ≥0∞) / 4 := by
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using hiding_bound_independent reader

/-- The two reads touch just one salt, so the marking bound gives one quarter. -/
theorem distance :
    measureETVDist (hidingMixedReal reader) reader.independent ≤ (1 : ℝ≥0∞) / 4 := by
  let _ := Fintype.ofFinite Bool
  have honce : ∀ w, (reader.touched w).card = 1 := by
    intro w
    simp [touched, client, reader, runLog_bind]
  have h := reader.cached_distance_le_marks
  rw [SpotCheck.marks] at h
  have htotal := tsum_prEvent_eq_one ($ᵗ World Unit (Fin 4) Bool)
  rw [tsum_fintype] at htotal
  simpa only [honce, Nat.choose_one_right, Nat.cast_one, one_mul, htotal, Fintype.card_fin,
    Nat.cast_ofNat] using h

end SaltExample
