/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.CommitmentScheme.Hiding.Independent

/-!
# A four-salt test for commitment hiding

A client reads the value at salt zero before receiving its challenge. The real game
agrees with that value when the hidden salt is zero. An independent challenge agrees
with probability one half for every salt. Enumerate all four salts, sixteen Boolean
tables and two spare bits, using the same sample space in both experiments.
-/

public section

namespace SaltExample

open HidingAdversary OracleComp OracleSpec Finset
open scoped ENNReal

/-- Read one table entry, then compare the challenge to it. -/
@[expose] def reader : HidingAdversary Unit (Fin 4) Bool Bool 1 where
  choose := do
    let b ← (CMOracle Unit (Fin 4) Bool).query ((), 0)
    pure ((), b)
  distinguish b c := pure (b == c)
  totalBound := by
    intro s
    simp only [bind_assoc, pure_bind, isTotalQueryBound_query_bind_iff]
    exact ⟨by decide, fun _ => ⟨by decide, fun _ => by trivial⟩⟩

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

-- Use the same finite-table sampler as the general hiding theorem.
attribute [local instance 2000] instSampleableTypePiFintype in
/-- The real and independent outputs are within one quarter in total variation. -/
theorem distance :
    measureETVDist (($ᵗ Fin 4) >>= fun s => reader.real s <$> ($ᵗ World Unit (Fin 4) Bool))
      (reader.ideal <$> ($ᵗ World Unit (Fin 4) Bool)) ≤ (1 : ℝ≥0∞) / 4 := by
  simpa only [Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat] using reader.mixed_distance_le_budget

end SaltExample
