/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.CryptoFoundations.PRF.MultiKey
public import VCVio.CryptoFoundations.PRF.Perfect
public import VCVio.OracleComp.Constructions.SampleableType.Basic

/-!
# Independent instances of a PRF

`PRFScheme.multiKey` on a toy PRF on `Bool` with uniform keys: instance `i` evaluates under the
`i`-th key, the product keys are independent uniform keys, and the multi-instance advantage is
`prfAdvantage` of the product scheme. On the product domain `Fin 2 × Bool`, a function query is
one query to the candidate function and is not bounded by zero queries. The hybrid bound
also gives zero advantage for two independent uniform truth tables and a reader with
repeated queries. A reader on natural numbers uses two names in three calls.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PRFMultiKeyTest

/-- A toy PRF on `Bool`: the key is added to the input. -/
@[expose]
def xorPRF : PRFScheme Bool Bool Bool where
  keygen := $ᵗ Bool
  eval k d := k ^^ d

lemma xorPRF_uniformKey : xorPRF.UniformKey := rfl

example (ks : Fin 3 → Bool) (i : Fin 3) (d : Bool) :
    (xorPRF.multiKey (Fin 3)).eval ks (i, d) = (ks i ^^ d) := by
  simp [xorPRF]

example : (xorPRF.multiKey Bool).eval id (true, false) = true := rfl

example : (xorPRF.multiKey Bool).eval id (false, true) = true := rfl

/-- The keys of two instances are independent uniform keys. -/
example : 𝒟[(xorPRF.multiKey (Fin 2)).keygen] = ProbabilityTheory.uniformOn Set.univ :=
  PRFScheme.evalDist_multiKey_keygen_of_uniformKey _ _ xorPRF_uniformKey

example : 𝒟[(xorPRF.multiKey (Fin 2)).keygen] = Measure.pi fun _ => 𝒟[$ᵗ Bool] :=
  PRFScheme.evalDist_multiKey_keygen _ _

/-- The two-instance PRF advantage of a distinguisher. -/
noncomputable example (adversary : PRFScheme.PRFAdversary (Fin 2 × Bool) Bool) : ℝ≥0∞ :=
  (xorPRF.multiKey (Fin 2)).prfAdvantage adversary

/-- On the product domain, a function query makes at most one query to the candidate function. -/
example (i : Fin 2) (d : Bool) :
    IsQueryBoundP (PRFScheme.functionQuery (D := Fin 2 × Bool) (R := Bool) (i, d)) (·.isRight) 1 :=
  PRFScheme.isQueryBoundP_functionQuery (i, d)

/-- The budget is attained: a function query is not bounded by zero queries. -/
example (i : Fin 2) (d : Bool) :
    ¬ IsQueryBoundP (PRFScheme.functionQuery (D := Fin 2 × Bool) (R := Bool) (i, d))
      (·.isRight) 0 := by
  simp [PRFScheme.functionQuery]

/-- A family with no instances has no advantage. -/
example (prf : PRFScheme Bool Bool Bool)
    (A : PRFScheme.PRFAdversary (Fin 0 × Bool) Bool) :
    (prf.multiKey (Fin 0)).prfAdvantage A = 0 := by
  have h := prf.firstUse_advantage_le_sum A (PRFScheme.usesNames_card A)
  rw [prf.prfAdvantage_multiKey]
  exact le_antisymm (by simpa using h) bot_le

/-- A key is a whole Boolean truth table. One uniform key gives exactly the ideal law. -/
noncomputable def tables : PRFScheme (Bool → Bool) Bool Bool where
  keygen := $ᵗ (Bool → Bool)
  eval f := f

/-- Sampling a complete uniform table satisfies the single-key premise. -/
theorem tables_perfect (A : PRFScheme.PRFAdversary Bool Bool) :
    tables.prfAdvantage A = 0 := by
  apply tables.prfAdvantage_eq_zero_of_evalDistEq _ A
  change id <$> ($ᵗ (Bool → Bool) : ProbComp (Bool → Bool)) =ᵈ _
  rw [id_map]

/-- Read both instances, then repeat the first input. -/
def readBoth : OracleComp (PRFScheme.PRFOracleSpec (Fin 2 × Bool) Bool) Bool := do
  let a ← PRFScheme.functionQuery (R := Bool) (0, true)
  let b ← PRFScheme.functionQuery (R := Bool) (1, true)
  let c ← PRFScheme.functionQuery (R := Bool) (0, true)
  return (a == c && a == b)

example : (tables.multiKey (Fin 2)).prfAdvantage readBoth = 0 := by
  have h : readBoth.IsQueryBoundP (·.isRight) 3 := by
    simp [readBoth, PRFScheme.functionQuery]
  rw [tables.prfAdvantage_multiKey]
  apply le_antisymm _ bot_le
  simpa using tables.firstUse_advantage_le_mul readBoth (ε := 0) (PRFScheme.usesNames_card _) h
    (fun _ _ => (tables_perfect _).le)

/-- Read one instance out of a hundred. -/
def readOne : OracleComp (PRFScheme.PRFOracleSpec (Fin 100 × Bool) Bool) Bool :=
  PRFScheme.functionQuery (42, true)

/-- The loss for a finite family is the number of instances read, here one of a hundred. -/
example (prf : PRFScheme Bool Bool Bool) :
    (prf.multiKey (Fin 100)).prfAdvantage readOne ≤
      prf.prfAdvantage (prf.firstUseStep readOne 0) := by
  have h : PRFScheme.UsesNames readOne 1 := by
    simp [readOne, PRFScheme.functionQuery, PRFScheme.UsesNames, PRFScheme.recordName]
  rw [prf.prfAdvantage_multiKey]
  simpa using prf.firstUse_advantage_le_sum readOne h

/-- Pick the second name from the first reply, then return to the original name. -/
def adaptive : OracleComp (PRFScheme.PRFOracleSpec (ℕ × ℕ) Bool) Bool := do
  let a ← PRFScheme.functionQuery (R := Bool) (0, 10)
  let _ ← PRFScheme.functionQuery (R := Bool) ((if a then 7 else 8), 20)
  let b ← PRFScheme.functionQuery (R := Bool) (0, 10)
  return a == b

theorem adaptive_names : PRFScheme.UsesNames adaptive 2 := by
  simp [adaptive, PRFScheme.functionQuery, PRFScheme.UsesNames, PRFScheme.recordName]

example : ¬ PRFScheme.UsesNames adaptive 1 := by
  simp [adaptive, PRFScheme.functionQuery, PRFScheme.UsesNames, PRFScheme.recordName]

theorem adaptive_calls : adaptive.IsQueryBoundP (·.isRight) 3 := by
  simp [adaptive, PRFScheme.functionQuery]

example (prf : PRFScheme ℕ ℕ Bool) (j : ℕ) :
    (prf.firstUseStep adaptive j).IsQueryBoundP (·.isRight) 3 :=
  prf.firstUseStep_bound adaptive j adaptive_calls

example (prf : PRFScheme ℕ ℕ Bool) :
    prf.firstUseAdvantage adaptive ≤
      ∑ i : Fin 2, prf.prfAdvantage (prf.firstUseStep adaptive i) :=
  prf.firstUse_advantage_le_sum adaptive adaptive_names

example (prf : PRFScheme ℕ ℕ Bool) :
    prf.firstUseAdvantage
      (pure true : OracleComp (PRFScheme.PRFOracleSpec (ℕ × ℕ) Bool) Bool) = 0 := by
  have h : PRFScheme.UsesNames (N := ℕ) (D := ℕ) (R := Bool) (pure true) 0 := by
    simp [PRFScheme.UsesNames]
  exact le_antisymm (by simpa using prf.firstUse_advantage_le_sum _ h) bot_le

end PRFMultiKeyTest
