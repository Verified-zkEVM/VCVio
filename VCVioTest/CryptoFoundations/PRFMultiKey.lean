/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.CryptoFoundations.PRF.MultiKey
public import VCVio.CryptoFoundations.PRF.Perfect
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import VCVio.StateSeparating.Advantage.Measure
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Independent instances of a PRF

`PRFScheme.multiKey` on a toy PRF on `Bool` with uniform keys: instance `i` evaluates under the
`i`-th key, the product keys are independent uniform keys, and the multi-instance advantage is
`prfAdvantage` of the product scheme. On the product domain `Fin 2 × Bool`, a function query is
one query to the candidate function and is not bounded by zero queries. The hybrid bound
also gives zero advantage for two independent uniform truth tables and a reader with
repeated queries. A reader on natural numbers uses two names in three calls.

For a biased function and a reader of two names, the advantage and both terms of the hybrid bound
are computed exactly. The bound is attained, and no single term reaches the advantage.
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

/-! ## The definitions unfold in an importing file -/

section Biased

open PRFScheme

example (prf : PRFScheme ℕ ℕ Bool) (A : PRFAdversary (ℕ × ℕ) Bool) :
    prf.firstUseAdvantage A = prf.firstUseImpl.advantage ∅ prfIdealQueryImpl ∅ A := rfl

example (prf : PRFScheme ℕ ℕ Bool) :
    prf.firstUseReal (pure true : OracleComp (PRFOracleSpec (ℕ × ℕ) Bool) Bool) = pure true := by
  simp [firstUseReal]

/-! ## A loss that is attained -/

/-- Three of the four keys give the constant `true`, and one gives the constant `false`. -/
@[expose]
def biased : PRFScheme (Fin 4) ℕ Bool where
  keygen := $ᵗ (Fin 4)
  eval k _ := k != 0

/-- Read one input under each of two names, and accept if both answers are `true`. -/
@[expose]
def conj : OracleComp (PRFOracleSpec (ℕ × ℕ) Bool) Bool := do
  let a ← functionQuery (R := Bool) (0, 5)
  let b ← functionQuery (R := Bool) (1, 5)
  return a && b

/-- The probability of a test on a uniform sample, by counting. -/
private theorem prEvent_uniform {α : Type} [SampleableType α] [Fintype α] {f : α → Bool}
    (k n : ℕ) (hn : n ≠ 0)
    (h : (Finset.univ.filter (f · = true)).card * n = k * Fintype.card α) :
    Pr{let x ← f <$> ($ᵗ α)}[x = true] = k / n := by
  have : Nonempty α := SampleableType.nonempty α
  rw [prEvent_map, SampleableType.prEvent_uniformSample,
    ENNReal.div_eq_div_iff (by simpa using hn) (by simp) (by simp) (by simp)]
  exact_mod_cast (by linarith)

/-- Tests of probability `(b + d) / n` and `b / n` are at distance `d / n`. -/
private theorem boolDist_uniform {α β : Type} [SampleableType α] [SampleableType β]
    [Fintype α] [Fintype β] {f : α → Bool} {g : β → Bool} (b d n : ℕ) (hn : n ≠ 0)
    (hf : (Finset.univ.filter (f · = true)).card * n = (b + d) * Fintype.card α)
    (hg : (Finset.univ.filter (g · = true)).card * n = b * Fintype.card β) :
    𝒟[f <$> ($ᵗ α)].boolDist 𝒟[g <$> ($ᵗ β)] = d / n := by
  have : (b / n : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simpa using hn)
  rw [boolDist_evalDist_eq_absDiff, prEvent_uniform _ n hn hf, prEvent_uniform _ n hn hg,
    ENNReal.absDiff, Nat.cast_add, ENNReal.add_div, ENNReal.add_sub_cancel_left this,
    tsub_eq_zero_of_le le_self_add, add_zero]

/-- Both keys are good with probability `9/16`, and two coins agree on `true` with `1/4`. -/
theorem conj_advantage : biased.firstUseAdvantage conj = 5 / 16 := by
  have real : biased.firstUseReal conj =
      (fun k => k.1 != 0 && k.2 != 0) <$> ($ᵗ (Fin 4 × Fin 4)) := by
    simp [firstUseReal, conj, biased, QueryImpl.Stateful.run, functionQuery,
      SampleableType.uniformSample_prod_eq_bind, map_eq_bind_pure_comp]
  have ideal : prfIdealExperiment conj = (fun k => k.1 && k.2) <$> ($ᵗ (Bool × Bool)) := by
    simp [prfIdealExperiment, prfIdealQueryImpl, conj, functionQuery,
      SampleableType.uniformSample_prod_eq_bind, map_eq_bind_pure_comp]
  rw [firstUseAdvantage, real, ideal]
  exact boolDist_uniform 4 5 16 (by decide) (by decide) (by decide)

/-- The first reduction forwards the first name and draws a key for the second. -/
theorem conj_step_zero : biased.firstUseStep conj 0 = (do
    let a ← functionQuery (R := Bool) 5
    let k ← liftM ($ᵗ (Fin 4))
    return a && k != 0 : OracleComp (PRFOracleSpec ℕ Bool) Bool) := by
  simp [firstUseStep, conj, biased, QueryImpl.Stateful.run, QueryImpl.Stateful.shiftLeft,
    functionQuery, map_eq_bind_pure_comp]

/-- The second reduction answers the first name with a coin and forwards the second. -/
theorem conj_step_one : biased.firstUseStep conj 1 = (do
    let a ← liftM ($ᵗ Bool)
    let b ← functionQuery (R := Bool) 5
    return a && b : OracleComp (PRFOracleSpec ℕ Bool) Bool) := by
  simp [firstUseStep, conj, biased, QueryImpl.Stateful.run, QueryImpl.Stateful.shiftLeft,
    functionQuery, map_eq_bind_pure_comp]

private theorem real_private {α : Type} (k : Fin 4) (p : ProbComp α) :
    simulateQ (biased.prfRealQueryImpl k) (liftM p : OracleComp (PRFOracleSpec ℕ Bool) α) = p :=
  biased.simulateQ_prfRealQueryImpl_liftComp k p

private theorem ideal_private {α : Type} (p : ProbComp α) :
    simulateQ prfIdealQueryImpl (liftM p : OracleComp (PRFOracleSpec ℕ Bool) α) = liftM p :=
  simulateQ_prfIdealQueryImpl_liftComp p

theorem conj_step_zero_advantage :
    biased.prfAdvantage (biased.firstUseStep conj 0) = 3 / 16 := by
  have real : biased.prfRealExperiment (biased.firstUseStep conj 0) =
      (fun k => k.1 != 0 && k.2 != 0) <$> ($ᵗ (Fin 4 × Fin 4)) := by
    rw [conj_step_zero]
    simp [prfRealExperiment, real_private, SampleableType.uniformSample_prod_eq_bind,
      map_eq_bind_pure_comp]
    simp [biased]
  have ideal : prfIdealExperiment (biased.firstUseStep conj 0) =
      (fun k => k.1 && k.2 != 0) <$> ($ᵗ (Bool × Fin 4)) := by
    rw [conj_step_zero]
    simp [prfIdealExperiment, ideal_private, SampleableType.uniformSample_prod_eq_bind,
      map_eq_bind_pure_comp]
  rw [prfAdvantage, real, ideal]
  exact boolDist_uniform 6 3 16 (by decide) (by decide) (by decide)

theorem conj_step_one_advantage :
    biased.prfAdvantage (biased.firstUseStep conj 1) = 2 / 16 := by
  have real : biased.prfRealExperiment (biased.firstUseStep conj 1) =
      (fun k => k.2 && k.1 != 0) <$> ($ᵗ (Fin 4 × Bool)) := by
    rw [conj_step_one]
    simp [prfRealExperiment, real_private, SampleableType.uniformSample_prod_eq_bind,
      map_eq_bind_pure_comp]
    simp [biased]
  have ideal : prfIdealExperiment (biased.firstUseStep conj 1) =
      (fun k => k.1 && k.2) <$> ($ᵗ (Bool × Bool)) := by
    rw [conj_step_one]
    simp [prfIdealExperiment, ideal_private, SampleableType.uniformSample_prod_eq_bind,
      map_eq_bind_pure_comp]
  rw [prfAdvantage, real, ideal]
  exact boolDist_uniform 4 2 16 (by decide) (by decide) (by decide)

theorem conj_names : UsesNames conj 2 := by
  simp [conj, functionQuery, UsesNames, recordName]

/-- The sum over the names used is attained. -/
example : biased.firstUseAdvantage conj =
    ∑ i : Fin 2, biased.prfAdvantage (biased.firstUseStep conj i) := by
  rw [Fin.sum_univ_two, conj_advantage]
  change _ = biased.prfAdvantage (biased.firstUseStep conj 0) +
    biased.prfAdvantage (biased.firstUseStep conj 1)
  rw [conj_step_zero_advantage, conj_step_one_advantage, ENNReal.div_add_div_same]
  norm_num

/-- Bounding each reduction by `ε = 3/16` gives `3/8`. The factor two is needed, because the
advantage exceeds `ε`. -/
example : biased.firstUseAdvantage conj ≤ 2 * (3 / 16) ∧ 2 * (3 / 16) < (1 : ℝ≥0∞) ∧
    3 / 16 < biased.firstUseAdvantage conj := by
  refine ⟨?_, ?_, ?_⟩
  · refine biased.firstUse_advantage_le_mul conj (q := 2) conj_names
      (by simp [conj, functionQuery]) fun i _ => ?_
    fin_cases i
    · exact conj_step_zero_advantage.le
    · refine conj_step_one_advantage.trans_le ?_
      gcongr
      norm_num
  · rw [← mul_div_assoc, ENNReal.div_lt_iff (by simp) (by simp)]
    norm_num
  · rw [conj_advantage]
    exact ENNReal.div_lt_div_right (by simp) (by simp) (by norm_num)

end Biased

end PRFMultiKeyTest
