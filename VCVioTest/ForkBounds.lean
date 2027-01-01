/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import VCVio.CryptoFoundations.ReplayFork
public import VCVio.CryptoFoundations.SeededFork

/-!
# External canaries for the forking bounds

These examples deliberately live outside the defining modules. They lock the public hypotheses and
result shapes of the seeded and replay forking bounds, so changes to either cannot silently make
them unusable by downstream crypto proofs.
-/

public section

open MeasureTheory OracleSpec ENNReal Finset

namespace VCVioTest.ForkBounds

section seedUpdates

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec ι} (seed : spec.QuerySeed)
    (i : ι) (u v : spec.Range i)

example : (seed.prependValues [u, v]).pop i = some (u, seed.prependValues [v]) := by
  simp

example (us : List (spec.Range i)) :
    (seed.prependValues (u :: us)).pop i ≠ none := by
  grind

example (us : List (spec.Range i)) (h : seed i = u :: us) :
    seed.pop i = some (u, seed.update i us) := by
  grind

end seedUpdates

section supplies

open OracleComp

example : seededOracle.seedPositions (fun _ => 2) [true, false, true] =
    [true, true, false, false, true, true] := rfl

private abbrev coin : OracleComp (Unit →ₒ Bool) Bool :=
  liftM ((Unit →ₒ Bool).query ())

example : (simulateQ (Unit →ₒ Bool).seededOracle coin).run' (fun _ => []) = coin := by
  rw [seededOracle.run'_simulateQ_seededOracle]
  rfl

example : (simulateQ (Unit →ₒ Bool).seededOracle (Prod.mk <$> coin <*> coin)).run'
    (fun _ => [true]) = Prod.mk true <$> coin := by
  rw [seededOracle.run'_simulateQ_seededOracle]
  rfl

example : (simulateQ (Unit →ₒ Bool).seededOracle (Prod.mk <$> coin <*> coin)).run'
    (fun _ => [false, true]) = pure (false, true) := by
  rw [seededOracle.run'_simulateQ_seededOracle]
  rfl

end supplies

section seeded

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec ι} {α : Type}
  [OracleSpec.UniformAnswerMeasure spec]

/-- The seeded forking bound remains directly consumable from another module. -/
example (main : OracleComp spec α) (qb : ι → ℕ) (js : List ι) (i : ι)
    (cf : α → Option (Fin (qb i + 1)))
    [∀ j, SampleableType (spec.Range j)] [∀ j, DecidableEq (spec.Range j)]
    [unifSpec ⊂ₒ spec] [unifSpec ˡ⊂ₒ spec] [Fintype (spec.Range i)] :
    ((∑ s, Pr{let x ← main}[cf x = some s]) ^ 2 / ((qb i + 1 : ℕ) : ℝ≥0∞)
        - (∑ s, Pr{let x ← main}[cf x = some s]) /
            ((Fintype.card (spec.Range i) : ℕ) : ℝ≥0∞)) ≤
      Pr{let r ← OracleComp.seededFork main qb js i cf}[r.isSome] :=
  OracleComp.le_prEvent_isSome_seededFork_sq main qb js i cf

end seeded

section observations

variable {ι : Type} {spec : OracleSpec ι} {α : Type} (main : OracleComp spec α)

example [∀ t, DecidableEq (spec.Range t)] (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1))) (r : Fin (qb i + 1) × PFunctor.FreeM.Path.Forked main)
    (h : ¬r.2.Diverges) : ¬(OracleComp.classifyFork main qb i cf r).isSome := by
  simp [h]

example [AnswerMeasure spec] (p : α → Prop) (n : ℕ) :
    Pr{let x ← main}[p x] ^ 2 + n ≠ (⊤ : ℝ≥0∞) := by
  finiteness

end observations

section replay

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec ι} {α : Type}
  [OracleSpec.UniformAnswerMeasure spec]

/-- The replay forking bound retains its reachability premise and success-event shape. -/
example [∀ t, DecidableEq (spec.Range t)]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι) [Fintype (spec.Range i)]
    (cf : α → Option (Fin (qb i + 1)))
    (hreach : OracleComp.PathCfReachable main qb i cf) :
    (let acc : ℝ≥0∞ := ∑ s, Pr{let x ← main}[cf x = some s]
     let h : ℝ≥0∞ := Fintype.card (spec.Range i)
     let q := qb i + 1
     acc * (acc / q - h⁻¹)) ≤
      Pr{let r ← OracleComp.contextFork main qb i cf}[r.isSome] :=
  OracleComp.le_prEvent_isSome_contextFork main qb i cf hreach

end replay

section replayUniformAt

/-- Answer measures on `Bool →ₒ Bool`: query `true` is a fair coin and query `false` always
answers `true`. -/
@[reducible]
noncomputable def coinOrTrue : AnswerMeasure (Bool →ₒ Bool) :=
  @PFunctor.AnswerMeasure.mk (Bool →ₒ Bool).toPFunctor (fun _ ↦ ⊤)
    (fun
      | true => @ProbabilityTheory.uniformOn Bool ⊤ Set.univ
      | false => @Measure.dirac Bool ⊤ true)
    (fun
      | true => inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.uniformOn Set.univ))
      | false => inferInstanceAs (IsProbabilityMeasure (Measure.dirac true)))

attribute [local instance] coinOrTrue

local instance : AnswerMeasure.IsUniformAt (Bool →ₒ Bool) true := ⟨rfl⟩

/-- The answer measure of query `false` is not uniform. -/
example : ¬ AnswerMeasure.IsUniformAt (Bool →ₒ Bool) false := fun h => by
  have h' := congrArg (· {false}) h.toMeasure_eq_uniformOn
  change Measure.dirac true {false} = ProbabilityTheory.uniformOn Set.univ {false} at h'
  rw [ProbabilityTheory.uniformOn_univ] at h'
  simp at h'
  exact ENNReal.inv_ne_zero.2 (by simp) h'.symm

/-- The replay forking bound at the uniform query of a specification whose answer measure is
not uniform at every query. -/
example {α : Type} (main : OracleComp (Bool →ₒ Bool) α) (qb : Bool → ℕ)
    (cf : α → Option (Fin (qb true + 1)))
    (hreach : OracleComp.PathCfReachable main qb true cf) :
    (let acc : ℝ≥0∞ := ∑ s, Pr{let x ← main}[cf x = some s]
     let h : ℝ≥0∞ := Fintype.card Bool
     let q := qb true + 1
     acc * (acc / q - h⁻¹)) ≤
      Pr{let r ← OracleComp.contextFork main qb true cf}[r.isSome] :=
  OracleComp.le_prEvent_isSome_contextFork main qb true cf hreach

end replayUniformAt

section biased

local instance : MeasurableSpace Bool := ⊤
local instance : MeasurableSingletonClass Bool := ⟨fun _ => trivial⟩

/-- The target query itself is biased, with maximum point mass three quarters. -/
private noncomputable def biased : Measure Bool :=
  (3 / 4 : ℝ≥0∞) • Measure.dirac true + (1 / 4 : ℝ≥0∞) • Measure.dirac false

private theorem biased_prob : IsProbabilityMeasure biased := by
  constructor
  suffices (3 : ℝ≥0∞) / 4 + 1 / 4 = 1 from by simpa [biased] using this
  rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
    ENNReal.div_self (by norm_num) (by finiteness)]

@[reducible, local instance] noncomputable def biasedAnswer : AnswerMeasure (Unit →ₒ Bool) :=
  @PFunctor.AnswerMeasure.mk (Unit →ₒ Bool).toPFunctor (fun _ => ⊤)
    (fun _ => biased) (fun _ => biased_prob)

example {α : Type} (main : OracleComp (Unit →ₒ Bool) α) (qb : Unit → ℕ)
    (cf : α → Option (Fin (qb () + 1)))
    (hreach : OracleComp.PathCfReachable main qb () cf) :
    ∑ s, Pr{let x ← main}[cf x = some s] ^ 2 ≤
      Pr{let r ← OracleComp.contextFork main qb () cf}[r.isSome] +
        3 / 4 * ∑ s, Pr{let x ← main}[cf x = some s] := by
  apply OracleComp.sum_sq_prEvent_le_contextFork main qb () _ cf hreach
  intro b
  change biased {b} ≤ _
  have h : (1 : ℝ≥0∞) / 4 ≤ 3 / 4 := by gcongr; norm_num
  cases b <;> simp_all [biased]

/-- Two independent answers to an always selected request match with probability
five eighths. The maximum point mass alone gives three quarters. -/
example : Pr{let r ← (OracleComp.contextForkViewCollision
    (liftM ((Unit →ₒ Bool).query ()) : OracleComp (Unit →ₒ Bool) Bool)
    (fun _ => 0) () (fun _ => some 0) 0)}[r = some 0] = 5 / 8 := by
  refine (OracleComp.prEvent_contextForkViewCollision_eq_replyAgreement
    (liftM ((Unit →ₒ Bool).query ()) : OracleComp (Unit →ₒ Bool) Bool)
    (fun _ => 0) () (fun _ => some 0) (by rintro path s h; cases h; rfl) 0).trans ?_
  unfold PFunctor.FreeM.replyAgreement
  change (∫⁻ b, biased {b} * (1 : ℝ≥0∞) ^ 2 ∂biased) = _
  suffices (3 / 4 : ℝ≥0∞) * (3 / 4) + 1 / 4 * (1 / 4) = 5 / 8 by
    simpa [biased, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac] using this
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div]

/-- Selecting the first call of a program that returns immediately rejects the fork. -/
example : OracleComp.contextFork (pure true : OracleComp (Unit →ₒ Bool) Bool)
    (fun _ => 0) () (fun _ => some 0) = pure none := by
  rw [OracleComp.contextFork_eq_forkBy]
  rfl

end biased

end VCVioTest.ForkBounds
