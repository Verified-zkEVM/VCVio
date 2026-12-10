/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.Schemes.SynchronizedPS.Security
import all VCVio.Schemes.SynchronizedPS.Reductions
public import Mathlib.Algebra.Field.ZMod

/-! # Synchronized PS regression checks over the field of order 101

Multiplication is the pairing and both generators are one. The tests check:
- honest aggregation, and the verifier on the empty list, on mixed periods, and with a co-signer
  placed before the honest key, with and without its share;
- that two signatures in one period interpolate a fresh valid aggregate, and that the experiment
  itself rejects the attacker for its repeated period;
- the weighted gap, the forgetful map, and the x-, y- and hash reductions on fixed adversaries,
  the y-reduction also where its denominator is nonzero;
- the bound, with natural-number periods.
-/

public section

open OracleComp OracleSpec GroupModel.Interaction GroupModel.LinearFunctional
open SynchronizedPS
open scoped ENNReal

namespace SynchronizedPSAGMTest

/-- Primality of the concrete scalar field. -/
local instance prime101 : Fact (Nat.Prime 101) := ⟨by decide⟩
/-- Uniform scalar sampling without eager initialization of a field enumeration. -/
local instance sampleField : SampleableType (ZMod 101) :=
  inferInstanceAs (SampleableType (Fin 101))

/-- Honest two-signer aggregation is perfectly correct with a shared period hash cache. -/
theorem two_signers_correct :
    (ProbCompRuntime.rom (ℕ →ₒ ZMod 101)).evalDist (do
      let a := scheme (Period := ℕ) (LinearMap.mul (ZMod 101) (ZMod 101)) 1
      let sigs ← ([((3, 5), 7), ((11, 13), 17)] : List ((ZMod 101 × ZMod 101) × ZMod 101)).mapM
        fun p => a.sign (publicKeyOf 1 p.1) p.1 (23, p.2)
      let σ ← a.aggregate sigs
      a.aggregateVerify [((3, 5), (23, 7)), ((11, 13), (23, 17))] σ) {true} = 1 := by
  simpa [publicKeyOf] using aggregate_correctness
    (LinearMap.mul (ZMod 101) (ZMod 101)) 1 (23 : ℕ) [((3, 5), 7), ((11, 13), 17)]

/-- A target-period log with two distinct signed messages loses even when the forged message
is fresh and the aggregate verification bit is true. -/
theorem duplicate_period_rejected :
    AggregateSignatureAlg.Synchronized.winningEvent (23, (2 : ZMod 101))
      ([⟨(23, 0), 19⟩, ⟨(23, 1), 31⟩] : QueryLog ((ℕ × ZMod 101) →ₒ ZMod 101)) true = false := by
  apply AggregateSignatureAlg.Synchronized.winningEvent_eq_false_of_not_onePerPeriod
  simp [AggregateSignatureAlg.Synchronized.OnePerPeriod]

private theorem query_fixed (H : ℕ → ZMod 101) (t : ℕ) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn H))
      (liftM ((ℕ →ₒ ZMod 101).query t) : OracleComp (unifSpec + (ℕ →ₒ ZMod 101)) (ZMod 101)) =
      (pure (H t) : ProbComp (ZMod 101)) := by
  have hId (a : ZMod 101) : (liftM (m := Id) (a : Id (ZMod 101)) :
      ProbComp (ZMod 101)) = pure a := rfl
  simp [unifFwdAnswerImpl, QueryImpl.simulateQ_add_liftM_query_right, hId]

/-- Two signatures in period 23, on messages 0 and 1, interpolate a valid aggregate on the fresh
message 2: the actual aggregate verifier accepts it under every key and period hash. -/
theorem interpolated_aggregate_verifies (x y : ZMod 101) (H : ℕ → ZMod 101) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn H))
      ((scheme (Period := ℕ) (LinearMap.mul (ZMod 101) (ZMod 101)) 1).aggregateVerify
        ([] ++ (publicKeyOf 1 (x, y), (23, 2)) :: [])
        (2 * ((x + y * 1) * H 23) - (x + y * 0) * H 23)) = pure true := by
  have h := aggregateVerify_certified (LinearMap.mul (ZMod 101) (ZMod 101)) (1 : ZMod 101) x y
    ((23 : ℕ), (2 : ZMod 101)) [] [] (2 * ((x + y * 1) * H 23) - (x + y * 0) * H 23)
  simp only [List.map_nil] at h
  rw [h]
  simp only [simulateQ_bind, query_fixed, pure_bind, simulateQ_pure, offset, List.nil_append,
    List.map_nil, List.sum_nil, LinearMap.mul_apply', smul_eq_mul, mul_one]
  congr 1
  simp only [decide_eq_true_iff]
  ring

/-- An ordinary attacker interpolates a fresh message from two same-period signatures. -/
@[expose] def repeatedPeriodAdversary : AggregateSignatureAlg.Synchronized.UnforgeableAdversary
    (scheme (Period := ℕ) (LinearMap.mul (ZMod 101) (ZMod 101)) 1) where
  main _ := do
    let σ₀ : ZMod 101 ← (AGM.rawSpec (ZMod 101) ℕ (ZMod 101)).query (.inr (23, 0))
    let σ₁ : ZMod 101 ← (AGM.rawSpec (ZMod 101) ℕ (ZMod 101)).query (.inr (23, 1))
    return ((23, 2), ([], []), 2 * σ₁ - σ₀)

/-- The experiment itself never accepts the interpolating attacker: its message is fresh and its
aggregate verifies (`interpolated_aggregate_verifies`), but period 23 was signed twice. -/
theorem repeatedPeriod_experiment_loses (H : ℕ → ZMod 101) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn H))
      (AggregateSignatureAlg.Synchronized.unforgeableExperiment (publicKeyOf 1)
        repeatedPeriodAdversary) =
      (do let _ ← ($ᵗ (ZMod 101) : ProbComp _); let _ ← ($ᵗ (ZMod 101) : ProbComp _)
          return false) := by
  rw [AGM.unforgeableExperiment_fixedTable]
  have hs : ∀ (f : ℕ × ZMod 101 → ZMod 101) (m : ℕ × ZMod 101) (tr : List (ℕ ⊕ (ℕ × ZMod 101))),
      (weightedFixedOracle H f (.inr m)).run tr = (pure (f m, tr ++ [.inr m]) : ProbComp _) :=
    fun _ _ _ => rfl
  simp [repeatedPeriodAdversary, weightedFixedRun, StateT.run_bind, hs,
    AggregateSignatureAlg.Synchronized.OnePerPeriod, weightedSignedMessages]

/-- A co-signer placed before the honest key, with secret key `(3, 5)` on message 7 of the same
period, contributes `(3 + 5 · 7) • H(23)`: with its share the aggregate verifies, and without it
the verifier rejects. -/
theorem coSigner_before_honest (x y : ZMod 101) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn fun _ : ℕ => (1 : ZMod 101)))
      ((scheme (Period := ℕ) (LinearMap.mul (ZMod 101) (ZMod 101)) 1).aggregateVerify
        ([(publicKeyOf 1 (3, 5), (23, 7))] ++ (publicKeyOf 1 (x, y), (23, 4)) :: [])
        ((x + y * 4) + (3 + 5 * 7))) = pure true ∧
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn fun _ : ℕ => (1 : ZMod 101)))
      ((scheme (Period := ℕ) (LinearMap.mul (ZMod 101) (ZMod 101)) 1).aggregateVerify
        ([(publicKeyOf 1 (3, 5), (23, 7))] ++ (publicKeyOf 1 (x, y), (23, 4)) :: [])
        (x + y * 4)) = pure false := by
  have h := fun σ => aggregateVerify_certified (LinearMap.mul (ZMod 101) (ZMod 101))
    (1 : ZMod 101) x y ((23 : ℕ), (4 : ZMod 101)) [((3, 5), 7)] [] σ
  simp only [List.map_cons, List.map_nil] at h
  constructor
  · erw [h]
    simp only [simulateQ_bind, query_fixed, pure_bind, simulateQ_pure, offset, List.cons_append,
      List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      LinearMap.mul_apply', smul_eq_mul, mul_one, one_mul, add_zero]
    rfl
  · erw [h]
    simp only [simulateQ_bind, query_fixed, pure_bind, simulateQ_pure, offset, List.cons_append,
      List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      LinearMap.mul_apply', smul_eq_mul, mul_one, one_mul, add_zero]
    congr 1
    simp only [decide_eq_false_iff_not]
    intro heq
    have : (3 : ZMod 101) + 5 * 7 = 0 := by linear_combination heq
    exact absurd this (by decide)

/-- The empty aggregate verifies exactly when its pairing is zero, and a list with two periods is
rejected before any hash is read. -/
theorem aggregateVerify_edges (x y : ZMod 101) :
    (scheme (Period := ℕ) (LinearMap.mul (ZMod 101) (ZMod 101)) 1).aggregateVerify [] 0 =
      pure true ∧
    (scheme (Period := ℕ) (LinearMap.mul (ZMod 101) (ZMod 101)) 1).aggregateVerify
      [(publicKeyOf 1 (x, y), (23, 0)), (publicKeyOf 1 (x, y), (24, 0))] 0 = pure false := by
  simp [scheme]

/-- The two gap coordinates separate a fresh target from one same-period signing occurrence,
including the branch where the signature coefficient is exactly one. -/
theorem weighted_gap_branch :
    AGM.verificationGap false ([0, 1] : List (ZMod 101)) [.inr (23, 3)] (23, 7) 23 = 0 ∧
      AGM.verificationGap true ([0, 1] : List (ZMod 101)) [.inr (23, 3)] (23, 7) 23 = 4 := by
  decide

/-- An algebraic fixture returns the first generator on message zero without making queries. -/
@[expose] def generatorForgery :
    AlgebraicAdversary (ZMod 101) ℕ (ZMod 101) (ZMod 101)
      (LinearMap.mul (ZMod 101) (ZMod 101)) 1 1 where
  main input := pure (Explained.ofVectors input.groups ((23, 0), ([], [])) (fun s => match s with
    | false => [fun i => if i.val = 0 then 1 else 0]
    | true => []))
  algebraic _ := Explained.valid_ofVectors _ _ _

/-- The fixture's certified explanation erases to exactly its advertised aggregate forgery. -/
theorem generatorForgery_forget (pk : ZMod 101 × ZMod 101) :
    generatorForgery.toUnforgeableAdversary.main pk = pure ((23, 0), ([], []), 1) := by
  simp [AlgebraicAdversary.toUnforgeableAdversary, generatorForgery,
    Explained.ofVectors, AGM.forgery, AGM.initialInput, sourceInputs, evaluate]

/-- With no signing queries the x-reduction returns the inverse of its one lazily sampled
period exponent, whatever the challenge. Its other uniform sample is the independent second
secret key. -/
theorem xReduction_generator (X Y : ZMod 101) :
    xReduction generatorForgery 1 X 1 Y = (do
      let _y ← ($ᵗ (ZMod 101) : ProbComp _)
      let ρ ← $ᵗ (ZMod 101)
      return 1 / ρ) := by
  simp [xReduction, reductionRun, generatorForgery, indexedWeightedExtractionProgram,
    Explained.ofVectors, AGM.initialInput, sourceInputs, coefficients, evaluate,
    terms, weightedQuery, offset, QueryImpl.simulateQ_add_liftM_right]

/-- With message scalar zero the y-reduction's denominator `ρ · m - D'` vanishes, so on the
generator fixture it returns zero whatever the challenge. The x-reduction handles this branch. -/
theorem yReduction_generator :
    yReduction generatorForgery 1 7 1 7 = (do
      let _x ← ($ᵗ (ZMod 101) : ProbComp _)
      let _ρ ← $ᵗ (ZMod 101)
      return 0) := by
  simp [yReduction, reductionRun, generatorForgery, indexedWeightedExtractionProgram,
    Explained.ofVectors, AGM.initialInput, sourceInputs, coefficients, evaluate,
    terms, weightedQuery, offset, QueryImpl.simulateQ_add_liftM_right]

/-- The explicit run with target-period exponent 71 extracts challenge 37. -/
theorem xReduction_explicit_run :
    (37 : ZMod 101) ∈ support (xReduction generatorForgery 1 37 1 37) := by
  simp only [xReduction_generator, support_bind, Set.mem_iUnion, support_pure,
    Set.mem_singleton_iff]
  refine ⟨0, by simp, 71, by simp, ?_⟩
  symm
  exact (div_eq_iff (by decide : (71 : ZMod 101) ≠ 0)).2 (by decide)

/-- The generator fixture on message scalar one. -/
@[expose] def generatorForgeryOne :
    AlgebraicAdversary (ZMod 101) ℕ (ZMod 101) (ZMod 101)
      (LinearMap.mul (ZMod 101) (ZMod 101)) 1 1 where
  main input := pure (Explained.ofVectors input.groups ((23, 1), ([], [])) (fun s => match s with
    | false => [fun i => if i.val = 0 then 1 else 0]
    | true => []))
  algebraic _ := Explained.valid_ofVectors _ _ _

/-- With message scalar one the y-reduction's denominator `ρ · m - D'` is the target-period
exponent `ρ`, so on this fixture it returns `(1 - x ρ) / ρ` whatever the challenge. -/
theorem yReduction_generatorOne :
    yReduction generatorForgeryOne 1 7 1 7 = (do
      let x ← ($ᵗ (ZMod 101) : ProbComp _)
      let ρ ← $ᵗ (ZMod 101)
      return (1 - x * ρ) / ρ) := by
  simp [yReduction, reductionRun, generatorForgeryOne, indexedWeightedExtractionProgram,
    Explained.ofVectors, AGM.initialInput, sourceInputs, coefficients, evaluate,
    terms, weightedQuery, offset, QueryImpl.simulateQ_add_liftM_right]

/-- With no signing queries the hash reduction reads the target period's table pair `(a, b)` and
returns `-b / a`, whatever the challenge. Its first two uniform samples are the secret keys. -/
theorem hashReduction_generator (X Y : ZMod 101) :
    hashReduction generatorForgery 1 X 1 Y = (do
      let _x ← ($ᵗ (ZMod 101) : ProbComp _)
      let _y ← ($ᵗ (ZMod 101) : ProbComp _)
      let r ← $ᵗ (ZMod 101 × ZMod 101)
      return -r.2 / r.1) := by
  simp [hashReduction, reductionRun, indexedWeightedExtractionProgram, hashQuotient,
    generatorForgery, evaluate, terms,
    weightedQuery, QueryImpl.simulateQ_add_liftM_right]

/-- The main certified-key bound instantiates over the test field with an infinite period type. -/
theorem generatorForgery_unforgeable_bound :
    AggregateSignatureAlg.Synchronized.unforgeableAdvantage
        (ProbCompRuntime.rom (ℕ →ₒ ZMod 101)) (publicKeyOf 1)
        generatorForgery.toUnforgeableAdversary ≤
      Pr{let b ← DLog11.experiment 1 1 (xReduction generatorForgery)}[b = true] +
      Pr{let b ← DLog11.experiment 1 1 (yReduction generatorForgery)}[b = true] +
      Pr{let b ← DLog11.experiment 1 1 (hashReduction generatorForgery)}[b = true] +
      (1 / 101 : ℝ≥0∞) := by
  have h := unforgeableAdvantage_le_of_algebraic generatorForgery
    (fun a => ⟨a, by simp⟩) (by simp)
  simpa using h

end SynchronizedPSAGMTest
