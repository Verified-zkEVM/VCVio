/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.Schemes.OOPS.AGM.Admissibility
public import VCVio.Schemes.OOPS.AGM.Security
import all VCVio.Schemes.OOPS.AGM.Reductions
public import Mathlib.Algebra.Field.ZMod

/-! # Concrete OOPS checks over the field of order 101

Multiplication supplies the pairing and both generators are one. The tests check:
- an honest polynomial signature and its verification, under a table that distinguishes bases and
  topics;
- that forgetting the explanations forwards hash, coin and signing requests to the right oracles;
- target-topic counting, and the degree rule on actual runs;
- that a degree-zero forgery wins the plain experiment and loses the OOPS one;
- the nonzero polynomial gap and the exact outputs of both reductions;
- the bounds, for an adversary that obeys the degree rule and for one that does not, and the
  OOPS bound for an adversary at degree one.

Uniform field sampling uses `Fin 101` without a load-time enumeration of the field.
-/

public section

open OracleComp OracleSpec GroupModel.Interaction GroupModel.LinearFunctional
open scoped ENNReal

namespace OOPSAGMTest

/-- Primality of the test field. -/
local instance prime101 : Fact (Nat.Prime 101) := ⟨by decide⟩
/-- Uniform field sampling with no initialization-time enumeration. -/
local instance sampleField : SampleableType (ZMod 101) :=
  inferInstanceAs (SampleableType (Fin 101))

private abbrev Groups := OOPS.AGM.Group (ZMod 101) (ZMod 101)

/-- Both paths to the additive monoid of a source sort are the same instance. -/
example {G₁ G₂ : Type} [AddCommMonoid G₁] [AddCommMonoid G₂] (s : Bool) :
    (AddCommMonoid.toAddMonoid : AddMonoid (SourceGroup G₁ G₂ s)) =
      instAddMonoidSourceGroup s := rfl

/-- Both paths to the scalar action of a source sort are the same instance. -/
example {F G₁ G₂ : Type} [Semiring F] [AddCommMonoid G₁] [AddCommMonoid G₂] [Module F G₁]
    [Module F G₂] (s : Bool) :
    (Module.toDistribMulAction.toSMul : SMul F (SourceGroup G₁ G₂ s)) =
      instSMulSourceGroup s := rfl

/-- A degree-zero algebraic adversary that returns the first generator without queries. -/
@[expose] def generatorForgery :
    OOPS.AlgebraicAdversary (ZMod 101) Bool (ZMod 101) (ZMod 101)
      (LinearMap.mul (ZMod 101) (ZMod 101)) 1 1 0 where
  main input := pure (Explained.ofVectors input.groups (0, false) (fun s => match s with
    | false => [fun i => if i.val = 0 then 1 else 0]
    | true => []))
  algebraic _ := Explained.valid_ofVectors _ _ _

/-- The generator fixture's certified explanation erases to its advertised forgery on message zero,
whatever the public key. -/
theorem generatorForgery_raw (pk : (ZMod 101)) :
    generatorForgery.toUnforgeableAdversary.main pk = pure ((0, false), 1) := by
  simp [OOPS.AlgebraicAdversary.toUnforgeableAdversary, generatorForgery,
    Explained.ofVectors, OOPS.AGM.forgery, sourceForgery,
    OOPS.AGM.initialInput, sourceInputs, evaluate]

/-- The generator fixture obeys the degree-zero rule on every actual ROM execution. -/
theorem generatorForgery_admissible : generatorForgery.Admissible := by
  intro x z hz _ _
  rw [StateT.run'_eq, support_map] at hz
  obtain ⟨⟨w, cache⟩, hw, rfl⟩ := hz
  obtain ⟨H, _, hH⟩ :=
    (exists_agreesWithFn_mem_support_simulateQ_unifFwdAnswerImpl_iff _ ∅ w).mpr ⟨cache, hw⟩
  simp only [generatorForgery_raw, SignatureAlg.runWithSigningOracle, simulateQ_pure,
    WriterT.run_pure, pure_bind, simulateQ_bind, support_bind, Set.mem_iUnion,
    support_pure, Set.mem_singleton_iff] at hH
  obtain ⟨b, _, rfl⟩ := hH
  simp [OOPS.Admissible]

/-- The algebraic query program, at any degree, for signing zero and returning its signature on
scalar `m`. -/
@[expose] def signOnceMain {degree : ℕ} (m : ZMod 101)
    (input : Message Unit (SourceGroup (ZMod 101) (ZMod 101))) :
    OracleComp (explainedSpec (ZMod 101) (SourceGroup (ZMod 101) (ZMod 101))
      (OOPS.AGM.Query (ZMod 101) Bool degree) OOPS.AGM.Reply)
      (Explained (ZMod 101) (ZMod 101 × Bool) (SourceGroup (ZMod 101) (ZMod 101))) := do
  let q := Explained.ofVectors (F := ZMod 101) (G := SourceGroup (ZMod 101) (ZMod 101))
    input.groups
    (Sum.inr (0, false) : OOPS.AGM.Query (ZMod 101) Bool degree) (fun _ => [])
  let reply ← (explainedSpec (ZMod 101) (SourceGroup (ZMod 101) (ZMod 101))
    (OOPS.AGM.Query (ZMod 101) Bool degree) OOPS.AGM.Reply).query q
  return Explained.ofVectors (F := ZMod 101) (G := SourceGroup (ZMod 101) (ZMod 101))
    (extend input.groups reply.groups) (m, false)
    (fun s => match s with
      | false => [fun i => if i.val = (input.groups false).length then 1 else 0]
      | true => [])

/-- Sign scalar zero once, then return its signature with the chosen scalar on the same topic.
The zero choice replays the signed message; any nonzero choice is fresh at degree zero. -/
@[expose] def signOnce (m : ZMod 101) :
    OOPS.AlgebraicAdversary (ZMod 101) Bool (ZMod 101) (ZMod 101)
      (LinearMap.mul (ZMod 101) (ZMod 101)) 1 1 0 where
  main := signOnceMain m
  algebraic input := by
    apply (isAlgebraic_query _ _ _).mpr
    exact ⟨Explained.valid_ofVectors _ _ _, fun _ => Explained.valid_ofVectors _ _ _⟩

private theorem signOnce_raw (m pk : ZMod 101) :
    (signOnce m).toUnforgeableAdversary.main pk = (do
      let σ ← (OOPS.AGM.rawSpec (ZMod 101) Bool (ZMod 101) 0).query (.inr (0, false))
      return ((m, false), σ)) := by
  simp [OOPS.AlgebraicAdversary.toUnforgeableAdversary, signOnce, signOnceMain, sourceOracle,
    Explained.ofVectors, OOPS.AGM.forgery, sourceForgery,
    OOPS.AGM.initialInput, sourceInputs,
    evaluate, extend, bind_pure_comp]

private theorem signOnce_checked_table (m x : ZMod 101)
    (H : Bool × Fin 1 → ZMod 101) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn H)) (do
      let w ← (OOPS.scheme (T := Bool)
        (LinearMap.mul (ZMod 101) (ZMod 101)) 1 0).runWithSigningOracle (x • 1) x
          ((signOnce m).toUnforgeableAdversary.main (x • 1))
      let accepted ← (OOPS.scheme (T := Bool)
        (LinearMap.mul (ZMod 101) (ZMod 101)) 1 0).verify (x • 1) w.1.1 w.1.2
      return (w, accepted)) =
      pure ((((m, false), x * H (false, 0)), [⟨(0, false), x * H (false, 0)⟩]), true) := by
  simp [signOnce_raw, SignatureAlg.runWithSigningOracle, SignatureAlg.signingOracle,
    QueryImpl.withLogging_apply, OOPS.scheme, OOPS.polynomialHash, simulateQ_unifFwd_weightedQuery,
    OOPS.terms, mul_comm]

/-- The algebraic program that hashes base `(true, 0)` and returns the reply as its signature on
`(5, true)`. -/
@[expose] def hashOnceMain (input : Message Unit (SourceGroup (ZMod 101) (ZMod 101))) :
    OracleComp (explainedSpec (ZMod 101) (SourceGroup (ZMod 101) (ZMod 101))
      (OOPS.AGM.Query (ZMod 101) Bool 0) OOPS.AGM.Reply)
      (Explained (ZMod 101) (ZMod 101 × Bool) (SourceGroup (ZMod 101) (ZMod 101))) := do
  let q := Explained.ofVectors (F := ZMod 101) (G := SourceGroup (ZMod 101) (ZMod 101))
    input.groups
    (Sum.inl (Sum.inr (true, 0)) : OOPS.AGM.Query (ZMod 101) Bool 0) (fun _ => [])
  let reply ← (explainedSpec (ZMod 101) (SourceGroup (ZMod 101) (ZMod 101))
    (OOPS.AGM.Query (ZMod 101) Bool 0) OOPS.AGM.Reply).query q
  return Explained.ofVectors (F := ZMod 101) (G := SourceGroup (ZMod 101) (ZMod 101))
    (extend input.groups reply.groups) (5, true)
    (fun s => match s with
      | false => [fun i => if i.val = (input.groups false).length then 1 else 0]
      | true => [])

/-- Hash one base and output the reply as a signature. -/
@[expose] def hashOnce :
    OOPS.AlgebraicAdversary (ZMod 101) Bool (ZMod 101) (ZMod 101)
      (LinearMap.mul (ZMod 101) (ZMod 101)) 1 1 0 where
  main := hashOnceMain
  algebraic input := by
    apply (isAlgebraic_query _ _ _).mpr
    exact ⟨Explained.valid_ofVectors _ _ _, fun _ => Explained.valid_ofVectors _ _ _⟩

/-- Forgetting the explanations sends the hash request to base `(true, 0)` of the scheme's random
oracle and returns its reply as the signature. A request routed to another base or interface, or
a reply not delivered as the received point, changes the right side. -/
theorem hashOnce_forget (pk : ZMod 101) :
    hashOnce.toUnforgeableAdversary.main pk = (do
      let h ← (OOPS.AGM.rawSpec (ZMod 101) Bool (ZMod 101) 0).query (.inl (.inr (true, 0)))
      return ((5, true), h)) := by
  simp [OOPS.AlgebraicAdversary.toUnforgeableAdversary, hashOnce, hashOnceMain, sourceOracle,
    Explained.ofVectors, OOPS.AGM.forgery, sourceForgery,
    OOPS.AGM.initialInput, sourceInputs,
    evaluate, extend, bind_pure_comp]

/-- The algebraic program that draws a coin and chooses its topic from it, outputting no group
element. -/
@[expose] def coinTopicMain (input : Message Unit (SourceGroup (ZMod 101) (ZMod 101))) :
    OracleComp (explainedSpec (ZMod 101) (SourceGroup (ZMod 101) (ZMod 101))
      (OOPS.AGM.Query (ZMod 101) Bool 0) OOPS.AGM.Reply)
      (Explained (ZMod 101) (ZMod 101 × Bool) (SourceGroup (ZMod 101) (ZMod 101))) := do
  let q := Explained.ofVectors (F := ZMod 101) (G := SourceGroup (ZMod 101) (ZMod 101))
    input.groups
    (Sum.inl (Sum.inl 1) : OOPS.AGM.Query (ZMod 101) Bool 0) (fun _ => [])
  let reply ← (explainedSpec (ZMod 101) (SourceGroup (ZMod 101) (ZMod 101))
    (OOPS.AGM.Query (ZMod 101) Bool 0) OOPS.AGM.Reply).query q
  return Explained.ofVectors (F := ZMod 101) (G := SourceGroup (ZMod 101) (ZMod 101))
    (extend input.groups reply.groups) (0, decide ((show Fin 2 from reply.data) = 1)) (fun _ => [])

/-- Draw a coin and choose the topic from it. -/
@[expose] def coinTopic :
    OOPS.AlgebraicAdversary (ZMod 101) Bool (ZMod 101) (ZMod 101)
      (LinearMap.mul (ZMod 101) (ZMod 101)) 1 1 0 where
  main := coinTopicMain
  algebraic input := by
    apply (isAlgebraic_query _ _ _).mpr
    exact ⟨Explained.valid_ofVectors _ _ _, fun _ => Explained.valid_ofVectors _ _ _⟩

/-- Forgetting the explanations sends the coin request to the uniform interface and reads the
topic from its answer; with no group output the signature is zero. -/
theorem coinTopic_forget (pk : ZMod 101) :
    coinTopic.toUnforgeableAdversary.main pk = (do
      let r ← (OOPS.AGM.rawSpec (ZMod 101) Bool (ZMod 101) 0).query (.inl (.inl 1))
      return ((0, decide ((show Fin 2 from r) = 1)), 0)) := by
  simp [OOPS.AlgebraicAdversary.toUnforgeableAdversary, coinTopic, coinTopicMain, sourceOracle,
    Explained.ofVectors, OOPS.AGM.forgery, sourceForgery,
    OOPS.AGM.initialInput, sourceInputs,
    evaluate, extend, bind_pure_comp]

/-- Signing and replaying the same message is admissible even though its degree-zero target
has one signed message: the output loses freshness. -/
theorem signOnce_replay_admissible : (signOnce 0).Admissible := by
  intro x z hz hfresh _
  rw [StateT.run'_eq, support_map] at hz
  obtain ⟨⟨w, cache⟩, hw, rfl⟩ := hz
  obtain ⟨H, _, hH⟩ :=
    (exists_agreesWithFn_mem_support_simulateQ_unifFwdAnswerImpl_iff _ ∅ w).mpr ⟨cache, hw⟩
  rw [show H = QueryImpl.ofFn (fun i => (H i).run) from rfl,
    signOnce_checked_table, support_pure, Set.mem_singleton_iff] at hH
  subst w
  simp at hfresh

/-- Relabeling the degree-zero signature as a fresh scalar gives a successful over-degree
forgery, so the winning-outcome degree rule excludes this adversary. -/
theorem signOnce_fresh_not_admissible : ¬ (signOnce 1).Admissible := by
  intro hA
  let w : (((ZMod 101 × Bool) × ZMod 101) × QueryLog ((ZMod 101 × Bool) →ₒ ZMod 101)) × Bool :=
    ((((1, false), 1), [⟨(0, false), 1⟩]), true)
  have hfixed : w ∈ support (simulateQ (unifFwdAnswerImpl
      (QueryImpl.ofFn (fun _ : Bool × Fin 1 => (1 : ZMod 101)))) (do
        let z ← (OOPS.scheme (T := Bool)
          (LinearMap.mul (ZMod 101) (ZMod 101)) 1 0).runWithSigningOracle
            ((1 : ZMod 101) • 1) 1 ((signOnce 1).toUnforgeableAdversary.main ((1 : ZMod 101) • 1))
        let accepted ← (OOPS.scheme (T := Bool)
          (LinearMap.mul (ZMod 101) (ZMod 101)) 1 0).verify ((1 : ZMod 101) • 1) z.1.1 z.1.2
        return (z, accepted))) := by
    rw [signOnce_checked_table]
    simp [w]
  obtain ⟨cache, hc⟩ :=
    (exists_agreesWithFn_mem_support_simulateQ_unifFwdAnswerImpl_iff _ ∅ w).mp
      ⟨QueryImpl.ofFn (fun _ => 1), by intro i u hu; simp at hu, hfixed⟩
  have hadm := hA 1 w (by
    rw [StateT.run'_eq, support_map]
    exact ⟨(w, cache), hc, rfl⟩) (by decide) rfl
  norm_num [w, OOPS.Admissible] at hadm

/-- Degree-two OOPS is perfectly complete over the concrete field in the actual lazy ROM. -/
theorem perfectlyComplete :
    (OOPS.scheme (T := Bool) (LinearMap.mul (ZMod 101) (ZMod 101)) 1 2).PerfectlyComplete
      (ProbCompRuntime.rom ((Bool × Fin 3) →ₒ (ZMod 101))) :=
  OOPS.perfectlyComplete _ _ _

/-- With bases `H(t, j) = 10 j + 2` on topic `false` (and `10 j + 1` on `true`), message three
hashes to `2 + 3 · 12 + 9 · 22 = 34` and secret five signs it as `69`. Reversing the base order
or reading the other topic gives a different value. -/
theorem honest_signature :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn
        (fun p : Bool × Fin 3 => (10 * (p.2 : ZMod 101) + if p.1 then 1 else 2))))
      ((OOPS.scheme (T := Bool) (LinearMap.mul (ZMod 101) (ZMod 101)) 1 2).sign 5 5 (3, false)) =
      pure (69 : (ZMod 101)) := by
  simp only [OOPS.scheme, simulateQ_bind, OOPS.polynomialHash, simulateQ_unifFwd_weightedQuery,
    pure_bind, simulateQ_pure]
  congr 1

/-- The honestly computed signature satisfies the actual verification program, and `51`, the
signature on the same message under the constant table of sevens (`5 · 7 · 13`), does not. -/
theorem honest_verification :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn
        (fun p : Bool × Fin 3 => (10 * (p.2 : ZMod 101) + if p.1 then 1 else 2))))
      ((OOPS.scheme (T := Bool) (LinearMap.mul (ZMod 101) (ZMod 101)) 1 2).verify 5 (3, false) 69) =
      pure true ∧
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn
        (fun p : Bool × Fin 3 => (10 * (p.2 : ZMod 101) + if p.1 then 1 else 2))))
      ((OOPS.scheme (T := Bool) (LinearMap.mul (ZMod 101) (ZMod 101)) 1 2).verify 5 (3, false) 51) =
      pure false := by
  constructor <;>
  · simp only [OOPS.scheme, simulateQ_bind, OOPS.polynomialHash, simulateQ_unifFwd_weightedQuery,
      pure_bind, simulateQ_pure]
    congr 1

/-- Duplicate messages and other topics do not increase the forged topic's distinct count. -/
theorem admissible_repeated_and_other_topic :
    OOPS.Admissible 1 ((2 : (ZMod 101)), false) [(1, false), (1, false), (2, true), (3, true)] := by
  decide

/-- Two distinct messages on the forged topic violate a degree-one allowance. -/
theorem not_admissible_two_messages :
    ¬ OOPS.Admissible 1 ((3 : (ZMod 101)), false) [(1, false), (2, false)] := by decide

/-- The polynomial gap theorem applies to an arbitrary coefficient on one signed message. -/
theorem nonzero_gap (ξ : Fin 1 → (ZMod 101)) :
    ∃ j : Fin 2,
      gapCoeff (OOPS.weight (F := (ZMod 101)) 1) (2, false)
        (fun _ : Fin 1 => (1, false)) ξ (false, j) ≠ 0 := by
  apply OOPS.exists_gapCoeff_ne_zero
  · decide
  · intro q h
    have h' : (2 : (ZMod 101)) = 1 := congrArg Prod.fst h
    exact (by decide : (2 : (ZMod 101)) ≠ 1) h'

/-- The good reduction on the generator fixture returns `1 / ρ` for a uniform table value `ρ`,
whatever the challenge. -/
theorem generatorForgery_good (X Y : (ZMod 101)) :
    OOPS.goodReduction generatorForgery 1 X 1 Y =
      (fun ρ : (ZMod 101) => 1 / ρ) <$> ($ᵗ (ZMod 101)) := by
  simp [OOPS.goodReduction, OOPS.reductionRun, indexedWeightedExtractionProgram,
    generatorForgery, Explained.ofVectors, OOPS.AGM.initialInput, sourceInputs,
    OOPS.coefficients, evaluate, OOPS.terms, weightedQuery,
    QueryImpl.simulateQ_add_liftM_right]

/-- The bad reduction on the generator fixture reads the forged message's table pair `(a, b)` and
returns `-b / a`, whatever the challenge. -/
theorem generatorForgery_bad (X Y : (ZMod 101)) :
    OOPS.badReduction generatorForgery 1 X 1 Y =
      (do
        let _ ← $ᵗ (ZMod 101)
        let r ← $ᵗ (ZMod 101 × ZMod 101)
        return -r.2 / r.1) := by
  simp [OOPS.badReduction, OOPS.reductionRun, indexedWeightedExtractionProgram,
    generatorForgery, Explained.ofVectors, OOPS.AGM.initialInput, sourceInputs,
    OOPS.coefficients, evaluate, OOPS.terms, weightedQuery,
    QueryImpl.simulateQ_add_liftM_right]

/-- The admissible generator fixture instantiates the plain EUF-CMA bound over `ZMod 101`. -/
theorem generatorForgery_unforgeable_bound :
    SignatureAlg.unforgeableAdvantage
        (ProbCompRuntime.rom ((Bool × Fin 1) →ₒ ZMod 101))
        generatorForgery.toUnforgeableAdversary ≤
      Pr{let b ← DLog11.experiment 1 1 (OOPS.goodReduction generatorForgery)}[b = true] +
      Pr{let b ← DLog11.experiment 1 1 (OOPS.badReduction generatorForgery)}[b = true] +
      (1 / 101 : ℝ≥0∞) := by
  have h := OOPS.signatureAlg_unforgeableAdvantage_le_of_admissible generatorForgery
    generatorForgery_admissible
    (fun a => ⟨a, by simp⟩) (by simp)
  simpa using h

/-- At degree zero, `signOnce 1` turns its one signature into a forgery on a fresh message of the
same topic: it wins the plain EUF-CMA experiment on every key and table. -/
theorem signOnce_wins_plain (H : Bool × Fin 1 → ZMod 101) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn H))
        (SignatureAlg.unforgeableExperiment (signOnce 1).toUnforgeableAdversary) =
      (fun _ => true) <$> ($ᵗ (ZMod 101) : ProbComp (ZMod 101)) := by
  simp [SignatureAlg.unforgeableExperiment, signOnce_raw, SignatureAlg.runWithSigningOracle,
    SignatureAlg.signingOracle, QueryImpl.withLogging_apply, OOPS.scheme, OOPS.polynomialHash,
    simulateQ_unifFwd_weightedQuery, OOPS.terms, simulateQ_unifFwdAnswerImpl_liftM,
    QueryLog.wasQueried, mul_comm]

/-- The same forgery breaks the degree rule (one message already signed on its topic at degree
zero), so it never wins the OOPS experiment. Dropping the rule from the winning event would make
this equal `signOnce_wins_plain`. -/
theorem signOnce_loses_oops (H : Bool × Fin 1 → ZMod 101) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn H))
        (OOPS.unforgeableExperiment (signOnce 1).toUnforgeableAdversary) =
      (fun _ => false) <$> ($ᵗ (ZMod 101) : ProbComp (ZMod 101)) := by
  simp [OOPS.unforgeableExperiment, signOnce_raw, SignatureAlg.runWithSigningOracle,
    SignatureAlg.signingOracle, QueryImpl.withLogging_apply, OOPS.scheme, OOPS.polynomialHash,
    simulateQ_unifFwd_weightedQuery, OOPS.terms, simulateQ_unifFwdAnswerImpl_liftM,
    OOPS.Admissible]

/-- The OOPS bound holds for `signOnce 1`, which `OOPS.AlgebraicAdversary.Admissible` excludes. -/
theorem signOnce_oops_bound :
    OOPS.unforgeableAdvantage (ProbCompRuntime.rom ((Bool × Fin 1) →ₒ ZMod 101))
        (signOnce 1).toUnforgeableAdversary ≤
      Pr{let b ← DLog11.experiment 1 1 (OOPS.goodReduction (signOnce 1))}[b = true] +
      Pr{let b ← DLog11.experiment 1 1 (OOPS.badReduction (signOnce 1))}[b = true] +
      (1 / 101 : ℝ≥0∞) := by
  simpa using OOPS.unforgeableAdvantage_le_of_algebraic (signOnce 1)
    (fun a => ⟨a, by simp⟩) (by simp)

/-- Sign scalar zero on topic `false` at degree one, then return that signature as a forgery on
scalar one of the same topic. -/
@[expose] def signOnceDegreeOne :
    OOPS.AlgebraicAdversary (ZMod 101) Bool (ZMod 101) (ZMod 101)
      (LinearMap.mul (ZMod 101) (ZMod 101)) 1 1 1 where
  main := signOnceMain 1
  algebraic input := by
    apply (isAlgebraic_query _ _ _).mpr
    exact ⟨Explained.valid_ofVectors _ _ _, fun _ => Explained.valid_ofVectors _ _ _⟩

/-- The OOPS bound holds at degree one, with two bases per topic, for `signOnceDegreeOne`. -/
theorem signOnceDegreeOne_oops_bound :
    OOPS.unforgeableAdvantage (ProbCompRuntime.rom ((Bool × Fin 2) →ₒ ZMod 101))
        signOnceDegreeOne.toUnforgeableAdversary ≤
      Pr{let b ← DLog11.experiment 1 1 (OOPS.goodReduction signOnceDegreeOne)}[b = true] +
      Pr{let b ← DLog11.experiment 1 1 (OOPS.badReduction signOnceDegreeOne)}[b = true] +
      (1 / 101 : ℝ≥0∞) := by
  simpa using OOPS.unforgeableAdvantage_le_of_algebraic signOnceDegreeOne
    (fun a => ⟨a, by simp⟩) (by simp)

end OOPSAGMTest
