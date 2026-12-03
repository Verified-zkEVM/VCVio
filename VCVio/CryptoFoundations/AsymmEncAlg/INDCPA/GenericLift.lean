/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module
public import VCVio.CryptoFoundations.AsymmEncAlg.INDCPA.Oracle
public import VCVio.CryptoFoundations.AsymmEncAlg.INDCPA.OneTime
public import ToMathlib.Control.StateT

/-!
# Asymmetric Encryption Schemes: Generic IND-CPA Lifts

This file proves the one-time-to-many-time lift for the multi-query IND-CPA game
`AsymmEncAlg.IND_CPA_Game`, whose challenge oracle encrypts afresh on every query: the advantage
of an adversary making at most `q` challenge queries is at most the sum of the one-time
advantages of `q` step adversaries.

The step adversary at index `k` runs the multi-query adversary, answers its first `k` challenge
queries with fresh encryptions of the left message, and submits the message pair of challenge
query `k` as its one-time challenge. It answers every later challenge query with a fresh
encryption of the right message under the public key. Its one-time experiment at the left bit is
the hybrid `IND_CPA_LR_hybrid adversary (k + 1)` and at the right bit is
`IND_CPA_LR_hybrid adversary k`, so the distances between adjacent hybrids telescope.

## Main definitions

* `AsymmEncAlg.IND_CPA_StepResult`, `AsymmEncAlg.IND_CPA_stepPrefix`: the simulation of the
  multi-query adversary up to challenge query `k`, and its result.
* `AsymmEncAlg.IND_CPA_StepState`, `AsymmEncAlg.IND_CPA_stepAdversary`: the one-time adversary
  for the `k`-th hybrid step and the state it carries between its two phases.

## Main statements

* `AsymmEncAlg.IND_CPA_OneTime_Advantage_stepAdversary`: the one-time advantage of the step
  adversary at index `k` is the distance between hybrids `k + 1` and `k`.
* `AsymmEncAlg.IND_CPA_Advantage_le_sum_oneTime_stepAdversary`: the multi-query advantage is at
  most the sum of the `q` step advantages.
* `AsymmEncAlg.IND_CPA_Advantage_le_mul_of_stepAdversary_bound`,
  `AsymmEncAlg.IND_CPA_Advantage_le_mul_of_oneTime_bound`: the uniform `q * ε` corollaries.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal

namespace AsymmEncAlg

variable {M PK SK C : Type}

section MultiQueryToOneTime

variable {encAlg' : AsymmEncAlg ProbComp M PK SK C}

/-- Result of the step-adversary prefix simulation: either the oracle adversary has terminated,
or the simulation has stopped at a challenge query and records its message pair and the
continuation waiting for the challenge ciphertext. -/
inductive IND_CPA_StepResult (α : Type)
  | done (a : α) : IND_CPA_StepResult α
  | paused (mm : M × M) (cont : C → OracleComp encAlg'.IND_CPA_oracleSpec α) :
      IND_CPA_StepResult α

/-- Prefix simulation for the step adversary at index `k`. Its state counts the challenge queries
answered so far. While the count is below `k` it answers a challenge query with a fresh
encryption of the left message; at count `k` it stops at the next challenge query. Uniform
sampling queries are forwarded. -/
def IND_CPA_stepPrefix (pk : PK) (k : ℕ) {α : Type} :
    OracleComp encAlg'.IND_CPA_oracleSpec α →
      StateT ℕ ProbComp (IND_CPA_StepResult (encAlg' := encAlg') α) :=
  OracleComp.construct
    (C := fun (_ : OracleComp encAlg'.IND_CPA_oracleSpec α) =>
      StateT ℕ ProbComp (IND_CPA_StepResult (encAlg' := encAlg') α))
    (fun a => pure (.done a))
    (fun t oa rec =>
      match t with
      | .inl tu => fun n => do
          let u ← (liftM (unifSpec.query tu) : ProbComp (unifSpec.Range tu))
          (rec u).run n
      | .inr mm => fun n =>
          if n < k then do
            let c ← encAlg'.encrypt pk mm.1
            (rec c).run (n + 1)
          else pure (.paused mm oa, n))

/-- State of the step adversary between its two phases: the final guess if the oracle adversary
terminated before challenge query `k`, and otherwise the public key and the continuation waiting
for the challenge ciphertext. -/
inductive IND_CPA_StepState
  | done (guess : Bool) : IND_CPA_StepState
  | paused (pk : PK) (cont : C → OracleComp encAlg'.IND_CPA_oracleSpec Bool) : IND_CPA_StepState

/-- The one-time adversary for the `k`-th hybrid step. It runs `adversary`, answers the first `k`
challenge queries with fresh encryptions of the left message, and submits the message pair of
challenge query `k` as its one-time challenge. After receiving the challenge ciphertext it answers
every later challenge query with a fresh encryption of the right message. If `adversary` stops
before challenge query `k`, the step adversary submits `default` twice and returns the guess of
`adversary`. -/
def IND_CPA_stepAdversary [Inhabited M] (adversary : encAlg'.IND_CPA_Adversary) (k : ℕ) :
    IND_CPA_OneTime_Adversary encAlg' where
  State := IND_CPA_StepState (encAlg' := encAlg')
  chooseMessages pk := do
    let res ← (IND_CPA_stepPrefix (encAlg' := encAlg') pk k (adversary pk)).run' 0
    match res with
    | .done guess => pure (default, default, .done guess)
    | .paused mm cont => pure (mm.1, mm.2, .paused pk cont)
  distinguish state c :=
    match state with
    | .done guess => pure guess
    | .paused pk cont => simulateQ (encAlg'.IND_CPA_queryImpl pk false) (cont c)

/-- Unfold `IND_CPA_stepPrefix` on a pure computation. -/
private lemma IND_CPA_stepPrefix_pure (pk : PK) (k : ℕ) {α : Type} (a : α) :
    IND_CPA_stepPrefix (encAlg' := encAlg') pk k (pure a) = pure (.done a) := rfl

/-- Unfold `IND_CPA_stepPrefix` through a query to the uniform side of the oracle spec. -/
private lemma IND_CPA_stepPrefix_query_inl (pk : PK) (k : ℕ) {α : Type} (tu : unifSpec.Domain)
    (oa : encAlg'.IND_CPA_oracleSpec.Range (Sum.inl tu) →
      OracleComp encAlg'.IND_CPA_oracleSpec α) (n : ℕ) :
    (IND_CPA_stepPrefix (encAlg' := encAlg') pk k
        (liftM (encAlg'.IND_CPA_oracleSpec.query (Sum.inl tu)) >>= oa)).run n =
      (liftM (unifSpec.query tu) : ProbComp (unifSpec.Range tu)) >>= fun u =>
        (IND_CPA_stepPrefix (encAlg' := encAlg') pk k (oa u)).run n := rfl

/-- Unfold `IND_CPA_stepPrefix` through a challenge query. -/
private lemma IND_CPA_stepPrefix_query_inr (pk : PK) (k : ℕ) {α : Type} (mm : M × M)
    (oa : encAlg'.IND_CPA_oracleSpec.Range (Sum.inr mm) →
      OracleComp encAlg'.IND_CPA_oracleSpec α) (n : ℕ) :
    (IND_CPA_stepPrefix (encAlg' := encAlg') pk k
        (liftM (encAlg'.IND_CPA_oracleSpec.query (Sum.inr mm)) >>= oa)).run n =
      if n < k then
        encAlg'.encrypt pk mm.1 >>= fun c =>
          (IND_CPA_stepPrefix (encAlg' := encAlg') pk k (oa c)).run (n + 1)
      else pure (.paused mm oa, n) := rfl

/-- Second phase of the step adversary's run at a fixed challenge branch: a terminated run
returns its result, and a run stopped at a challenge query encrypts the message selected by
`branch` and then answers every later challenge query with a fresh encryption of the right
message. -/
private def IND_CPA_stepResume (pk : PK) (branch : Bool) {α : Type} :
    IND_CPA_StepResult (encAlg' := encAlg') α × ℕ → ProbComp α
  | (.done a, _) => pure a
  | (.paused mm cont, _) => do
      let c ← encAlg'.encrypt pk (if branch then mm.1 else mm.2)
      simulateQ (encAlg'.IND_CPA_queryImpl pk false) (cont c)

/-- Running the prefix simulation from a count `n ≤ k` and resuming at the challenge branch
`branch` is the hybrid `k + 1` when `branch` selects the left message and the hybrid `k`
otherwise. -/
private lemma IND_CPA_stepPrefix_run_bind_resume (pk : PK) (k : ℕ) (branch : Bool) {α : Type}
    (oa : OracleComp encAlg'.IND_CPA_oracleSpec α) (n : ℕ) (hn : n ≤ k) :
    (IND_CPA_stepPrefix (encAlg' := encAlg') pk k oa).run n >>=
        IND_CPA_stepResume (encAlg' := encAlg') pk branch =
      (simulateQ (encAlg'.IND_CPA_hybridQueryImpl pk (if branch then k + 1 else k)) oa).run' n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a =>
      simp [IND_CPA_stepPrefix_pure, IND_CPA_stepResume]
  | query_bind t oa ih =>
      rw [StateT.run'_eq, run_simulateQ_query_bind, map_bind]
      rcases t with tu | mm
      · rw [IND_CPA_stepPrefix_query_inl, bind_assoc, IND_CPA_hybridQueryImpl_run_inl,
          bind_map_left]
        exact bind_congr fun u => (ih u n hn).trans (StateT.run'_eq _ _)
      · rw [IND_CPA_stepPrefix_query_inr, IND_CPA_hybridQueryImpl_run_inr, bind_map_left]
        by_cases hlt : n < k
        · rw [ite_eq_left hlt, bind_assoc,
            ite_eq_left (show n < if branch then k + 1 else k by cases branch <;> simp <;> omega)]
          exact bind_congr fun c => (ih c (n + 1) hlt).trans (StateT.run'_eq _ _)
        · obtain rfl : n = k := by omega
          rw [ite_eq_right hlt, pure_bind,
            show (if n < (if branch then n + 1 else n) then mm.1 else mm.2) =
              (if branch then mm.1 else mm.2) by cases branch <;> simp]
          refine bind_congr fun c => ?_
          rw [← StateT.run'_eq, encAlg'.IND_CPA_hybridQueryImpl_run'_eq_right pk _ (oa c) (n + 1)
            (by cases branch <;> simp)]

/-- The fixed-branch one-time IND-CPA experiment of the extracted step adversary is an adjacent
LR hybrid: hybrid `k + 1` on the branch that encrypts the first message, hybrid `k` on the other. -/
private lemma evalDist_IND_CPA_OneTime_Experiment_stepAdversary [Inhabited M]
    (adversary : encAlg'.IND_CPA_Adversary) (k : ℕ) (bit : Bool) :
    𝒟[IND_CPA_OneTime_Experiment (IND_CPA_stepAdversary (encAlg' := encAlg') adversary k) bit] =
      𝒟[encAlg'.IND_CPA_LR_hybrid adversary (if bit then k + 1 else k)] := by
  unfold IND_CPA_OneTime_Experiment IND_CPA_LR_hybrid
  refine evalDist_bind_congr _ _ _ fun ⟨pk, _sk⟩ => ?_
  dsimp only
  rw [← IND_CPA_stepPrefix_run_bind_resume pk k bit (adversary pk) 0 (Nat.zero_le k)]
  simp only [IND_CPA_stepAdversary, StateT.run'_eq, bind_map_left, bind_assoc]
  refine evalDist_bind_congr _ _ _ fun ⟨res, _n⟩ => ?_
  cases res <;> simp [IND_CPA_stepResume]

end MultiQueryToOneTime

section MultiQueryHybridLift

variable {encAlg' : AsymmEncAlg ProbComp M PK SK C}

/-- The one-time IND-CPA advantage of the extracted step adversary is the distinguishing advantage
between adjacent LR hybrids. -/
theorem IND_CPA_OneTime_Advantage_stepAdversary [Inhabited M]
    (adversary : encAlg'.IND_CPA_Adversary) (k : ℕ) :
    IND_CPA_OneTime_Advantage encAlg' ProbCompRuntime.probComp
        (IND_CPA_stepAdversary (encAlg' := encAlg') adversary k) =
      𝒟[encAlg'.IND_CPA_LR_hybrid adversary (k + 1)].boolDist
        𝒟[encAlg'.IND_CPA_LR_hybrid adversary k] := by
  rw [IND_CPA_OneTime_Advantage_eq_boolDist, evalDist_IND_CPA_OneTime_Experiment_stepAdversary,
    evalDist_IND_CPA_OneTime_Experiment_stepAdversary]
  rfl

/-- One-time to multi-query lift: the IND-CPA advantage of an adversary making at most `q`
challenge queries, repeated pairs included, is at most the sum over `k < q` of the one-time
advantages of the step adversaries `IND_CPA_stepAdversary adversary k`. -/
theorem IND_CPA_Advantage_le_sum_oneTime_stepAdversary [Inhabited M]
    (adversary : encAlg'.IND_CPA_Adversary) (q : ℕ)
    (hq : adversary.MakesAtMostQueries q) :
    IND_CPA_Advantage (encAlg := encAlg') adversary ≤
      ∑ k ∈ Finset.range q, IND_CPA_OneTime_Advantage encAlg' ProbCompRuntime.probComp
        (IND_CPA_stepAdversary (encAlg' := encAlg') adversary k) := by
  have hleft := IND_CPA_LR_hybrid_q_evalDist_eq_left_of_MakesAtMostQueries adversary q hq
  have hright := IND_CPA_LR_hybrid_zero_evalDist_eq_right adversary
  rw [IND_CPA_Advantage_eq_boolDist_LR, ← hleft, ← hright, MeasureTheory.Measure.boolDist_comm]
  refine (MeasureTheory.Measure.boolDist_le_sum_range
    (fun i ↦ 𝒟[encAlg'.IND_CPA_LR_hybrid adversary i]) q).trans_eq
    (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [IND_CPA_OneTime_Advantage_stepAdversary, MeasureTheory.Measure.boolDist_comm]

/-- Uniform corollary of the generic lift: if each of the `q` named one-time adversaries
`IND_CPA_stepAdversary adversary k` has advantage at most `ε`, then the `q`-query oracle adversary
has IND-CPA advantage at most `q * ε`. -/
theorem IND_CPA_Advantage_le_mul_of_stepAdversary_bound [Inhabited M]
    (adversary : encAlg'.IND_CPA_Adversary) (q : ℕ) (ε : ℝ≥0∞)
    (hq : adversary.MakesAtMostQueries q)
    (hstep : ∀ k < q, IND_CPA_OneTime_Advantage encAlg' ProbCompRuntime.probComp
      (IND_CPA_stepAdversary (encAlg' := encAlg') adversary k) ≤ ε) :
    IND_CPA_Advantage (encAlg := encAlg') adversary ≤ q * ε :=
  (IND_CPA_Advantage_le_sum_oneTime_stepAdversary adversary q hq).trans <|
    (Finset.sum_le_card_nsmul _ _ ε fun k hk ↦ hstep k (Finset.mem_range.mp hk)).trans_eq
      (by simp [nsmul_eq_mul])

/-- `IND_CPA_Advantage_le_mul_of_stepAdversary_bound` with the bound assumed for every one-time
adversary. The premise ranges over adversaries of any complexity, so for a scheme that is only
computationally secure it forces `ε` up to the advantage of an unbounded adversary; it is
meaningful for perfectly secure schemes. -/
theorem IND_CPA_Advantage_le_mul_of_oneTime_bound [Inhabited M]
    (adversary : encAlg'.IND_CPA_Adversary) (q : ℕ) (ε : ℝ≥0∞)
    (hq : adversary.MakesAtMostQueries q)
    (hstep : ∀ adv : IND_CPA_OneTime_Adversary encAlg',
      IND_CPA_OneTime_Advantage encAlg' ProbCompRuntime.probComp adv ≤ ε) :
    IND_CPA_Advantage (encAlg := encAlg') adversary ≤ q * ε :=
  IND_CPA_Advantage_le_mul_of_stepAdversary_bound adversary q ε hq fun _ _ ↦ hstep _

end MultiQueryHybridLift

end AsymmEncAlg
