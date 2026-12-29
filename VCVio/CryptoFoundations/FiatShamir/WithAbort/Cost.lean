/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.CryptoFoundations.FiatShamir.WithAbort
public import VCVio.OracleComp.QueryTracking.QueryCost

/-!
# Cost accounting for Fiat-Shamir with aborts

Exact per-query-class cost accounting for `fsAbortSignLoop` and
`FiatShamirWithAbort.sign`/`verify`. Each lemma characterises the weighted
query cost or the number of hash queries made by one signing/verification
invocation; the expected-value versions live in
`FiatShamir.WithAbort.ExpectedCost`.
-/

@[expose] public section

universe u v

open OracleComp OracleSpec

variable {Stmt Wit Commit PrvState Chal Resp : Type} {rel : Stmt → Wit → Bool}

namespace FiatShamirWithAbort

section costAccounting

variable (ids : IdenSchemeWithAbort Stmt Wit Commit PrvState Chal Resp rel) (M : Type)

variable {m : Type → Type u} [Monad m] [LawfulMonad m]
  [MonadLiftT ProbComp m]

private lemma signAttempt_run_withAddCost_eq {ω : Type} [AddMonoid ω]
    (runtime : QueryImpl (M × Commit →ₒ Chal) m) (pk : Stmt) (sk : Wit) (msg : M)
    (costFn : M × Commit → ω) :
    WriterT.run
        (HasQuery.Program.withAddCost
          (fun [HasQuery (M × Commit →ₒ Chal) (AddWriterT ω m)] =>
            fsAbortSignAttempt (m := AddWriterT ω m) ids M pk sk msg)
          runtime costFn) =
      (fun attempt : Commit × Option Resp =>
        (attempt, Multiplicative.ofAdd (costFn (msg, attempt.1)))) <$>
        HasQuery.Program.eval
          (fun [HasQuery (M × Commit →ₒ Chal) m] =>
            fsAbortSignAttempt (m := m) ids M pk sk msg)
          runtime := by
  have hlift {α : Type} (oa : ProbComp α) :
      WriterT.run (monadLift oa : AddWriterT ω m α) = (·, 1) <$> (monadLift oa : m α) :=
    WriterT.run_monadLift _
  simp [HasQuery.Program.eval, HasQuery.Program.withAddCost, fsAbortSignAttempt, hlift,
    AddWriterT.addTell]

private lemma signAttempt_outputs_withAddCost_eq_eval {ω : Type} [AddMonoid ω]
    (runtime : QueryImpl (M × Commit →ₒ Chal) m) (pk : Stmt) (sk : Wit) (msg : M)
    (costFn : M × Commit → ω) :
    AddWriterT.outputs
        (HasQuery.Program.withAddCost
          (fun [HasQuery (M × Commit →ₒ Chal) (AddWriterT ω m)] =>
            fsAbortSignAttempt (m := AddWriterT ω m) ids M pk sk msg)
          runtime costFn) =
      HasQuery.Program.eval
        (fun [HasQuery (M × Commit →ₒ Chal) m] =>
          fsAbortSignAttempt (m := m) ids M pk sk msg)
        runtime := by
  simp [AddWriterT.outputs, signAttempt_run_withAddCost_eq, Functor.map_map]

private lemma signAttempt_costs_withAddCost_eq {ω : Type} [AddMonoid ω]
    (runtime : QueryImpl (M × Commit →ₒ Chal) m) (pk : Stmt) (sk : Wit) (msg : M)
    (costFn : M × Commit → ω) :
    AddWriterT.costs
        (HasQuery.Program.withAddCost
          (fun [HasQuery (M × Commit →ₒ Chal) (AddWriterT ω m)] =>
            fsAbortSignAttempt (m := AddWriterT ω m) ids M pk sk msg)
          runtime costFn) =
      (fun attempt ↦ costFn (msg, attempt.1)) <$>
        HasQuery.Program.eval
          (fun [HasQuery (M × Commit →ₒ Chal) m] =>
            fsAbortSignAttempt (m := m) ids M pk sk msg)
          runtime := by
  simp [signAttempt_run_withAddCost_eq]

/-- Unit-cost specialization of the run formula: each signing attempt run tags its output with a
single unit of cost (cf. `signAttempt_run_withAddCost_eq`). -/
lemma signAttempt_run_withUnitCost_eq
    (runtime : QueryImpl (M × Commit →ₒ Chal) m) (pk : Stmt) (sk : Wit) (msg : M) :
    WriterT.run
        (HasQuery.Program.withUnitCost
          (fun [HasQuery (M × Commit →ₒ Chal) (AddWriterT ℕ m)] =>
            fsAbortSignAttempt (m := AddWriterT ℕ m) ids M pk sk msg)
          runtime) =
      (fun attempt : Commit × Option Resp => (attempt, Multiplicative.ofAdd 1)) <$>
        HasQuery.Program.eval
          (fun [HasQuery (M × Commit →ₒ Chal) m] =>
            fsAbortSignAttempt (m := m) ids M pk sk msg)
          runtime :=
  signAttempt_run_withAddCost_eq ids M runtime pk sk msg fun _ ↦ 1

/-- A single signing attempt has query cost determined by its output: the returned commitment
`w'` is exactly the random-oracle query point. -/
theorem signAttempt_usesCostAsQueryCost {ω : Type} [AddMonoid ω]
    (runtime : QueryImpl (M × Commit →ₒ Chal) m) (pk : Stmt) (sk : Wit) (msg : M)
    (costFn : M × Commit → ω) :
    HasQuery.UsesCostAs
      (fun [HasQuery (M × Commit →ₒ Chal) (AddWriterT ω m)] =>
        fsAbortSignAttempt (m := AddWriterT ω m) ids M pk sk msg)
      runtime costFn (fun attempt ↦ costFn (msg, attempt.1)) := by
  rw [HasQuery.UsesCostAs, AddWriterT.costsAs_iff, signAttempt_outputs_withAddCost_eq_eval]
  exact signAttempt_costs_withAddCost_eq ids M runtime pk sk msg costFn

/-- The expected weighted query cost of one signing attempt is the expectation of the queried
commitment cost over the attempt output distribution. -/
theorem signAttempt_expectedQueryCost_eq_outputExpectation
    {ω : Type} [MeasurableSpace ω] [AddMonoid ω] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    (runtime : QueryImpl (M × Commit →ₒ Chal) m) (pk : Stmt) (sk : Wit) (msg : M)
    (costFn : M × Commit → ω) (val : ω → ENNReal)
    [MeasurableSpace (Commit × Option Resp)]
    (hcostMeas : Measurable fun attempt : Commit × Option Resp ↦ costFn (msg, attempt.1))
    (hval : Measurable val) :
    ExpectedQueryCost[
      fsAbortSignAttempt ids M pk sk msg in runtime by costFn using val
    ] =
      ∫⁻ attempt, val (costFn (msg, attempt.1)) ∂𝒟[HasQuery.Program.eval
          (fun [HasQuery (M × Commit →ₒ Chal) m] =>
            fsAbortSignAttempt (m := m) ids M pk sk msg)
          runtime] := by
  rw [HasQuery.expectedQueryCost_eq_lintegral_outputs_of_usesCostAs
    (signAttempt_usesCostAsQueryCost ids M runtime pk sk msg costFn) hcostMeas hval,
    signAttempt_outputs_withAddCost_eq_eval]

section queryBounds

variable [MonadAttach m] [ExactMonadAttach m]

private lemma signAttempt_usesWeightedQueryCostAtMost
    {κ : Type} [AddCommMonoid κ] [PartialOrder κ]
    (runtime : QueryImpl (M × Commit →ₒ Chal) m) (pk : Stmt) (sk : Wit) (msg : M)
    (costFn : M × Commit → κ) (w : κ) (hcost : ∀ t, costFn t ≤ w) :
    HasQuery.UsesCostAtMost
      (fun [HasQuery (M × Commit →ₒ Chal) (AddWriterT κ m)] =>
        fsAbortSignAttempt (m := AddWriterT κ m) ids M pk sk msg)
      runtime costFn w := by
  intro z hz
  rw [signAttempt_run_withAddCost_eq, support_map] at hz
  obtain ⟨attempt, -, rfl⟩ := hz
  exact hcost _

/-- The retry loop makes weighted query cost at most `n • w` when each query costs at most `w`.
-/
theorem fsAbortSignLoop_usesWeightedQueryCostAtMost
    {κ : Type} [AddCommMonoid κ] [PartialOrder κ] [IsOrderedAddMonoid κ]
    [CanonicallyOrderedAdd κ]
    (runtime : QueryImpl (M × Commit →ₒ Chal) m) (pk : Stmt) (sk : Wit) (msg : M)
    (costFn : M × Commit → κ) (w : κ) (hcost : ∀ t, costFn t ≤ w) :
    ∀ n,
      HasQuery.UsesCostAtMost
        (fun [HasQuery (M × Commit →ₒ Chal) (AddWriterT κ m)] =>
          fsAbortSignLoop (m := AddWriterT κ m) ids M pk sk msg n)
        runtime costFn (n • w)
  | 0 => by
    rw [zero_nsmul]
    exact AddWriterT.pathwiseCostAtMost_pure none
  | n + 1 => by
    rw [succ_nsmul']
    refine AddWriterT.pathwiseCostAtMost_bind
      (signAttempt_usesWeightedQueryCostAtMost ids M runtime pk sk msg costFn w hcost) ?_
    rintro ⟨w', _ | z⟩
    · exact fsAbortSignLoop_usesWeightedQueryCostAtMost runtime pk sk msg costFn w hcost n
    · exact AddWriterT.pathwiseCostAtMost_mono (AddWriterT.pathwiseCostAtMost_pure _) zero_le

section schemeCost

variable (hr : GenerableRelation Stmt Wit rel)

/-- Signing makes weighted query cost at most `maxAttempts • w` when each query costs at most
`w`. -/
theorem sign_usesWeightedQueryCostAtMost
    {κ : Type} [AddCommMonoid κ] [PartialOrder κ] [IsOrderedAddMonoid κ]
    [CanonicallyOrderedAdd κ]
    (runtime : QueryImpl (M × Commit →ₒ Chal) m) (pk : Stmt) (sk : Wit) (msg : M)
    (costFn : M × Commit → κ) (w : κ) (hcost : ∀ t, costFn t ≤ w) (maxAttempts : ℕ) :
    QueryCost[
      (FiatShamirWithAbort ids hr M maxAttempts).sign pk sk msg in runtime by costFn
    ] ≤ maxAttempts • w :=
  fsAbortSignLoop_usesWeightedQueryCostAtMost ids M runtime pk sk msg costFn w hcost maxAttempts

/-- Unit-cost specialization: signing makes at most `maxAttempts` random-oracle queries. -/
theorem sign_usesAtMostMaxAttemptsQueries
    (runtime : QueryImpl (M × Commit →ₒ Chal) m) (pk : Stmt) (sk : Wit) (msg : M)
    (maxAttempts : ℕ) :
    QueryCost[
      (FiatShamirWithAbort ids hr M maxAttempts).sign pk sk msg in runtime
    ] ≤ maxAttempts := by
  simpa [HasQuery.UsesAtMostQueries, HasQuery.UsesCostAtMost, AddWriterT.QueryBoundedAboveBy,
    nsmul_eq_mul] using
    sign_usesWeightedQueryCostAtMost ids M hr runtime pk sk msg (fun _ ↦ (1 : ℕ)) 1
      (fun _ ↦ le_rfl) maxAttempts

end schemeCost

end queryBounds

section expectedCost

variable [EvalDistSemantics m] [LawfulEvalDistSemantics m] [MonadAttach m]
  [ExactMonadAttach m]

section schemeCost

variable (hr : GenerableRelation Stmt Wit rel)

/-- Tail-sum formula for the expected number of signing queries in Fiat-Shamir with aborts.

The random variable on the right is the unit-cost query count of the signer. The event `i < q`
means that the signer performed at least `i + 1` random-oracle queries, equivalently that the
`(i + 1)`-st signing attempt was reached. Since the signer performs at most `maxAttempts`
iterations, the infinite tail sum truncates to `Finset.range maxAttempts`. -/
theorem sign_expectedQueries_eq_sum_reachedAttemptProbabilities
    (runtime : QueryImpl (M × Commit →ₒ Chal) m) (pk : Stmt) (sk : Wit) (msg : M)
    (maxAttempts : ℕ) :
    ExpectedQueries[
      (FiatShamirWithAbort ids hr M maxAttempts).sign pk sk msg in runtime
    ] =
      ∑ i ∈ Finset.range maxAttempts,
        Pr{let q ←
          HasQuery.queryCountDist
            (fun [HasQuery (M × Commit →ₒ Chal) (AddWriterT ℕ m)] =>
              (FiatShamirWithAbort ids hr M maxAttempts).sign pk sk msg)
            runtime}[i < q] :=
  HasQuery.expectedQueries_eq_sum_tail_probs_of_usesAtMostQueries
    (oa := fun [HasQuery (M × Commit →ₒ Chal) (AddWriterT ℕ m)] =>
      (FiatShamirWithAbort ids hr M maxAttempts).sign pk sk msg)
    (sign_usesAtMostMaxAttemptsQueries ids M hr runtime pk sk msg maxAttempts)

/-- Expected weighted query cost of signing is bounded by the worst-case `maxAttempts • w`
budget whenever every query costs at most `w`. -/
theorem sign_expectedQueryCost_le
    {κ : Type} [MeasurableSpace κ] [AddCommMonoid κ] [PartialOrder κ] [IsOrderedAddMonoid κ]
    [CanonicallyOrderedAdd κ]
    (runtime : QueryImpl (M × Commit →ₒ Chal) m) (pk : Stmt) (sk : Wit) (msg : M)
    (costFn : M × Commit → κ) (w : κ) (val : κ → ENNReal)
    (hcost : ∀ t, costFn t ≤ w) (hval : Monotone val) (hvalMeas : Measurable val)
    (maxAttempts : ℕ) :
    ExpectedQueryCost[
      (FiatShamirWithAbort ids hr M maxAttempts).sign pk sk msg in runtime by costFn using val
    ] ≤ val (maxAttempts • w) :=
  HasQuery.expectedQueryCost_le_of_usesCostAtMost
    (sign_usesWeightedQueryCostAtMost ids M hr runtime pk sk msg costFn w hcost maxAttempts)
    hval hvalMeas

/-- Unit-cost specialization: the expected number of signing queries is at most `maxAttempts`. -/
theorem sign_expectedQueries_le
    (runtime : QueryImpl (M × Commit →ₒ Chal) m) (pk : Stmt) (sk : Wit) (msg : M)
    (maxAttempts : ℕ) :
    ExpectedQueries[
      (FiatShamirWithAbort ids hr M maxAttempts).sign pk sk msg in runtime
    ] ≤ maxAttempts :=
  HasQuery.expectedQueries_le_of_usesAtMostQueries
    (sign_usesAtMostMaxAttemptsQueries ids M hr runtime pk sk msg maxAttempts)

end schemeCost

end expectedCost

end costAccounting

end FiatShamirWithAbort
