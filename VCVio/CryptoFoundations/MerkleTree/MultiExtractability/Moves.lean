/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.MerkleTree.MultiExtractability.ResourceBounds
public import VCVio.CryptoFoundations.MerkleTree.MultiExtractability.OnlineInvariant
public import VCVio.OracleComp.QueryTracking.RandomizedPrefix

/-!
# Adaptive moves with simultaneous checkpoint snapshots

Each move may stop the commitment phase and may publish any list of roots. Every
root in one move sees the same history. The accounting continuation returns
actual checkpoints and claims so resource bounds range over supported executions.
-/

public section

namespace MerkleTreeMultiExtractability

open OracleSpec OracleComp OracleComp.RandomizedPrefix

variable {Cfg D Address Y X : Type} {config : Configuration Cfg Address}

/-- Freeze a list of roots at a cumulative log, retaining all earlier views. -/
@[expose] def ExtractorState.freeze (state : ExtractorState Cfg D Address Y config)
    (log : Log D Y) (roots : List (Cfg × Y)) : ExtractorState Cfg D Address Y config :=
  ⟨log, state.checkpoints ++ roots.map fun r => ⟨r.1, ⟨r.2, log⟩⟩⟩

theorem ExtractorState.freeze_singleton (state : ExtractorState Cfg D Address Y config)
    (log : Log D Y) (tag : Cfg) (root : Y) :
    state.freeze (state.cumulativeLog ++ log) [(tag, root)] =
      state.record tag log root := rfl

theorem ExtractorState.freeze_length (state : ExtractorState Cfg D Address Y config)
    (log : Log D Y) (roots : List (Cfg × Y)) :
    (state.freeze log roots).checkpoints.length = state.checkpoints.length + roots.length := by
  simp [freeze]

theorem ExtractorState.freeze_nodes (state : ExtractorState Cfg D Address Y config)
    (log : Log D Y) (roots : List (Cfg × Y)) :
    (state.freeze log roots).totalNodeBudget =
      state.totalNodeBudget + (roots.map fun r => config.nodeBudget r.1).sum := by
  simp [totalNodeBudget, nodeBudgetOfCheckpoints, freeze, Configuration.nodeBudget,
    Function.comp_def]

theorem ExtractorState.StableAt.freeze [DecidableEq Address] [DecidableEq Y]
    (view : MerkleTreeExtractor.QueryView D Address Y)
    {state : ExtractorState Cfg D Address Y config} {log : Log D Y}
    (h : state.StableAt view log) (roots : List (Cfg × Y)) :
    (state.freeze log roots).StableAt view log := by
  intro tag checkpoint hc
  rcases List.mem_append.mp hc with hprev | hnew
  · exact h tag checkpoint hprev
  · obtain ⟨⟨tag, root⟩, _, heq⟩ := List.mem_map.mp hnew
    cases heq
    rfl

/-- The flag ends commitment after freezing these roots. -/
structure Move (Cfg Y S : Type) where
  /-- Roots to freeze together at the end of the move. -/
  roots : List (Cfg × Y)
  /-- Private state passed to the next move or to opening. -/
  next : S
  /-- When true, start opening immediately after freezing the roots. -/
  stop : Bool

/-- An adaptive strategy on one shared oracle, with private draws at any time. -/
structure MoveAdversary (D Y : Type) (config : Configuration Cfg Address) where
  /-- Private memory of the strategy. -/
  State : Type
  /-- Private memory before the first move. -/
  initial : State
  /-- Choose the next roots and whether to stop, given the round and prior snapshots. -/
  move : ℕ → State → ExtractorState Cfg D Address Y config → Program D Y (Move Cfg Y State)
  /-- Produce claims against the frozen checkpoints. -/
  opening : State → ExtractorState Cfg D Address Y config →
    Program D Y (List (OpeningClaim D Y config))

namespace MoveAdversary

variable (A : MoveAdversary D Y config)

/-- A finite horizon bounds the number of moves. A stopped run adds no padding. -/
@[expose] def play (finish : A.State → ExtractorState Cfg D Address Y config → Program D Y X) :
    ℕ → ℕ → A.State → ExtractorState Cfg D Address Y config → Program D Y X
  | 0, _, u, s => finish u s
  | n + 1, i, u, s =>
    logged (A.move i u s) (fun out log =>
      let next := s.freeze log out.roots
      if out.stop then finish out.next next else play finish n (i + 1) out.next next)
      s.cumulativeLog

/-- Output the final snapshots and opening claims before verification. -/
@[expose] def account (u : A.State) (s : ExtractorState Cfg D Address Y config) :=
  (fun claims => (s, claims)) <$> A.opening u s

/-- Supported executions pay for the actual roots and their actual tree shapes. -/
@[expose] def Within (N c V : ℕ)
    (z : ExtractorState Cfg D Address Y config × List (OpeningClaim D Y config)) : Prop :=
  z.1.totalNodeBudget ≤ N ∧ z.1.checkpoints.length ≤ c ∧ claimsQueryCount z.2 ≤ V

/-- The global hash budget includes opening production. A separate allowance
covers verification of the claims produced on each branch. -/
@[expose] def Bounded (rounds N c V q : ℕ) : Prop :=
  let p := A.play A.account rounds 0 A.initial .empty
  IsQueryBoundP p (·.isRight) q ∧ ∀ z ∈ support p, Within N c V z

variable [DecidableEq Y] (model : MerkleTreeExtractability.NodeQueryModel D Address Y)

/-- The opening log excludes honest verification. -/
@[expose] def finish (u : A.State) (s : ExtractorState Cfg D Address Y config) :
    Program D Y (Transcript Cfg D Address Y config) :=
  logged (A.opening u s) (fun claims suffix => liftComp
    (do
      let attempts ← verifyOpeningClaims model claims
      pure (⟨s, attempts, suffix⟩ : Transcript Cfg D Address Y config))
    (Spec D Y)) []

/-- The program interpreted by the shared lazy random oracle. -/
@[expose] def inner (rounds : ℕ) := A.play (A.finish model) rounds 0 A.initial .empty

end MoveAdversary

/-- A one-root phase is a move with a singleton output and no stop signal. -/
@[expose] def Adversary.toMoves (a : Adversary Cfg D Address Y config) :
    MoveAdversary D Y config where
  State := a.committer.State
  initial := a.committer.initialState
  move i u _ := liftComp (a.committer.commit i u >>= fun z =>
    pure ⟨[(z.1, z.2.1)], z.2.2, false⟩) (Spec D Y)
  opening u s := liftComp (a.opening u s) (Spec D Y)

private theorem logged_bind {Z R : Type} (p : Program D Y X) (k : X → Program D Y Z)
    (f : Z → Log D Y → Program D Y R) (log : Log D Y) :
    logged (p >>= k) f log = logged p (fun x => logged (k x) f) log :=
  congrFun (PFunctor.FreeM.wpFold_bind logStep p k f) log

/-- The mixed game recovers the fixed-phase game before any probability
interpretation, including the ordered suffix of the opening. -/
theorem Adversary.toMoves_inner [DecidableEq Y] (a : Adversary Cfg D Address Y config)
    (model : MerkleTreeExtractability.NodeQueryModel D Address Y) (rounds : ℕ) :
    a.toMoves.inner model rounds =
      liftComp (extractabilityInner model config rounds a) (Spec D Y) := by
  let finish := fun (u : a.committer.State) (s : ExtractorState Cfg D Address Y config) =>
    (a.opening u s).withQueryLog >>= fun z => do
      let attempts ← verifyOpeningClaims model z.1
      pure (⟨s, attempts, z.2⟩ : Transcript Cfg D Address Y config)
  suffices ∀ n i (u : a.committer.State) s, a.toMoves.play (a.toMoves.finish model) n i u s =
      liftComp (a.committer.runCommitments n i u s >>= fun z => finish z.1 z.2)
        (Spec D Y) from this rounds 0 _ _
  intro n
  induction n with
  | zero =>
    intro i u s
    erw [MoveAdversary.play]
    simp only [SequentialCommitter.runCommitments, pure_bind]
    unfold MoveAdversary.finish
    exact (logged_liftComp (a.opening u s)
      (fun claims suffix => do
        let attempts ← verifyOpeningClaims model claims
        pure (⟨s, attempts, suffix⟩ : Transcript Cfg D Address Y config)) []).trans
      (by simp [finish])
  | succ n ih =>
    intro i u s
    erw [MoveAdversary.play]
    simp only [SequentialCommitter.runCommitments, bind_assoc]
    let f := fun (z : Cfg × Y × a.committer.State) (l : Log D Y) =>
      a.committer.runCommitments n (i + 1) z.2.2 (s.recordCumulative z.1 l z.2.1) >>=
        fun r => finish r.1 r.2
    refine Eq.trans ?_ (logged_liftComp (a.committer.commit i u) f s.cumulativeLog)
    change logged (liftComp (a.committer.commit i u >>= fun z =>
      pure (⟨[(z.1, z.2.1)], z.2.2, false⟩ : Move Cfg Y a.committer.State)) (Spec D Y)) _ _ = _
    erw [liftComp_bind, logged_bind]
    refine congrArg (fun k =>
      logged (liftComp (a.committer.commit i u) (Spec D Y)) k s.cumulativeLog) ?_
    funext z l
    erw [liftComp_pure, logged_pure]
    exact ih (i + 1) z.2.2 (s.recordCumulative z.1 l z.2.1)

/-- Every supported segment reaches a continuation with a log extending its input. -/
theorem mem_support_logged {Z : Type} (p : Program D Y X)
    (f : X → Log D Y → Program D Y Z) (log : Log D Y) {z : Z}
    (hz : z ∈ support (logged p f log)) :
    ∃ x l, log <+: l ∧ z ∈ support (f x l) := by
  induction p using OracleComp.inductionOn generalizing log with
  | pure x => exact ⟨x, log, List.prefix_refl _, hz⟩
  | query_bind t k ih =>
    cases t with
    | inl n =>
      rw [logged_coin, mem_support_bind_iff] at hz
      obtain ⟨b, _, hb⟩ := hz
      exact ih b log hb
    | inr t =>
      rw [logged_hash, mem_support_bind_iff] at hz
      obtain ⟨b, _, hb⟩ := hz
      obtain ⟨x, l, h, hx⟩ := ih b _ hb
      exact ⟨x, l, (List.prefix_append _ _).trans h, hx⟩

/-- Remaining moves preserve the log prefix and can only increase resource use. -/
theorem MoveAdversary.play_account_mono (A : MoveAdversary D Y config)
    (n i : ℕ) (u : A.State) (s : ExtractorState Cfg D Address Y config)
    {z : ExtractorState Cfg D Address Y config × List (OpeningClaim D Y config)}
    (hz : z ∈ support (A.play A.account n i u s)) :
    s.cumulativeLog <+: z.1.cumulativeLog ∧ s.totalNodeBudget ≤ z.1.totalNodeBudget ∧
      s.checkpoints.length ≤ z.1.checkpoints.length := by
  have done (u : A.State) (s : ExtractorState Cfg D Address Y config)
      (h : z ∈ support (A.account u s)) : z.1 = s := by
    rw [account, support_map] at h
    obtain ⟨_, _, rfl⟩ := h
    rfl
  induction n generalizing i u s with
  | zero =>
    rw [play] at hz
    rw [done u s hz]
    exact ⟨List.prefix_refl _, le_rfl, le_rfl⟩
  | succ n ih =>
    rw [play] at hz
    obtain ⟨out, log, hlog, h⟩ := mem_support_logged _ _ _ hz
    dsimp only at h
    have hnext : log <+: z.1.cumulativeLog ∧
        (s.freeze log out.roots).totalNodeBudget ≤ z.1.totalNodeBudget ∧
        (s.freeze log out.roots).checkpoints.length ≤ z.1.checkpoints.length := by
      split at h
      · rw [done _ _ h]
        exact ⟨List.prefix_refl _, le_rfl, le_rfl⟩
      · exact ih _ _ _ h
    rw [ExtractorState.freeze_nodes, ExtractorState.freeze_length] at hnext
    exact ⟨hlog.trans hnext.1, (Nat.le_add_right _ _).trans hnext.2.1,
      (Nat.le_add_right _ _).trans hnext.2.2⟩

end MerkleTreeMultiExtractability
