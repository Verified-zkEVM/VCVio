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

This file proves that one-time IND-CPA security implies multi-query IND-CPA security with a loss
of a factor `q`, the bound on the adversary's left-or-right (LR) queries. It uses the hybrids
`AsymmEncAlg.IND_CPA_LR_hybrid` of `AsymmEncAlg/INDCPA/Oracle.lean`: hybrid `i` encrypts the left
message for the first `i` fresh pairs (pairs the LR oracle has not seen before) and the right
message for the rest.

For each `k`, the step adversary `AsymmEncAlg.IND_CPA_stepAdversary adversary k` is a one-time
adversary that runs the multi-query adversary. It answers the first `k` fresh pairs by encrypting
the left message, and repeated pairs from its cache. At the next fresh pair it stops and submits
that pair as its one-time challenge. It answers that pair with the challenge ciphertext, answers
all later fresh pairs by encrypting the right message, and outputs the adversary's guess. Its
experiments at bits `true` and `false` have the distributions of hybrids `k + 1` and `k`. For an
adversary with at most `q` LR queries, hybrids `q` and `0` have the distributions of the two
fixed-bit experiments of the multi-query game. Summing the distances between adjacent hybrids over
`k < q` gives the bound.

## Main definitions

* `AsymmEncAlg.IND_CPA_stepAdversary`: the one-time adversary that embeds its challenge at the
  `(k + 1)`-th fresh LR pair.

## Main statements

* `AsymmEncAlg.IND_CPA_OneTime_Advantage_stepAdversary`: the one-time advantage of the step
  adversary for `k` is the distance between hybrids `k + 1` and `k`.
* `AsymmEncAlg.IND_CPA_Advantage_le_sum_oneTime_stepAdversary`: for an adversary with at most
  `q` LR queries, the multi-query advantage is at most the sum of the one-time advantages of the
  step adversaries for `k < q`.
* `AsymmEncAlg.IND_CPA_Advantage_le_mul_of_stepAdversary_bound`,
  `AsymmEncAlg.IND_CPA_Advantage_le_mul_of_oneTime_bound`: the same bound as `q * ε` when each
  one-time advantage is at most `ε`.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal

universe u v w

namespace AsymmEncAlg

variable {M PK SK C : Type}

section MultiQueryToOneTime

variable [DecidableEq M]
variable {encAlg' : AsymmEncAlg ProbComp M PK SK C}

/-- Result of the prefix simulation `IND_CPA_stepPrefix`. Either the adversary finished with
result `a` (`done a`), or the simulation stopped at the target fresh LR query (`paused mm cont`),
with the queried pair `mm` and the continuation `cont` that waits for its ciphertext. -/
inductive IND_CPA_StepResult (α : Type)
  | done (a : α) : IND_CPA_StepResult α
  | paused (mm : M × M) (cont : C → OracleComp encAlg'.IND_CPA_oracleSpec α) :
      IND_CPA_StepResult α

/-- Prefix simulation for the step adversary. Starting from a state whose counter reads `n ≤ k`,
it answers uniform-sampling queries by sampling, repeated LR pairs from the cache, and the next
`k - n` fresh LR pairs by encrypting the left message. It stops at the following fresh pair and
returns that pair with the continuation. -/
def IND_CPA_stepPrefix (pk : PK) (k : ℕ) {α : Type} :
    OracleComp encAlg'.IND_CPA_oracleSpec α →
      StateT encAlg'.IND_CPA_CountedState ProbComp (IND_CPA_StepResult (encAlg' := encAlg') α) :=
  OracleComp.construct
    (C := fun (_ : OracleComp encAlg'.IND_CPA_oracleSpec α) =>
      StateT encAlg'.IND_CPA_CountedState ProbComp
        (IND_CPA_StepResult (encAlg' := encAlg') α))
    (fun a => pure (.done a))
    (fun t oa rec =>
      match t with
      | .inl tu => do rec (←$[0..tu])
      | .inr mm =>
          do
            let st ← get
            match st.1 mm with
            | some c => rec c
            | none =>
                if st.2 < k then
                  let c ← encAlg'.encrypt pk mm.1
                  let cache' := st.1.cacheQuery mm c
                  set (cache', st.2 + 1)
                  rec c
                else
                  pure (.paused mm oa))

/-- State passed by the step adversary from its message choice to its guess. It is `done guess`
when the multi-query adversary finished with `guess` before reaching the target fresh query.
Otherwise it is `paused pk mm st cont`: the public key, the target pair, the cache and counter,
and the continuation that waits for the challenge ciphertext. -/
inductive IND_CPA_StepState
  | done (guess : Bool) : IND_CPA_StepState
  | paused (pk : PK) (mm : M × M) (st : encAlg'.IND_CPA_CountedState)
      (cont : C → OracleComp encAlg'.IND_CPA_oracleSpec Bool) : IND_CPA_StepState

/-- The one-time adversary that embeds its challenge at the `(k + 1)`-th fresh LR pair of the
multi-query adversary. `chooseMessages pk` runs `IND_CPA_stepPrefix` on `adversary pk`: it
encrypts the left message for the first `k` fresh pairs and outputs the next fresh pair as its
challenge messages. `distinguish` caches the challenge ciphertext for that pair and continues with
`IND_CPA_queryImpl_hybridLR_counted pk k`, which encrypts the right message for every later fresh
pair. If the adversary finishes before a `(k + 1)`-th fresh pair, the step adversary outputs the
pair `(default, default)` and then the adversary's guess. -/
def IND_CPA_stepAdversary [Inhabited M] (adversary : encAlg'.IND_CPA_Adversary) (k : ℕ) :
    IND_CPA_OneTime_Adversary encAlg' where
  State := IND_CPA_StepState (encAlg' := encAlg')
  chooseMessages pk := do
    let ⟨res, st⟩ ← (IND_CPA_stepPrefix (encAlg' := encAlg') pk k (adversary pk)).run (∅, 0)
    match res with
    | .done guess => pure (default, default, .done guess)
    | .paused mm cont => pure (mm.1, mm.2, .paused pk mm st cont)
  distinguish state c := do
    match state with
    | .done guess => pure guess
    | .paused pk mm st cont =>
        let st' := (st.1.cacheQuery mm c, st.2 + 1)
        (simulateQ (encAlg'.IND_CPA_queryImpl_hybridLR_counted pk k) (cont c)).run' st'

/-- Unfold `IND_CPA_stepPrefix` on a pure computation. -/
private lemma IND_CPA_stepPrefix_pure (pk : PK) (k : ℕ) {α : Type} (a : α) :
    IND_CPA_stepPrefix (encAlg' := encAlg') pk k (pure a) = pure (.done a) := rfl

/-- Unfold `IND_CPA_stepPrefix` through a query to the uniform side of the oracle spec. -/
private lemma IND_CPA_stepPrefix_query_inl (pk : PK) (k : ℕ) {α : Type} (tu : unifSpec.Domain)
    (mx : encAlg'.IND_CPA_oracleSpec.Range (Sum.inl tu) →
      OracleComp encAlg'.IND_CPA_oracleSpec α) :
    IND_CPA_stepPrefix (encAlg' := encAlg') pk k
        (encAlg'.IND_CPA_oracleSpec.query (Sum.inl tu) >>= mx) =
      (do
        let u ← $[0..tu]
        IND_CPA_stepPrefix (encAlg' := encAlg') pk k (mx u)) := rfl

/-- Unfold `IND_CPA_stepPrefix` through an LR challenge query. -/
private lemma IND_CPA_stepPrefix_query_inr (pk : PK) (k : ℕ) {α : Type} (mm : M × M)
    (mx : encAlg'.IND_CPA_oracleSpec.Range (Sum.inr mm) →
      OracleComp encAlg'.IND_CPA_oracleSpec α) :
    IND_CPA_stepPrefix (encAlg' := encAlg') pk k
        (encAlg'.IND_CPA_oracleSpec.query (Sum.inr mm) >>= mx) =
      (do
        let st ← get
        match st.1 mm with
        | some c =>
            IND_CPA_stepPrefix (encAlg' := encAlg') pk k (mx c)
        | none =>
            if st.2 < k then do
              let c ← (encAlg'.encrypt pk mm.1)
              let cache' := st.1.cacheQuery mm c
              set (cache', st.2 + 1)
              IND_CPA_stepPrefix (encAlg' := encAlg') pk k (mx c)
            else
              pure (.paused mm mx)) := rfl

/-- Once the counter has already crossed `k`, the `k` and `k + 1` counted hybrids agree. -/
private lemma IND_CPA_hybridLR_counted_run'_evalDist_eq_above (pk : PK) (k : ℕ) {α : Type}
    (oa : OracleComp encAlg'.IND_CPA_oracleSpec α)
    (st : encAlg'.IND_CPA_CountedState) (hst : k + 1 ≤ st.2) :
    letI : MeasurableSpace α := ⊤
    𝒟[(simulateQ (encAlg'.IND_CPA_queryImpl_hybridLR_counted pk k) oa).run' st] =
      𝒟[(simulateQ (encAlg'.IND_CPA_queryImpl_hybridLR_counted pk (k + 1)) oa).run' st] := by
  let : MeasurableSpace α := ⊤
  simp only [StateT.run']
  exact OracleComp.ProgramLogic.Relational.evalDist_eq_of_relTriple_eqRel <|
    OracleComp.ProgramLogic.Relational.relTriple_map <|
      OracleComp.ProgramLogic.Relational.relTriple_post_mono
        (OracleComp.ProgramLogic.Relational.relTriple_simulateQ_run_eqRel_of_impl_eq_preservesInv
          (impl₁ := encAlg'.IND_CPA_queryImpl_hybridLR_counted pk k)
          (impl₂ := encAlg'.IND_CPA_queryImpl_hybridLR_counted pk (k + 1))
          (Inv := fun s => k + 1 ≤ s.2) (oa := oa)
          (himpl_eq := IND_CPA_hybridLR_counted_run_eq_of_le (encAlg' := encAlg') pk k)
          (hpres₂ := fun t s hs z hz => by
            have := IND_CPA_hybridLR_counted_counter_le (encAlg' := encAlg') pk (k + 1) t s z hz
            omega)
          (s := st) (hs := hst))
        fun _ _ h => congrArg Prod.fst h

/-- Once the counter has already crossed `k`, the `k` and `if branch then k + 1 else k` counted
hybrids agree: when `branch` selects the higher index this is the adjacent-hybrid step, otherwise
both indices coincide. -/
private lemma IND_CPA_hybridLR_counted_run'_evalDist_eq_branch (pk : PK) (k : ℕ) (branch : Bool)
    {α : Type} (oa : OracleComp encAlg'.IND_CPA_oracleSpec α)
    (st : encAlg'.IND_CPA_CountedState) (hst : k + 1 ≤ st.2) :
    letI : MeasurableSpace α := ⊤
    𝒟[(simulateQ (encAlg'.IND_CPA_queryImpl_hybridLR_counted pk k) oa).run' st] =
      𝒟[(simulateQ (encAlg'.IND_CPA_queryImpl_hybridLR_counted pk (if branch then k + 1 else k))
          oa).run' st] := by
  cases branch
  · rfl
  · exact IND_CPA_hybridLR_counted_run'_evalDist_eq_above (encAlg' := encAlg') pk k oa st hst

/-- Unfold one counted LR hybrid step on a uniform query, exposing the uniform sample followed by
the continuation run on the unchanged counted state. -/
private lemma IND_CPA_queryImpl_hybridLR_counted_run'_inl (pk : PK) (leftUntil : ℕ) {α : Type}
    (tu : unifSpec.Domain)
    (oa : encAlg'.IND_CPA_oracleSpec.Range (.inl tu) → OracleComp encAlg'.IND_CPA_oracleSpec α)
    (st : encAlg'.IND_CPA_CountedState) :
    (simulateQ (encAlg'.IND_CPA_queryImpl_hybridLR_counted pk leftUntil)
        (encAlg'.IND_CPA_oracleSpec.query (.inl tu) >>= oa)).run' st =
      (do
        let u ← ($ᵗ (unifSpec.Range tu) : ProbComp (unifSpec.Range tu))
        (simulateQ (encAlg'.IND_CPA_queryImpl_hybridLR_counted pk leftUntil) (oa u)).run' st) := by
  have hrun :
      (simulateQ (encAlg'.IND_CPA_queryImpl_hybridLR_counted pk leftUntil)
          (encAlg'.IND_CPA_oracleSpec.query (.inl tu) >>= oa)).run st =
        (($ᵗ (unifSpec.Range tu) : ProbComp (unifSpec.Range tu)) >>= fun u =>
          (simulateQ (encAlg'.IND_CPA_queryImpl_hybridLR_counted pk leftUntil) (oa u)).run st) := by
    rw [simulateQ_query_bind, StateT.run_bind]
    change
      (($ᵗ (unifSpec.Range tu) :
          StateT encAlg'.IND_CPA_CountedState ProbComp (unifSpec.Range tu)).run st >>= fun p =>
        (simulateQ (encAlg'.IND_CPA_queryImpl_hybridLR_counted pk leftUntil) (oa p.1)).run p.2) = _
    rw [StateT.run_liftM]
    simp
  rw [StateT.run'_eq, hrun]
  simp [StateT.run'_eq]

/-- Unfold one counted LR hybrid step on a fresh (cache-miss) LR query, exposing the encryption
of the selected branch followed by the continuation run on the incremented cache. -/
private lemma IND_CPA_queryImpl_hybridLR_counted_run'_inr_none (pk : PK) (leftUntil : ℕ) {α : Type}
    (mm : M × M) (oa : C → OracleComp encAlg'.IND_CPA_oracleSpec α)
    (st : encAlg'.IND_CPA_CountedState) (hcache : st.1 mm = none) :
    (simulateQ (encAlg'.IND_CPA_queryImpl_hybridLR_counted pk leftUntil)
        (encAlg'.IND_CPA_oracleSpec.query (.inr mm) >>= oa)).run' st =
      (do
        let c ← encAlg'.encrypt pk (if st.2 < leftUntil then mm.1 else mm.2)
        (simulateQ (encAlg'.IND_CPA_queryImpl_hybridLR_counted pk leftUntil)
          (oa c)).run' (st.1.cacheQuery mm c, st.2 + 1)) := by
  change encAlg'.IND_CPA_oracleSpec.Range (.inr mm) →
    OracleComp encAlg'.IND_CPA_oracleSpec α at oa
  have hrun :
      (simulateQ (encAlg'.IND_CPA_queryImpl_hybridLR_counted pk leftUntil)
          (encAlg'.IND_CPA_oracleSpec.query (.inr mm) >>= oa)).run st =
        (do
          let c ← encAlg'.encrypt pk (if st.2 < leftUntil then mm.1 else mm.2)
          (simulateQ (encAlg'.IND_CPA_queryImpl_hybridLR_counted pk leftUntil)
            (oa c)).run (st.1.cacheQuery mm c, st.2 + 1)) := by
    rw [simulateQ_query_bind, StateT.run_bind]
    change
      ((encAlg'.IND_CPA_hybridChallengeOracleLR_counted pk leftUntil mm).run st >>= fun u =>
        (simulateQ (encAlg'.IND_CPA_queryImpl_hybridLR_counted pk leftUntil) (oa u.1)).run u.2) = _
    rw [IND_CPA_hybridChallengeOracleLR_counted_run_none (encAlg' := encAlg') pk leftUntil mm st
      hcache]
    simp
  rw [StateT.run'_eq, hrun]
  simp [StateT.run'_eq]

/-- Unfold one counted LR hybrid step on a cached (cache-hit) LR query: the cache is reused and the
continuation runs unchanged on the same state. -/
private lemma IND_CPA_queryImpl_hybridLR_counted_run'_inr_some (pk : PK) (leftUntil : ℕ) {α : Type}
    (mm : M × M) (c : C) (oa : C → OracleComp encAlg'.IND_CPA_oracleSpec α)
    (st : encAlg'.IND_CPA_CountedState) (hcache : st.1 mm = some c) :
    (simulateQ (encAlg'.IND_CPA_queryImpl_hybridLR_counted pk leftUntil)
        (encAlg'.IND_CPA_oracleSpec.query (.inr mm) >>= oa)).run' st =
      (simulateQ (encAlg'.IND_CPA_queryImpl_hybridLR_counted pk leftUntil) (oa c)).run' st := by
  change encAlg'.IND_CPA_oracleSpec.Range (.inr mm) →
    OracleComp encAlg'.IND_CPA_oracleSpec α at oa
  have hrun :
      (simulateQ (encAlg'.IND_CPA_queryImpl_hybridLR_counted pk leftUntil)
          (encAlg'.IND_CPA_oracleSpec.query (.inr mm) >>= oa)).run st =
        (simulateQ (encAlg'.IND_CPA_queryImpl_hybridLR_counted pk leftUntil) (oa c)).run st := by
    rw [simulateQ_query_bind, StateT.run_bind]
    change
      ((encAlg'.IND_CPA_hybridChallengeOracleLR_counted pk leftUntil mm).run st >>= fun u =>
        (simulateQ (encAlg'.IND_CPA_queryImpl_hybridLR_counted pk leftUntil) (oa u.1)).run u.2) = _
    rw [IND_CPA_hybridChallengeOracleLR_counted_run_some (encAlg' := encAlg') pk leftUntil mm c st
      hcache]
    rfl
  rw [StateT.run'_eq, hrun]
  simp [StateT.run'_eq]

/-- From a state whose counter is at most `k`: running the prefix simulation, then answering the
paused query by encrypting the left message (`branch = true`) or the right one
(`branch = false`) and continuing with hybrid `k`, has the same distribution as hybrid `k + 1`
(`branch = true`) or hybrid `k` (`branch = false`). This is
the main step in the proof that the step adversary's experiments are adjacent hybrids. -/
private lemma IND_CPA_stepPrefix_resume_eq_hybridLR (pk : PK) (k : ℕ) (branch : Bool) {α : Type}
    (oa : OracleComp encAlg'.IND_CPA_oracleSpec α)
    (st : encAlg'.IND_CPA_CountedState) (hst : st.2 ≤ k) :
    letI : MeasurableSpace α := ⊤
    𝒟[(do
        let ⟨res, st'⟩ ← (IND_CPA_stepPrefix (encAlg' := encAlg') pk k oa).run st
        match res with
        | .done a => pure a
        | .paused mm cont =>
            let c ← encAlg'.encrypt pk (if branch then mm.1 else mm.2)
            let st'' := (st'.1.cacheQuery mm c, st'.2 + 1)
            (simulateQ (encAlg'.IND_CPA_queryImpl_hybridLR_counted pk k) (cont c)).run' st'')] =
      𝒟[(simulateQ
            (encAlg'.IND_CPA_queryImpl_hybridLR_counted pk (if branch then k + 1 else k))
            oa).run' st] := by
  let : MeasurableSpace α := ⊤
  revert st hst
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro st hst
      simp [IND_CPA_stepPrefix_pure]
  | query_bind t oa ih =>
      intro st hst
      cases t with
      | inl tu =>
          rw [IND_CPA_stepPrefix_query_inl, IND_CPA_queryImpl_hybridLR_counted_run'_inl
            (encAlg' := encAlg') pk (if branch then k + 1 else k) tu oa st]
          simp only [StateT.run_bind, StateT.run_liftM, bind_assoc, pure_bind]
          exact evalDist_bind_congr _ _ _ fun u => ih u st hst
      | inr mm =>
          rcases hcache : st.1 mm with _ | c
          · by_cases hlt : st.2 < k
            · rw [IND_CPA_stepPrefix_query_inr]
              simp only [hcache, hlt, StateT.run_bind, StateT.run_get, StateT.run_set,
                ↓reduceIte, pure_bind, bind_assoc, StateT.run_liftM]
              rw [IND_CPA_queryImpl_hybridLR_counted_run'_inr_none (encAlg' := encAlg') pk
                  (if branch then k + 1 else k) mm oa st hcache,
                ite_eq_left (show st.2 < if branch then k + 1 else k by cases branch <;> simp_all)]
              exact evalDist_bind_congr _ _ _ fun c =>
                ih c (st.1.cacheQuery mm c, st.2 + 1) (by omega)
            · have hEq : st.2 = k := by omega
              rw [IND_CPA_stepPrefix_query_inr]
              simp only [hcache, hlt, StateT.run_bind, StateT.run_get, StateT.run_pure,
                ite_false, pure_bind]
              rw [IND_CPA_queryImpl_hybridLR_counted_run'_inr_none (encAlg' := encAlg') pk
                  (if branch then k + 1 else k) mm oa st hcache,
                show (if st.2 < if branch then k + 1 else k then mm.1 else mm.2) =
                  (if branch then mm.1 else mm.2) by cases branch <;> simp [hEq]]
              exact evalDist_bind_congr _ _ _ fun c =>
                IND_CPA_hybridLR_counted_run'_evalDist_eq_branch (encAlg' := encAlg') pk k branch
                  (oa c) (st.1.cacheQuery mm c, st.2 + 1) (by omega)
          · rw [IND_CPA_stepPrefix_query_inr]
            simp only [hcache, StateT.run_bind, StateT.run_get, pure_bind]
            rw [IND_CPA_queryImpl_hybridLR_counted_run'_inr_some (encAlg' := encAlg') pk
              (if branch then k + 1 else k) mm c oa st hcache]
            exact ih c st hst

/-- The fixed-branch one-time IND-CPA experiment of the extracted step adversary is an adjacent
LR hybrid: hybrid `k + 1` on the branch that encrypts the first message, hybrid `k` on the other. -/
private lemma evalDist_IND_CPA_OneTime_Experiment_stepAdversary [Inhabited M]
    (adversary : encAlg'.IND_CPA_Adversary) (k : ℕ) (bit : Bool) :
    𝒟[IND_CPA_OneTime_Experiment (IND_CPA_stepAdversary (encAlg' := encAlg') adversary k) bit] =
      𝒟[encAlg'.IND_CPA_LR_hybrid adversary (if bit then k + 1 else k)] := by
  unfold IND_CPA_OneTime_Experiment IND_CPA_LR_hybrid
  refine evalDist_bind_congr _ _ _ fun ⟨pk, _sk⟩ => ?_
  have hresume := IND_CPA_stepPrefix_resume_eq_hybridLR (encAlg' := encAlg')
    pk k bit (adversary pk) (∅, 0) (Nat.zero_le k)
  dsimp at hresume
  refine Eq.trans ?_ (EvalDistEq.of_evalDist_eq hresume).evalDist_eq
  simp only [IND_CPA_stepAdversary, monad_norm]
  refine evalDist_bind_congr _ _ _ fun ⟨res, _st⟩ => ?_
  cases res
  · simp
  · simp [map_eq_bind_pure_comp]

end MultiQueryToOneTime

section MultiQueryHybridLift

variable [DecidableEq M]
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

/-- One-time to multi-query lift: the IND-CPA advantage of an adversary making at most `q` LR
queries, repeated pairs included, is at most the sum over `k < q` of the one-time advantages of
the step adversaries `IND_CPA_stepAdversary adversary k`. -/
theorem IND_CPA_Advantage_le_sum_oneTime_stepAdversary [Inhabited M]
    (adversary : encAlg'.IND_CPA_Adversary) (q : ℕ)
    (hq : adversary.MakesAtMostQueries q) :
    IND_CPA_Advantage (encAlg := encAlg') adversary ≤
      ∑ k ∈ Finset.range q, IND_CPA_OneTime_Advantage encAlg' ProbCompRuntime.probComp
        (IND_CPA_stepAdversary (encAlg' := encAlg') adversary k) := by
  have hleft := encAlg'.IND_CPA_LR_hybrid_q_evalDist_eq_left_of_MakesAtMostQueries adversary q hq
  have hright := encAlg'.IND_CPA_LR_hybrid_zero_evalDist_eq_right adversary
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
