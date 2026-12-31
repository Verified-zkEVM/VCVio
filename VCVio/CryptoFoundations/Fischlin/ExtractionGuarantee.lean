/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Oleksandr Vovkotrub
-/

module

public import VCVio.CryptoFoundations.Fischlin.ExtractionCost
public import VCVio.CryptoFoundations.Fischlin.KnowledgeSoundness.Induction
public import VCVio.EvalDist.ProbabilityNotation

/-!
# Acceptance and witness recovery for Fischlin

The joint execution retains both the actual verifier verdict and the witness returned by
`onlineExtract`. Its bad projection is the existing knowledge-soundness experiment, so the
checked bad-event bound gives a lower bound on recovery by that particular extractor.
The statement and message are fixed before the prover starts, the random oracle starts empty,
and the extractor receives only the prover's pre-verification query log.

`loggedProverRun` is that run of the prover. A prover making at most `Q` random-oracle queries
leaves a log of at most `Q` records on it (`loggedProverRun_log_length_le`), so the priced
extractor `onlineExtractProg` runs within
`ρ · Q · (t_stmt + ρ · t_commit + t_rep + t_verify + t_chal) + t_extract` on every such run.
`onlineExtract_runningTime_and_success` states this bound together with the recovery bound.
-/

public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Fischlin

section LoggedRun

variable {Stmt Commit Chal Resp : Type} (ρ b : ℕ) (M : Type)

/-- A logged run of the hash oracle beside passed-through uniform sampling logs at most as many
entries as the program makes hash queries. -/
private theorem log_length_le_of_mem_support_run_run {ι : Type} {hashSpec : OracleSpec ι}
    {σ α : Type} (so : QueryImpl hashSpec (StateT σ ProbComp))
    (oa : OracleComp (unifSpec + hashSpec) α) {Q : ℕ}
    (hQ : OracleComp.IsQueryBoundP oa (· matches .inr _) Q) (s : σ)
    {z : (α × QueryLog hashSpec) × σ}
    (hz : z ∈ support ((simulateQ (unifSpec.passthrough + so.withLogging) oa).run.run s)) :
    z.1.2.length ≤ Q := by
  let impl : QueryImpl (unifSpec + hashSpec) (WriterT (QueryLog hashSpec) (StateT σ ProbComp)) :=
    unifSpec.passthrough + so.withLogging
  have hunif (i : ℕ) (s : σ) : (impl (.inl i)).run.run s =
      (fun u => ((u, ∅), s)) <$> (unifSpec.query i : ProbComp _) := rfl
  have hhash (j : ι) (s : σ) : (impl (.inr j)).run.run s =
      (fun v => ((v.1, [⟨j, v.1⟩]), v.2)) <$> (so j).run s := by
    simp [impl]
  have hz' : (z.1.1, z.2, z.1.2) ∈
      support ((simulateQ ⟨fun t => WriterT.appendToState (impl t)⟩ oa).run (s, ∅)) := by
    rw [← OracleComp.writerToState_simulateQ]
    simp only [WriterT.appendToState, StateT.run_mk, support_map]
    exact ⟨z, hz, by simp⟩
  have h := hQ.cost_le_of_mem_support_run_simulateQ (fun st => st.2.length) ?_ ?_ (s, ∅) _ hz'
  · simpa using h
  all_goals
    rintro (i | j) ht st y hy <;>
      simp only [WriterT.appendToState, StateT.run_mk, hunif, hhash, Functor.map_map,
        support_map] at hy ht <;>
      obtain ⟨_, _, rfl⟩ := hy <;> simp_all

variable [DecidableEq Stmt] [DecidableEq Commit] [DecidableEq Chal] [DecidableEq Resp]
  [DecidableEq M]

/-- Run the prover against the lazily sampled random oracle from the empty cache, logging its
random-oracle queries. The result keeps the proof, the log and the final cache. -/
@[expose]
def loggedProverRun (adv : KnowledgeSoundnessAdversary (Stmt := Stmt)
    (Commit := Commit) (Chal := Chal) (Resp := Resp) ρ b M) (x : Stmt) (msg : M) :
    ProbComp ((FischlinProof Commit Chal Resp ρ ×
      QueryLog (fischlinROSpec Stmt Commit Chal Resp ρ b M)) ×
        (fischlinROSpec Stmt Commit Chal Resp ρ b M).QueryCache) :=
  let roSpec := fischlinROSpec Stmt Commit Chal Resp ρ b M
  let ro : QueryImpl roSpec (StateT roSpec.QueryCache ProbComp) := randomOracle
  (simulateQ (unifSpec.passthrough + ro.withLogging) (adv.run x msg)).run.run ∅

/-- **The log is no longer than the query bound.** On every run of the logged prover, a prover
making at most `Q` random-oracle queries leaves a log of at most `Q` records. -/
theorem loggedProverRun_log_length_le (adv : KnowledgeSoundnessAdversary ρ b M) {Q : ℕ}
    {x : Stmt} {msg : M} (hQ : ROQueryBound ρ b M (adv.run x msg) Q)
    {z : (FischlinProof Commit Chal Resp ρ ×
      QueryLog (fischlinROSpec Stmt Commit Chal Resp ρ b M)) ×
        (fischlinROSpec Stmt Commit Chal Resp ρ b M).QueryCache}
    (hz : z ∈ support (loggedProverRun ρ b M adv x msg)) :
    z.1.2.length ≤ Q :=
  log_length_le_of_mem_support_run_run _ (adv.run x msg)
    ((OracleComp.isQueryBoundP_congr_pred fun t => by cases t <;> exact Iff.rfl).mp hQ) ∅ hz

end LoggedRun

variable {Stmt Wit Commit PrvState Chal Resp : Type} {rel : Stmt → Wit → Bool}
variable [DecidableEq Stmt] [DecidableEq Commit] [DecidableEq Chal] [DecidableEq Resp]
  [FinEnum Chal] [Inhabited Chal] [Inhabited Resp]
variable (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel)
  (hr : GenerableRelation Stmt Wit rel) (ρ b S : ℕ) (M : Type) [DecidableEq M]

/-- Run the prover, verify with the continuing oracle, then extract from the pre-verification
log. The result retains the verdict and the actual optional witness. -/
@[expose]
def knowledgeRun (adv : KnowledgeSoundnessAdversary (Stmt := Stmt)
    (Commit := Commit) (Chal := Chal) (Resp := Resp) ρ b M)
    (x : Stmt) (msg : M) : ProbComp (Bool × Option Wit) := do
  let roSpec := fischlinROSpec Stmt Commit Chal Resp ρ b M
  let ro : QueryImpl roSpec (StateT roSpec.QueryCache ProbComp) := randomOracle
  let ((π, roLog), cache) ← loggedProverRun ρ b M adv x msg
  let (verified, _) ← (simulateQ (unifSpec.passthrough + ro)
    ((Fischlin (m := OracleComp (unifSpec + roSpec)) σ hr ρ b S M).verify x msg π)).run cache
  let extracted ← onlineExtract σ ρ b M x π roLog
  return (verified, extracted)

/-- The bad projection of the joint run is exactly the existing soundness experiment. -/
theorem knowledgeRun_bad (adv : KnowledgeSoundnessAdversary ρ b M) (x : Stmt) (msg : M) :
    (fun z : Bool × Option Wit => z.1 && !(z.2.any (rel x))) <$>
        knowledgeRun σ hr ρ b S M adv x msg =
      knowledgeSoundnessExperiment σ hr ρ b S M adv.run x msg := by
  simp only [knowledgeRun, knowledgeSoundnessExperiment, knowledgeSoundnessExperimentWith,
    map_bind, map_pure]
  rfl

/-- The actual online extractor recovers a valid witness with probability at least acceptance
minus the single-proof knowledge error. -/
theorem extraction_success_ge_acceptance_sub_error
    (hss : σ.SpeciallySound) (hur : σ.UniqueResponses)
    (adv : KnowledgeSoundnessAdversary ρ b M) (Q : ℕ) (hρ : 0 < ρ)
    (hQ : ∀ x msg, ROQueryBound ρ b M (adv.run x msg) Q) (x : Stmt) (msg : M) :
    Pr{let z ← knowledgeRun σ hr ρ b S M adv x msg}[z.1 = true] -
        knowledgeSoundnessError Q ρ b S ≤
      Pr{let z ← knowledgeRun σ hr ρ b S M adv x msg}[z.2.any (rel x) = true] := by
  rw [tsub_le_iff_right]
  refine (prEvent_le_prEvent_add_prEvent_and_not _ _ (·.2.any (rel x) = true)).trans
    (add_le_add_right ?_ _)
  convert knowledgeSoundness σ hr ρ b S M hss hur adv Q hρ hQ x msg using 1
  rw [← knowledgeRun_bad, ← prEvent_eq_evalDist_singleton, prEvent_map]
  simp [Bool.not_eq_true]

/-- **Fischlin's online extractor: running time and success.** Fix a price for each primitive
operation of the extractor (`OnlineExtractPrices`). For a prover making at most `Q`
random-oracle queries, at a fixed statement and message:

* the priced program `onlineExtractProg` is the extractor of the run: answering its requests with
  the actual comparisons and the Σ-protocol's verifier and extractor gives `onlineExtract`;
* on every run of the prover, the extractor on that run's proof and log costs at most
  `t_K = ρ · Q · (t_stmt + ρ · t_commit + t_rep + t_verify + t_chal) + t_extract`;
* on the same runs, the extractor recovers a valid witness with probability at least acceptance
  minus `knowledgeSoundnessError Q ρ b S`. -/
theorem onlineExtract_runningTime_and_success
    (hss : σ.SpeciallySound) (hur : σ.UniqueResponses)
    (adv : KnowledgeSoundnessAdversary ρ b M) (Q : ℕ) (hρ : 0 < ρ)
    (hQ : ∀ x msg, ROQueryBound ρ b M (adv.run x msg) Q) (x : Stmt) (msg : M)
    (p : OnlineExtractPrices) :
    (∀ π log, simulateQ (onlineExtractImpl σ) (onlineExtractProg b M x π log) =
      onlineExtract σ ρ b M x π log) ∧
    (∀ z ∈ support (loggedProverRun ρ b M adv x msg),
      PFunctor.FreeM.IsChargeBound (onlineExtractProg (Wit := Wit) b M x z.1.1 z.1.2) p.charge
        (ρ * Q * (p.stmt + ρ * p.commit + p.rep + p.verify + p.chal) + p.extract)) ∧
    Pr{let z ← knowledgeRun σ hr ρ b S M adv x msg}[z.1 = true] -
        knowledgeSoundnessError Q ρ b S ≤
      Pr{let z ← knowledgeRun σ hr ρ b S M adv x msg}[z.2.any (rel x) = true] := by
  refine ⟨simulateQ_onlineExtractImpl_onlineExtractProg σ b M x, fun z hz => ?_,
    extraction_success_ge_acceptance_sub_error σ hr ρ b S M hss hur adv Q hρ hQ x msg⟩
  refine (onlineExtractProg_isChargeBound p b M x z.1.1 z.1.2).mono ?_
  have hlog := loggedProverRun_log_length_le ρ b M adv (hQ x msg) hz
  gcongr

end Fischlin
