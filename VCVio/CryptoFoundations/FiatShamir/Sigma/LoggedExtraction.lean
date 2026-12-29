/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.FiatShamir.Sigma.ExtractionCost
public import VCVio.CryptoFoundations.ReplayFork.Logged

/-!
# Fiat–Shamir extraction from a projected result and a replay log

Each run looks up the target in the live cache and selects an occurrence using
the managed oracle's miss log. It then drops both caches and that log from the
result. The outer replay handler keeps the chronological record of all requests
to the wrapped interface, including the prover's private draws before the cut.
-/

public section

open OracleComp OracleSpec

namespace FiatShamir

variable {Stmt Wit Commit PrvState Chal Resp : Type} {rel : Stmt → Wit → Bool}
variable (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel)
  (hr : GenerableRelation Stmt Wit rel) (M : Type)

/-- Data retained at a leaf for selection, target agreement and witness extraction. -/
structure ExtractionView (Commit Chal Resp M : Type) (Q : ℕ) where
  /-- The occurrence chosen from the actual managed-oracle log. -/
  selected : Option (Fin (Q + 1))
  /-- The message and commitment in the forgery. -/
  target : M × Commit
  /-- The response in the forgery. -/
  response : Resp
  /-- The live cache entry for the target, which can be absent. -/
  challenge : Option Chal

variable [DecidableEq M] [DecidableEq Commit]

/-- Finish the selector and the one necessary cache lookup before forgetting the trace. -/
@[expose] def extractionView (Q : ℕ) (t : Fork.Trace Commit Chal Resp M) :
    ExtractionView Commit Chal Resp M Q where
  selected := Fork.forkPoint Commit Chal Resp M Q t
  target := t.target
  response := t.forgery.2.2
  challenge := t.roCache t.target

variable [DecidableEq Chal]

/-- Apply the same extraction and resampling rules to the two projected leaves. -/
@[expose] def extractViewBranch [SampleableType Wit] {Q : ℕ} :
    Option (ExtractionView Commit Chal Resp M Q × ExtractionView Commit Chal Resp M Q) →
      OracleComp (Fork.wrappedSpec Chal) Wit
  | none => liftComp ($ᵗ Wit) (Fork.wrappedSpec Chal)
  | some (x, y) =>
    extractFromReplies σ x.target.2 y.target.2 x.response y.response x.challenge y.challenge

/-- The projected branch agrees pointwise, even for rejected or inconsistent pairs. -/
theorem extractViewBranch_map [SampleableType Wit] (Q : ℕ)
    (pair : Option (Fork.Trace Commit Chal Resp M × Fork.Trace Commit Chal Resp M)) :
    extractViewBranch σ M (pair.map (Prod.map (extractionView M Q) (extractionView M Q))) =
      nmaForkExtractBranch (M := M) σ pair := by
  rcases pair with _ | ⟨x, y⟩ <;> rfl

variable [SampleableType Chal]

attribute [local implicit_reducible] nmaForkBudget

/-- Projected replay keeps the common target, both accepted responses and the
distinct cached challenges. This needs no soundness hypothesis about the protocol. -/
theorem loggedFork_extractionView_success
    (adv : SignatureAlg.ManagedRoNmaAdversary (FiatShamir.inROM σ hr M))
    (Q : ℕ) (pk : Stmt) {x y : ExtractionView Commit Chal Resp M Q}
    (h : some (x, y) ∈ support (loggedFork (extractionView M Q <$> Fork.runTrace σ hr M adv pk)
      (nmaForkBudget Q) (.inr ()) ExtractionView.selected)) :
    ∃ (i : Fin (Q + 1)) (u v : Chal),
      x.selected = some i ∧ y.selected = some i ∧ x.target = y.target ∧
      x.challenge = some u ∧ y.challenge = some v ∧ u ≠ v ∧
      σ.verify pk x.target.2 u x.response = true ∧ σ.verify pk y.target.2 v y.response = true := by
  rw [loggedFork_eq_contextFork, contextFork_map, support_map] at h
  obtain ⟨r, hpair, he⟩ := h
  rcases r with _ | ⟨t, t'⟩
  · cases he
  · cases he
    exact nmaFork_pair_of_mem_support σ hr M adv Q pk (x := t) (y := t') hpair

variable [SampleableType Wit]

/-- Run from the root with the first prefix supplied, retaining projected leaves. -/
@[expose] def loggedNmaForkExtract
    (adv : SignatureAlg.ManagedRoNmaAdversary (FiatShamir.inROM σ hr M))
    (Q : ℕ) (pk : Stmt) : OracleComp (Fork.wrappedSpec Chal) Wit :=
  loggedFork (extractionView M Q <$> Fork.runTrace σ hr M adv pk)
    (nmaForkBudget Q) (.inr ()) ExtractionView.selected >>= extractViewBranch σ M

/-- The extractor issues exactly the same requests and returns the same witnesses
as the path implementation, including the uniform-witness fallback. -/
theorem loggedNmaForkExtract_eq_nmaForkExtract
    (adv : SignatureAlg.ManagedRoNmaAdversary (FiatShamir.inROM σ hr M))
    (Q : ℕ) (pk : Stmt) :
    loggedNmaForkExtract σ hr M adv Q pk = nmaForkExtract σ hr M adv Q pk := by
  rw [loggedNmaForkExtract, loggedFork_eq_contextFork, contextFork_map, bind_map_left,
    nmaForkExtract]
  exact congrArg (fun k => contextFork (Fork.runTrace σ hr M adv pk)
    (nmaForkBudget Q) (.inr ()) (Fork.forkPoint Commit Chal Resp M Q) >>= k)
    (funext (extractViewBranch_map σ M Q))

/-- The witness finder for an ordinary prover, using the logged extractor and a
fresh uniform challenge handler. -/
@[expose] def loggedKnowledgeExtractor
    (prover : KnowledgeProver Stmt Commit Chal Resp M)
    (msg : M) (Q : ℕ) : Stmt → ProbComp Wit := fun pk =>
  simulateQ (QueryImpl.ofLift unifSpec ProbComp + uniformSampleImpl (spec := (Unit →ₒ Chal)))
    (loggedNmaForkExtract σ hr M (proverWithFinalQuery σ hr M prover msg) Q pk)

/-- Equality after installing the challenge handler, for each statement. -/
theorem loggedKnowledgeExtractor_eq_knowledgeExtractor
    (prover : KnowledgeProver Stmt Commit Chal Resp M)
    (msg : M) (Q : ℕ) :
    loggedKnowledgeExtractor σ hr M prover msg Q = knowledgeExtractor σ hr M prover msg Q := by
  funext pk
  rw [loggedKnowledgeExtractor, loggedNmaForkExtract_eq_nmaForkExtract]
  rfl

/-- Supplied answers are internal. At most twice the augmented query bound
is spent on fresh challenges, including the final verifier query in each run. -/
theorem loggedKnowledgeExtractor_challenge_bound
    (prover : KnowledgeProver Stmt Commit Chal Resp M)
    (pk : Stmt) (msg : M) (Q : ℕ) (hQ : nmaHashQueryBound (M := M) (oa := prover pk msg) Q) :
    IsQueryBoundP
      (loggedNmaForkExtract σ hr M (proverWithFinalQuery σ hr M prover msg) Q pk)
      (· = .inr ()) (2 * (Q + 1)) := by
  rw [loggedNmaForkExtract_eq_nmaForkExtract]
  exact knowledgeExtractor_challenge_bound σ hr M prover pk msg Q hQ

/-- Uniform challenges for the logged extractor's acceptance bound. -/
noncomputable local instance loggedChallengeUniform : UniformAnswerMeasure (Unit →ₒ Chal) :=
  UniformAnswerMeasure.ofFiniteNonempty _

/-- Acceptance of the actual verifier gives the same valid-witness lower bound
for extraction by replay from the log. -/
theorem loggedKnowledgeExtractor_success [Fintype Chal] [Inhabited Chal]
    (hss : σ.SpeciallySound)
    (prover : KnowledgeProver Stmt Commit Chal Resp M)
    (pk : Stmt) (msg : M) (Q : ℕ) (hQ : nmaHashQueryBound (M := M) (oa := prover pk msg) Q) :
    let acc := knowledgeAcceptance σ hr M prover pk msg
    acc * (acc / (Q + 1 : ENNReal) - challengeSpaceInv Chal) ≤
      Pr{let w ← loggedKnowledgeExtractor σ hr M prover msg Q pk}[rel pk w = true] := by
  rw [loggedKnowledgeExtractor_eq_knowledgeExtractor]
  exact knowledgeExtractor_success σ hr M hss prover pk msg Q hQ

end FiatShamir
