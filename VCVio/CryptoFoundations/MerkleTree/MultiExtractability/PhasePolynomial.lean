/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.MerkleTree.MultiExtractability.ResourceBounds
public import VCVio.OracleComp.QueryTracking.RandomOracle.PhasePolynomial

/-!
# Joint cost of Merkle commitments and terminal opening production

The adversary's prefix ends before honest verification. The commitment rounds
and the opening algorithm use one cache. A key already seen at commitment time
does not contribute to the opening increment.
-/

public section

open OracleComp OracleSpec Polynomial
open scoped ENNReal

namespace MerkleTreeMultiExtractability.Adversary
variable {Cfg Query Address Y : Type} {config : Configuration Cfg Address}
    [DecidableEq Query] [SampleableType Y]
    (a : Adversary Cfg Query Address Y config) (rounds : ℕ)

/-- View the adversarial prefix as a client that may also use private randomness. -/
@[expose] def prefixReader : OracleComp (unifSpec + (Query →ₒ Y)) Unit :=
  liftM (a.prefixProgram rounds)

/-- Distinct commitment keys and additional keys first used to produce the claims. -/
@[expose] def prefixCounts : ProbComp (ℕ × ℕ) :=
  phaseCounts (R := fun _ : Query => Y) (liftM (a.committer.runFromEmpty config rounds))
    (fun z => liftM (a.opening z.1 z.2 >>= fun _ => pure ()))

theorem prefixCounts_diagonal :
    PhaseCounts.diagonal (a.prefixCounts rounds) = occupiedPolynomial (a.prefixReader rounds) := by
  rw [prefixCounts, phaseCounts_diagonal, prefixReader, prefixProgram]
  simp

/-- The middle term is the mixed derivative of the joint polynomial. -/
noncomputable def prefixPairs : ℝ≥0∞ :=
  let m := a.prefixCounts rounds
  PhaseCounts.expected m (fun i _ => i.choose 2) + PhaseCounts.mixed m +
    PhaseCounts.expected m (fun _ j => j.choose 2)

theorem prefixPairs_eq :
    a.prefixPairs rounds = (hasseDeriv 2 (occupiedPolynomial (a.prefixReader rounds))).eval 1 := by
  rw [← prefixCounts_diagonal, PhaseCounts.pairs]
  rfl

/-- A collision among adversarial queries is bounded by the three expected pair counts. -/
theorem prefix_collision_le [Fintype Y] :
    Pr{let z ← (simulateQ (Query →ₒ Y).randomOracle (a.prefixProgram rounds)).run ∅}[
      CacheHasCollision z.2] ≤ a.prefixPairs rounds / Fintype.card Y := by
  rw [prefixPairs_eq]
  simpa only [prefixReader, romImpl, QueryImpl.simulateQ_add_liftM_right] using
    prEvent_romImpl_collision_le_hasseDeriv (a.prefixReader rounds)

omit [DecidableEq Query] [SampleableType Y] in
private theorem lift_budget {β : Type} (p : OracleComp (Query →ₒ Y) β) {q : ℕ}
    (h : IsTotalQueryBound p q) :
    IsQueryBoundP (liftM p : OracleComp (unifSpec + (Query →ₒ Y)) β)
      (fun i => i.isRight = true) q := by
  induction p using OracleComp.inductionOn generalizing q with
  | pure => simp
  | query_bind t f ih =>
    rw [isTotalQueryBound_query_bind_iff] at h
    have he : (liftM (liftM ((Query →ₒ Y).query t) : OracleComp (Query →ₒ Y) Y) :
        OracleComp (unifSpec + (Query →ₒ Y)) Y) =
        liftM ((unifSpec + (Query →ₒ Y)).query (.inr t)) := rfl
    simp [he, isQueryBoundP_query_bind_iff, h.1, fun u => ih u (h.2 u)]

/-- The existing adversarial prefix budget bounds the new numerator. -/
theorem prefixPairs_le {q : ℕ} (h : a.IsAdversaryPrefixQueryBound rounds q) :
    a.prefixPairs rounds ≤ (q.choose 2 : ℝ≥0∞) := by
  rw [prefixPairs_eq]
  apply occupied_pairs_le
  exact fun _ hz => enncard_le_of_mem_support_run_unifFwdImpl_add_randomOracle
    (lift_budget _ h) hz

end MerkleTreeMultiExtractability.Adversary
