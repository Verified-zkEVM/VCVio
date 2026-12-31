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

/-- A budget of `q` queries bounds the expected pair count by `q.choose 2`. -/
theorem prefixPairs_le {q : ℕ} (h : a.IsAdversaryPrefixQueryBound rounds q) :
    a.prefixPairs rounds ≤ (q.choose 2 : ℝ≥0∞) := by
  rw [prefixPairs_eq]
  apply occupied_pairs_le
  intro z hz
  refine enncard_le_of_mem_support_run_unifFwdImpl_add_randomOracle ?_ hz
  apply IsTotalQueryBound.isQueryBoundP
  rw [prefixReader, ← liftComp_eq_liftM, liftComp_def]
  apply IsTotalQueryBound.simulateQ_of_step h
  intro t
  change IsTotalQueryBound (liftM ((unifSpec + (Query →ₒ Y)).query (.inr t)) :
    OracleComp (unifSpec + (Query →ₒ Y)) Y) 1
  simp

end MerkleTreeMultiExtractability.Adversary
