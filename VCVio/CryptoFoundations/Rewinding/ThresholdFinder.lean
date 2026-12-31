/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.Rewinding.FinderObservation
public import VCVio.CryptoFoundations.Rewinding.FinderBridge

/-!
# The ACK threshold tree finder

For rounds indexed by `Fin n`, the explicit computable `thresholdFinder` returns only accepting
trees with pairwise distinct siblings, for every choice of thresholds `kᵢ`. Its unconditional
expected number of acceptance-oracle calls is at most `∏ᵢ kᵢ`, including failed attempts.

For thresholds `1 ≤ kᵢ ≤ |Cᵢ|`, write `κ = 1 − ∏ᵢ (1 − (kᵢ − 1)/|Cᵢ|)`. Against every Boolean
acceptance function with acceptance rate `ε`, its success probability `p` satisfies
`ε ≤ κ + (1 − κ) p`, so in particular `p ≥ ε − κ`.

These are complete-run call bounds; coin queries, constructing challenge pools and processing
trees are not charged. `ResetPolicy.finder_bounds` transfers the guarantees to frozen reruns, and
`ResetPolicy.finder_bounds_honest` states them with the honest acceptance probability.

## References

* Attema, Cramer and Kohl, *A compressed Σ-protocol theory for lattices*, CRYPTO 2021,
  Lemma 5 and Sections 3.2 and 3.3.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace Rewinding

/-! ## Unconditional cost induction -/

/-- A threshold finder on explicit challenge pools makes at most the product of its branching
factors many acceptance-oracle calls in expectation, without conditioning on success. -/
theorem expectedCalls_thresholdFinderWithPools (n : ℕ) (C : Fin n → Type)
    (k : Fin n → ℕ) (pools : (i : Fin n) → List (C i))
    (f : ((i : Fin n) → C i) → Bool) :
    expectedCalls (runFinder (thresholdFinderWithPools n C k pools) f) ≤
      ∏ i, (k i : ℝ≥0∞) := by
  induction n with
  | zero =>
      simp [runFinder, simulateQ_counted_thresholdFinderWithPools, thresholdProgram,
        counted_apply, StateT.run_modify, expectedCalls, AddWriterT.expectedCostNat,
        AddWriterT.expectedCost, AddWriterT.costs_def]
  | succ n ih =>
      rw [runFinder_thresholdFinderWithPools_succ,
        expectedCalls_map_output fun children : Option (List _) => children.bind assembleChildren,
        Fin.prod_univ_succ]
      refine (expectedCalls_thresholdChildren _ (k 0) (pools 0)).trans ?_
      refine ENNReal.div_le_of_le_mul ?_
      rw [mul_assoc]
      gcongr
      refine (List.sum_le_length_nsmul _ (∏ i : Fin n, (k i.succ : ℝ≥0∞))
        (List.forall_mem_map.mpr fun c _ => ?_)).trans_eq (by simp [mul_comm])
      rw [expectedCalls_map_output (Option.map (fun t => (c, t)))]
      exact ih _ _ _ _

/-- The computable threshold finder has unconditional expected complete-run count at most
the product of the requested per-round thresholds. -/
theorem expectedCalls_thresholdFinder {n : ℕ} (C : Fin n → Type)
    [∀ i, SampleableType (C i)] [∀ i, DecidableEq (C i)] (k : Fin n → ℕ)
    (f : ((i : Fin n) → C i) → Bool) :
    expectedCalls (runFinder (thresholdFinder C k) f) ≤ ∏ i, (k i : ℝ≥0∞) :=
  expectedCalls_thresholdFinderWithPools n C k (fun i => challengePool (C i)) f


/-! ## Success under uniform challenges -/

/-- The affine success estimate for the explicit recursive threshold finder: the acceptance rate
is at most `κ + (1 − κ) p` for the threshold error `κ` and success probability `p`, the sharper
form of Lemma 5 given in Attema, Cramer and Kohl, Section 3.3. -/
theorem thresholdFinder_success_scaled {n : ℕ} (C : Fin n → Type)
    [∀ i, Fintype (C i)] [∀ i, SampleableType (C i)] [∀ i, DecidableEq (C i)]
    (k : Fin n → ℕ) (hk : ∀ i, 1 ≤ k i ∧ k i ≤ Fintype.card (C i))
    (f : ((i : Fin n) → C i) → Bool) :
    acceptRate f ≤ thresholdError C k + (1 - thresholdError C k) *
      Pr{let z ← runFinder (thresholdFinder C k) f}[z.1.isSome] :=
  (thresholdFinder_bounds C k (fun i => (hk i).1) f).1

/-! ## Tree-finder contract -/

/-- The explicit ACK threshold finder satisfies the black-box tree-finder contract with
multiplicative threshold error and unconditional product cost. -/
theorem isTreeFinder_thresholdFinder {n : ℕ} (C : Fin n → Type)
    [∀ i, Fintype (C i)] [∀ i, SampleableType (C i)] [∀ i, DecidableEq (C i)]
    (k : Fin n → ℕ) (hk : ∀ i, 1 ≤ k i ∧ k i ≤ Fintype.card (C i)) :
    IsTreeFinder k (fun _ ch => Function.Injective ch) (thresholdFinder C k)
      (thresholdError C k) (∏ i, (k i : ℝ≥0∞)) where
  one_le i := (hk i).1
  sound := thresholdFinder_sound C k
  success := thresholdFinder_success_scaled C k hk
  cost f := (thresholdFinder_bounds C k (fun i => (hk i).1) f).2

end Rewinding
