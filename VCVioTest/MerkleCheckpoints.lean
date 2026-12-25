/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.MerkleCheckpoints

/-! # Frozen-checkpoint and shared-cache semantics through ordinary imports

The last section runs the private-coin game of `Examples.MerkleCheckpoints` with 32-bit digests,
where the extraction bound is a number below one. -/

public section

open OracleComp OracleSpec MeasureTheory
open BinaryTree InductiveMerkleTree
open MerkleTreeMultiExtractability MerkleTreeMultiExtractability.DelayedObservation
open MerkleCheckpoints

noncomputable local instance : UniformAnswerMeasure (Query →ₒ Bool) :=
  UniformAnswerMeasure.ofFiniteNonempty (Query →ₒ Bool)

example : (atTerminal (outcome false) checkpoint).root = checkpoint.root := rfl

example : (outcome false).HasOpeningOrEqualRootDisagreement model ∧
    ¬ LateOpeningFailure model.view (outcome false) :=
  ⟨(publicFailure_outcome false).2 rfl, no_lateFailure_outcome false⟩

example : Drift model.view (outcome false) ∧ ¬ Drift model.view (outcome true) :=
  ⟨drift_outcome_false, no_drift_outcome_true⟩

-- The drift charge is sharp on the actual executable game.
example :
    letI : MeasurableSpace (Transcript Unit Query Unit Bool config) := ⊤
    𝒟[extractabilityExperiment model config 1 adversary]
        {tr | tr.HasOpeningOrEqualRootDisagreement model} =
      𝒟[extractabilityExperiment model config 1 adversary] {tr | LateOpeningFailure model.view tr} +
      𝒟[extractabilityExperiment model config 1 adversary] {tr | Drift model.view tr} := by
  rw [publicFailure_probability, lateFailure_probability, drift_probability, zero_add]

example : 𝒟[honestShared] {true} - 𝒟[honestReset] {true} = (1 : ENNReal) / 2 := by
  rw [honestShared_probability, honestReset_probability]
  norm_num

-- Resetting memoization while retaining the same fixed function preserves completeness.
example (table : Query → Bool) :
    evalWithAnswerFn (QueryImpl.ofFn table) honestReset = true :=
  reset_same_table_accepts table

/-! ### The private-coin game with 32-bit digests -/

namespace LargeDigest

abbrev Digest := Fin (2 ^ 32)

abbrev Input := Digest × Digest

@[expose] def model : MerkleTreeExtractability.NodeQueryModel Input Unit Digest where
  view := { address := fun _ => (), input := id }
  mkQuery _ input := input
  address_mkQuery := by intros; rfl
  input_mkQuery := by intros; rfl

@[expose] def opening : BatchOpening Digest skeleton where
  selector := .internal (.leaf true) (.leaf true)
  values := ((0 : Digest), (0 : Digest))
  proof := .internalBoth .leaf .leaf

/-- Commit to `0` before any query, then make one Merkle query and open both leaves. -/
abbrev querying : Adversary Unit Input Unit Digest config where
  committer := {
    State := Unit
    initialState := ()
    commit _ _ := pure ((), 0, ()) }
  opening _ _ := do
    let _ ← (query (spec := Input →ₒ Digest) (0, 0) : OracleComp (Input →ₒ Digest) Digest)
    pure [⟨(), ⟨0, []⟩, opening⟩]

/-- Commit to `0` and open nothing. -/
abbrev quiet : Adversary Unit Input Unit Digest config where
  committer := querying.committer
  opening _ _ := pure []

/-- The private coin decides whether the adversary opens its commitment. -/
abbrev adversary (coin : Bool) : Adversary Unit Input Unit Digest config :=
  if coin then querying else quiet

theorem prefixBound (coin : Bool) : (adversary coin).IsAdversaryPrefixQueryBound 1 1 := by
  have hbound := (adversary coin).isAdversaryPrefixQueryBound_of_schedule 1 (fun _ => 0) 1
    (fun _ _ => by cases coin <;> exact isTotalQueryBound_pure _ _)
    (fun _ _ => by
      cases coin
      · exact isTotalQueryBound_pure _ _
      · exact isTotalQueryBound_query_bind_iff.mpr ⟨by decide, fun _ => isTotalQueryBound_pure _ _⟩)
  simpa [commitmentQueryBudget] using hbound

theorem verifierBound (coin : Bool) : (adversary coin).HasVerifierQueryBound 1 := by
  refine (adversary coin).hasVerifierQueryBound_of_openingCountBound 1 1 ?_
    (fun tag => by cases tag; decide)
  intro _ _ claims hclaims
  cases coin <;> simp [adversary] at hclaims <;> simp [hclaims]

-- With one adversary query and one verifier query, extraction fails with probability at most
-- `6 / 2 ^ 32`.
example :
    Pr{let z ← (simulateQ (Input →ₒ Digest).romImpl
        (extractabilityInnerOfCoins model config 1 ($ᵗ Bool) adversary)).run'
          ∅}[Transcript.HasAnyCheckpointExtractionDisagreement model z] ≤ 6 / 2 ^ 32 := by
  refine (anyCheckpointDisagreement_romImpl_bound_of_coins model config 1 ($ᵗ Bool) adversary
    1 3 1 1 3 (fun c _ => prefixBound c) (fun c _ => verifierBound c)
    (fun tag => by cases tag; decide) le_rfl le_rfl).trans_eq ?_
  rw [show multiCheckpointROMErrorNumerator 3 1 1 1 = 6 by decide, Nat.card_eq_fintype_card,
    Fintype.card_fin, div_eq_mul_inv]
  norm_num

end LargeDigest
