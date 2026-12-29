/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.Schemes.Proximity.Distribution
public import VCVio.OracleComp.QueryTracking.QueryBound.Simulation

/-! # Query budgets for Proximity's collision term

`affineCollisionProbability` restricts the affine-collision probability to runs with at most `qh`
direct hash replies and `qs` signing replies. Under the adversary's pathwise query bounds that
restriction changes nothing: the term is exactly the probability of `affineCollisionExperiment`
(`affineCollisionProbability_eq`). It is a linear-relation event, not a collision of random-oracle
answers, so a birthday estimate cannot replace it.
-/

public section

open OracleComp OracleSpec GroupModel.Interaction GroupModel.LinearFunctional
open scoped ENNReal

namespace Proximity

/-- The probability of a fresh affine collision on a run with at most `qh` direct hash replies
and `qs` signing replies. Internal base lookups of signing are excluded from these public counts.
Under the adversary's `QueryBound qh qs` every run is within the budgets, so this is the
probability of `affineCollisionExperiment` (`affineCollisionProbability_eq`). -/
@[expose] noncomputable def affineCollisionProbability {F Slot G₁ G₂ Gₜ : Type} {dimension : ℕ}
    [Field F] [SampleableType F] [DecidableEq Slot]
    [AddCommGroup G₁] [Module F G₁] [SampleableType G₁]
    [AddCommGroup G₂] [Module F G₂] [AddCommGroup Gₜ] [Module F Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (A : AlgebraicAdversary F Slot G₁ G₂ dimension e g₁ g₂) (qh qs : ℕ) : ℝ≥0∞ :=
  Pr{let κ ← ($ᵗ F : ProbComp F)
     let z ← ((simulateQ (Index Slot dimension →ₒ G₁).romImpl
       ((simulateQ (weightedLabelOracle terms id (fun r : G₁ => κ • r))
         (A.rawMain (κ • g₂))).run [])).run' ∅)}[
    AGM.FreshAffineCollision z.1 z.2 ∧ z.2.countP Sum.isLeft ≤ qh ∧ z.2.countP Sum.isRight ≤ qs]

/-- Under the adversary's query budgets, the budgeted collision term is the probability of the
affine-collision experiment. -/
theorem affineCollisionProbability_eq {F Slot G₁ G₂ Gₜ : Type} {dimension : ℕ}
    [Field F] [SampleableType F] [DecidableEq Slot]
    [AddCommGroup G₁] [Module F G₁] [SampleableType G₁]
    [AddCommGroup G₂] [Module F G₂] [AddCommGroup Gₜ] [Module F Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (A : AlgebraicAdversary F Slot G₁ G₂ dimension e g₁ g₂) (qh qs : ℕ)
    (hqueries : A.QueryBound qh qs) :
    affineCollisionProbability A qh qs = Pr{let b ← affineCollisionExperiment A}[b = true] := by
  classical
  simp only [affineCollisionExperiment, eventExperiment, affineCollisionProbability, bind_pure_comp,
    simulateQ_bind, romImpl]
  rw [roSim.run'_liftM_bind]
  simp only [simulateQ_map, StateT.run'_eq, StateT.run_map, prEvent_norm, decide_eq_true_eq]
  refine prEvent_bind_congr_of_support _ _ _ fun κ _ =>
    prEvent_congr_of_support _ _ _ fun z hz => ?_
  have hh : IsQueryBoundP (A.rawMain (κ • g₂)) (weightedReplyPredicate Sum.isLeft) qh :=
    (isQueryBoundP_congr_pred fun q => by
      rcases q with ((_ | _) | _) <;> simp [weightedReplyPredicate, AGM.isHash]).1 (hqueries _).1
  have hs : IsQueryBoundP (A.rawMain (κ • g₂)) (weightedReplyPredicate Sum.isRight) qs :=
    (isQueryBoundP_congr_pred fun q => by
      rcases q with ((_ | _) | _) <;> simp [weightedReplyPredicate, AGM.isSign]).1 (hqueries _).2
  have hrun := support_simulateQ_run'_subset (Index Slot dimension →ₒ G₁).romImpl
    ((simulateQ (weightedLabelOracle terms id (κ • ·)) (A.rawMain (κ • g₂))).run []) ∅
    (by rw [StateT.run'_eq, support_map]; exact ⟨z, hz, rfl⟩)
  simp only [weightedLabelRun_count_le _ _ _ _ _ _ hh _ hrun,
    weightedLabelRun_count_le _ _ _ _ _ _ hs _ hrun, and_true]

end Proximity
