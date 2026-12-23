/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.OracleComp.QueryTracking.CostModel
public import VCVio.OracleComp.QueryTracking.QueryBound.Weighted

/-!
# Weighted costs and adaptive resource tradeoffs

Structural bounds control the weighted cost of free oracle programs. An adaptive client
separates the maxima of two kinds of queries while retaining a smaller joint cost bound.
Erasing the cost recovers the original program.
-/

public section

open OracleComp OracleSpec
namespace RefactorProbe

/-- A structural weighted budget controls the same exact weighted observation. -/
theorem weighted_of_structural {ι α : Type} {spec : OracleSpec ι}
    (p : OracleComp spec α) (c : ι → ℕ) (budget : ℕ)
    (h : p.IsChargeBound c budget) : WorstCaseCostBound p c budget :=
  worstCaseCostBound_of_isChargeBound h

/-- A uniform per-query upper charge transports a structural total bound to weighted cost. -/
theorem weighted_of_total {ι α : Type} {spec : OracleSpec ι}
    (p : OracleComp spec α) (c : ι → ℕ) (n cap : ℕ)
    (h : IsTotalQueryBound p n) (hc : ∀ t, c t ≤ cap) :
    WorstCaseCostBound p c (n * cap) :=
  worstCaseCostBound_of_isChargeBound
    (isChargeBound_of_isTotalQueryBound h (allQueriesSatisfy_of_forall hc p))

abbrev Spec : OracleSpec (Fin 3) := Fin 3 →ₒ Bool

def ask (i : Fin 3) : OracleComp Spec Bool := liftM (Spec.query i)

/-- Index0 is control traffic, index1 hashes, index2 signing requests. -/
def adaptive : OracleComp Spec Bool := do
  let branch ← ask 0
  if branch then
    let _ ← ask 1
    ask 1
  else
    let _ ← ask 2
    ask 2

def joint : Spec.Domain → ℕ := fun i => if i = 0 then 0 else 1
def hashOnly : Spec.Domain → ℕ := fun i => if i = 1 then 1 else 0
def signOnly : Spec.Domain → ℕ := fun i => if i = 2 then 1 else 0
def weighted : Spec.Domain → ℕ := fun i => if i = 0 then 0 else if i = 1 then 3 else 1

theorem ask_total (i : Fin 3) : IsTotalQueryBound (ask i) 1 :=
  (isTotalQueryBound_query_iff _ _).mpr Nat.one_pos

theorem adaptive_total : IsTotalQueryBound adaptive 3 := by
  simp only [adaptive, ask, isTotalQueryBound_query_bind_iff]
  constructor
  · decide
  · intro b; cases b
    · change IsTotalQueryBound ((ask 2) >>= fun _ => ask 2) 2
      rw [ask, isTotalQueryBound_query_bind_iff]
      exact ⟨by decide, fun _ => ask_total 2⟩
    · change IsTotalQueryBound ((ask 1) >>= fun _ => ask 1) 2
      rw [ask, isTotalQueryBound_query_bind_iff]
      exact ⟨by decide, fun _ => ask_total 1⟩

theorem adaptive_joint : WorstCaseCostBound adaptive joint 2 := by
  apply worstCaseCostBound_of_isChargeBound
  rw [PFunctor.FreeM.isChargeBound_iff_isRollBound_nat]
  change IsQueryBound adaptive 2 (fun i b => joint i ≤ b) (fun i b => b - joint i)
  simp [adaptive, ask, joint]

theorem adaptive_weighted_structural : adaptive.IsChargeBound weighted 6 := by
  rw [PFunctor.FreeM.isChargeBound_iff_isRollBound_nat]
  change IsQueryBound adaptive 6 (fun i b => weighted i ≤ b) (fun i b => b - weighted i)
  simp [adaptive, ask, weighted]

theorem adaptive_weighted : WorstCaseCostBound adaptive weighted 6 :=
  weighted_of_structural _ _ _ adaptive_weighted_structural

theorem weighted_six_reachable : (false, Multiplicative.ofAdd 6) ∈
    support (costDist adaptive weighted) := by
  simp [adaptive, ask, weighted, costDist, instrumentedRun, QueryImpl.withAddCost,
    WriterT.run_bind, bind_assoc]
  have h (i : Fin 3) (b : Bool) : MonadAttach.CanReturn (ask i) b := by
    change b ∈ support (ask i)
    simp [ask]
  exact Or.inr ⟨Or.inl (h 1 false), h 1 false, rfl⟩

theorem adaptive_hash : IsQueryBoundP adaptive (fun i => i = 1) 2 := by
  simp only [adaptive, ask, isQueryBoundP_query_bind_iff]
  constructor
  · simp
  · intro b; cases b <;> simp [isQueryBoundP_query_bind_iff, isQueryBoundP_query_iff]

theorem adaptive_sign : IsQueryBoundP adaptive (fun i => i = 2) 2 := by
  simp only [adaptive, ask, isQueryBoundP_query_bind_iff]
  constructor
  · simp
  · intro b; cases b <;> simp [isQueryBoundP_query_bind_iff, isQueryBoundP_query_iff]

theorem hash_two_reachable : (false, Multiplicative.ofAdd 2) ∈
    support (costDist adaptive hashOnly) := by
  simp [adaptive, ask, hashOnly, costDist, instrumentedRun, QueryImpl.withAddCost,
    WriterT.run_bind, bind_assoc]
  have h (i : Fin 3) (b : Bool) : MonadAttach.CanReturn (ask i) b := by
    change b ∈ support (ask i)
    simp [ask]
  exact Or.inr ⟨Or.inl (h 1 false), h 1 false, rfl⟩

theorem sign_two_reachable : (false, Multiplicative.ofAdd 2) ∈
    support (costDist adaptive signOnly) := by
  simp [adaptive, ask, signOnly, costDist, instrumentedRun, QueryImpl.withAddCost,
    WriterT.run_bind, bind_assoc]
  have h (i : Fin 3) (b : Bool) : MonadAttach.CanReturn (ask i) b := by
    change b ∈ support (ask i)
    simp [ask]
  exact Or.inl ⟨Or.inl (h 2 false), h 2 false, rfl⟩

theorem separate_hash_needs_two {n : Nat} (h : WorstCaseCostBound adaptive hashOnly n) : 2 ≤ n :=
  (worstCaseCostBound_iff_support_bound _ _ _).mp h _ hash_two_reachable

theorem separate_sign_needs_two {n : Nat} (h : WorstCaseCostBound adaptive signOnly n) : 2 ≤ n :=
  (worstCaseCostBound_iff_support_bound _ _ _).mp h _ sign_two_reachable

theorem adaptive_erasure : Prod.fst <$> costDist adaptive joint = adaptive :=
  fst_map_costDist _ _

theorem adaptive_joint_ae (law : AnswerMeasure Spec) :
    letI := law
    AddWriterT.AECostAtMost (instrumentedRun adaptive joint) 2 :=
  AddWriterT.aeCostAtMost_of_pathwiseCostAtMost
    ((worstCaseCostBound_iff_pathwiseCostAtMost _ _ _).mp adaptive_joint) (by measurability)

theorem adaptive_joint_p1 (law : UniformAnswerMeasure Spec) :
    letI := law
    Pr{let result ← costDist adaptive joint}[Multiplicative.toAdd result.2 ≤ 2] = 1 := by
  let := law
  exact prEvent_eq_one_of_forall_mem_support _ _
    ((worstCaseCostBound_iff_support_bound _ _ _).mp adaptive_joint)

#print axioms weighted_of_structural
#print axioms adaptive_weighted
#print axioms weighted_six_reachable
#print axioms adaptive_total
#print axioms weighted_of_total
#print axioms adaptive_joint
#print axioms adaptive_hash
#print axioms adaptive_sign
#print axioms separate_hash_needs_two
#print axioms separate_sign_needs_two
#print axioms adaptive_erasure
#print axioms adaptive_joint_ae
#print axioms adaptive_joint_p1
end RefactorProbe
