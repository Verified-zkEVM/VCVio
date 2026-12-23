/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.GroupModel.Cost
public import Mathlib.Data.ZMod.Basic

/-! # Group-operation budget regressions

Concrete runs over seven elements distinguish operation costs from free comparisons. One addition
has positive worst-case cost, and an auxiliary oracle with no answers separates the worst-case
cost bound from the structural budget.
-/

public section

open OracleComp OracleSpec

namespace GroupModel

/-- Two additions and one scalar multiplication cost three, despite three comparisons,
and append exactly three entries to every initial one-sort table. -/
theorem three_operations (tbl : Tbl (fun _ : Unit => ZMod 7)) :
    let M : Model (ZMod 7) groupSig (fun _ => ZMod 7) := ⟨Empty.elim, Empty.elim⟩
    let oa : OracleComp (genSpec (ZMod 7) groupSig) Unit := do
      let a ← (genSpec (ZMod 7) groupSig).query (.inl (.add () 0 0))
      let _ ← (genSpec (ZMod 7) groupSig).query (.inl (.eq () a 0))
      let b ← (genSpec (ZMod 7) groupSig).query (.inl (.add () a 0))
      let _ ← (genSpec (ZMod 7) groupSig).query (.inl (.eq () a b))
      let c ← (genSpec (ZMod 7) groupSig).query (.inl (.smul () 3 b))
      let _ ← (genSpec (ZMod 7) groupSig).query (.inl (.eq () c 0))
      pure ()
    IsQueryBoundP oa (fun i => isGroupOp i = true) 3 ∧
      ¬ IsQueryBoundP oa (fun i => isGroupOp i = true) 2 ∧
      ∀ z ∈ support (runGen M (fun _ => id) oa tbl),
        (z.2 ()).length = (tbl ()).length + 3 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [isGroupOp, Query.isOp]
  · intro h
    rw [isQueryBoundP_def] at h
    have bad := ((((h.2 (0 : Handle)).2 false).2 (0 : Handle)).2 false).1
    change (¬ true = true) ∨ 0 < 0 at bad
    simp only [not_true_eq_false, Nat.lt_irrefl, or_self] at bad
  · intro z hz
    simp only [runGen, run, StateT.run, QueryImpl.ofLift_eq_id', add_apply_inl, bind_pure_comp,
      simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      QueryImpl.add_apply_inl, impl, push, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      id_eq, map_bind, id_map, smul_eq_mul, simulateQ_map, bind_assoc,
      MonadAttach.mem_support] at hz
    cases hz
    simp [append]

/-- Three equality queries preserve the entire table and require no group-operation budget. -/
theorem equality_only (tbl : Tbl (fun _ : Unit => ZMod 7)) :
    let M : Model (ZMod 7) groupSig (fun _ => ZMod 7) := ⟨Empty.elim, Empty.elim⟩
    let oa : OracleComp (genSpec (ZMod 7) groupSig) Bool := do
      let _ ← (genSpec (ZMod 7) groupSig).query (.inl (.eq () 0 1))
      let _ ← (genSpec (ZMod 7) groupSig).query (.inl (.eq () 1 2))
      let b ← (genSpec (ZMod 7) groupSig).query (.inl (.eq () 0 2))
      pure b
    IsQueryBoundP oa (fun i => isGroupOp i = true) 0 ∧
      ∀ z ∈ support (runGen M (fun _ => id) oa tbl), z.2 = tbl := by
  dsimp only
  constructor
  · apply (isQueryBoundP_def (spec := genSpec (ZMod 7) groupSig) _ _ _).2
    exact ⟨by decide, fun _ => ⟨by decide, fun _ =>
      ⟨by decide, fun _ => trivial⟩⟩⟩
  · intro z hz
    simpa [runGen, run, impl, StateT.run] using
      congrArg Prod.snd ((mem_support_pure_iff _ _).mp hz)

/-- One group addition has positive worst-case cost. -/
example : ¬ WorstCaseCostBound (spec := genSpec (ZMod 7) groupSig)
    ((genSpec (ZMod 7) groupSig).query (.inl (.add () 0 0)) >>= fun _ => pure ())
    (unitCostSum unifSpec) 0 := by
  rw [worstCaseCostBound_query_bind_iff]
  intro h
  have := h (0 : Handle) ((), Multiplicative.ofAdd 0) (by simp [costDist, instrumentedRun])
  simp [unitCostSum, isGroupOp, Query.isOp] at this

/-- An auxiliary oracle with no answers. -/
private def emptySpec : OracleSpec Unit := fun _ => Empty

/-- A group addition followed by a query that cannot be answered. -/
private def opThenStuck : OracleComp (spec (ZMod 7) groupSig + emptySpec) Unit := do
  let _ ← (spec (ZMod 7) groupSig + emptySpec).query (.inl (.add () 0 0))
  let e ← (spec (ZMod 7) groupSig + emptySpec).query (.inr ())
  pure (Empty.elim e)

/-- The converse of `worstCaseCostBound_unitCostSum` fails: a run that reaches an auxiliary query
with no answers has worst-case cost zero although it makes a group operation. -/
example : WorstCaseCostBound opThenStuck (unitCostSum emptySpec) 0 ∧
    ¬ IsQueryBoundP opThenStuck (fun i => isGroupOp i = true) 0 := by
  constructor
  · rw [worstCaseCostBound_iff_support_bound]
    intro z hz
    simp [opThenStuck, costDist, instrumentedRun, emptySpec] at hz
  · intro h
    have := h.1
    revert this
    decide

end GroupModel
