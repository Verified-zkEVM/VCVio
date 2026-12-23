/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.ObservationBind
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.OracleComp.EvalDist.Sum

/-!
# Adaptive reads across a bind, and the overflow bound with numbers

`read 0 >>= rest` reads cell `0`, reads it again, and uses the answer to choose between cells `1`
and `2`. It makes three requests and reads two distinct keys. The rules that add budgets give
three, and `ReadsAtMost.bind_of_remaining` gives two.

`peek` reads a second cell only when the first is `true`. Against two tables that agree on every
single cell it exceeds a budget of one key with probability `1/2`, and its acceptance probabilities
differ by `1/4`.
-/

public section

open OracleSpec OracleComp

namespace ObservationBindTest

abbrev cells := ofFn (fun _ : Fin 3 => Bool)

@[expose] def read (i : Fin 3) : OracleComp (unifSpec + cells) Bool :=
  liftM ((unifSpec + cells).query (.inr i))

@[expose] def rest (b : Bool) := read 0 >>= fun _ => read (if b then 1 else 2)

example : ReadsAtMost (R := fun _ : Fin 3 => Bool) 0 (pure true) := .pure true

/-- Constant budgets add to the number of requests. -/
example : ReadsAtMost (R := fun _ : Fin 3 => Bool) 3 (read 0 >>= rest) :=
  .bind (q := 1) (n := 2) (.hashQuery 0) fun _ =>
    .bind (q := 1) (n := 1) (.hashQuery 0) fun _ => .hashQuery _

/-- The reread of cell `0` in the continuation is free. -/
theorem twoKeys : ReadsAtMost (R := fun _ : Fin 3 => Bool) 2 (read 0 >>= rest) := by
  refine ReadsAtMost.bind_of_remaining fun g x hx y hy => ?_
  rw [read, fixedTableLoggedRun_hashQuery_eq_pure, mem_support_pure_iff] at hx
  subst hx
  rw [rest, read, read, fixedTableLoggedRun_hashQuery_bind, fixedTableLoggedRun_hashQuery_eq_pure,
    map_pure, mem_support_pure_iff] at hy
  subst hy
  change (freshKeysOfLog (R := fun _ : Fin 3 => Bool) [⟨0, _⟩]).card +
    (newQueryKeys (R := fun _ : Fin 3 => Bool) (QueryCache.cacheQuery ∅ 0 _)
      [⟨0, _⟩, ⟨if _ then 1 else 2, _⟩]).card ≤ 2
  simp only [freshKeysOfLog_cons, freshKeysOfLog_nil, newQueryKeys, Finset.filter_insert,
    QueryCache.cacheQuery_self, reduceCtorEq, ↓reduceIte]
  generalize completeTable ∅ g 0 = b
  cases b <;> simp

/-- One bit in both cells. -/
@[expose] def shared : ProbComp (Bool → Bool) := (fun u _ => u.1) <$> ($ᵗ (Bool × Bool))

/-- An independent bit in each cell. -/
@[expose] def separate : ProbComp (Bool → Bool) :=
  (fun u d => if d then u.2 else u.1) <$> ($ᵗ (Bool × Bool))

theorem agree : AgreeOnRestrictions 1 shared separate := by
  refine fun s hs => evalDistEq_of_forall_prEvent_eq_output fun z => ?_
  simp only [shared, separate, prEvent_map, SampleableType.prEvent_uniformSample]
  congr 2
  revert s
  beta_reduce
  decide

/-- Read the second cell only if the first is `true`, and return the conjunction. -/
@[expose] def peek : OracleComp (unifSpec + ofFn (fun _ : Bool => Bool)) Bool :=
  liftM ((unifSpec + ofFn (fun _ : Bool => Bool)).query (.inr false)) >>= fun b : Bool =>
    if b then liftM ((unifSpec + ofFn (fun _ : Bool => Bool)).query (.inr true)) else pure false

/-- The output of `peek` and the number of distinct keys that it reads, for a random table. -/
private theorem peek_run (ρ : ProbComp (Bool → Bool)) :
    (fun z => (z.1.1, (freshKeysOfLog z.1.2).card)) <$>
      (ρ >>= fun f => fixedTableLoggedRun (R := fun _ => Bool) peek f ∅) =
      (fun f => (f false && f true, if f false then 2 else 1)) <$> ρ := by
  rw [map_bind, map_eq_pure_bind]
  refine bind_congr fun f => ?_
  rw [peek, fixedTableLoggedRun_hashQuery_bind, completeTable_empty]
  cases h : f false
  · simp
  · simp only [↓reduceIte, fixedTableLoggedRun_hashQuery_eq_pure]
    simp [completeTable]

private theorem prEvent_peek (ρ : ProbComp (Bool → Bool)) (E : Bool × ℕ → Prop) :
    Pr{let z ← (ρ >>= fun f => fixedTableLoggedRun (R := fun _ => Bool) peek f ∅)}[
      E (z.1.1, (freshKeysOfLog z.1.2).card)] =
    Pr{let f ← ρ}[E (f false && f true, if f false then 2 else 1)] := by
  have h := congrArg (fun m : ProbComp (Bool × ℕ) => Pr{let y ← m}[E y]) (peek_run ρ)
  simpa only [prEvent_map] using h

private theorem half : ((2 : ℕ) : ENNReal) / (Fintype.card (Bool × Bool) : ENNReal) = 1 / 2 := by
  rw [ENNReal.div_eq_div_iff] <;> norm_num

/-- Against independent cells, `peek` reads more than one key with probability `1/2`. By
`AgreeOnRestrictions.overflow` the same holds against one shared bit. -/
theorem peek_overflow :
    Pr{let z ← (separate >>= fun f => fixedTableLoggedRun (R := fun _ => Bool) peek f ∅)}[
      1 < (freshKeysOfLog z.1.2).card] = 1 / 2 := by
  rw [prEvent_peek separate (1 < ·.2), separate, prEvent_map, ← half,
    SampleableType.prEvent_uniformSample_eq_div_iff]
  decide

/-- `peek` accepts with probability `1/2` when the cells share a bit. -/
theorem peek_shared :
    Pr{let z ← (shared >>= fun f => fixedTableLoggedRun (R := fun _ => Bool) peek f ∅)}[
      z.1.1 = true] = 1 / 2 := by
  rw [prEvent_peek shared (·.1 = true), shared, prEvent_map, ← half,
    SampleableType.prEvent_uniformSample_eq_div_iff]
  decide

/-- `peek` accepts with probability `1/4` when the cells are independent. The gap of `1/4` to
`peek_shared` is positive and stays below the overflow probability `1/2`. -/
theorem peek_separate :
    Pr{let z ← (separate >>= fun f => fixedTableLoggedRun (R := fun _ => Bool) peek f ∅)}[
      z.1.1 = true] = 1 / 4 := by
  rw [prEvent_peek separate (·.1 = true), separate, prEvent_map,
    show (1 / 4 : ENNReal) = (1 : ℕ) / (Fintype.card (Bool × Bool) : ENNReal) by norm_num,
    SampleableType.prEvent_uniformSample_eq_div_iff]
  decide

/-- So `peek` has no budget of one key: the two laws of its output would agree otherwise. -/
example : ¬ ReadsAtMost (R := fun _ : Bool => Bool) 1 peek := fun h => by
  have := ((agree.loggedRun h).prEvent_eq (·.1.1 = true)).symm.trans peek_shared
  rw [peek_separate, ENNReal.div_eq_div_iff] at this <;> norm_num at this

/-- The overflow bound, instantiated: every view of the two runs is within `1/2`. -/
example {β : Type} [MeasurableSpace β]
    (view : (Bool × QueryLog (ofFn fun _ : Bool => Bool)) ×
      (ofFn fun _ : Bool => Bool).QueryCache → β) :
    measureETVDist
      (view <$> (shared >>= fun f => fixedTableLoggedRun (R := fun _ => Bool) peek f ∅))
      (view <$> (separate >>= fun f => fixedTableLoggedRun (R := fun _ => Bool) peek f ∅)) ≤
        1 / 2 :=
  peek_overflow ▸ agree.measureETVDist_le_overflow peek view

end ObservationBindTest
