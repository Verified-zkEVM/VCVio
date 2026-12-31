/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.Rewinding.ThresholdSound
public import VCVio.CryptoFoundations.Rewinding.ThresholdEager
public import VCVio.CryptoFoundations.Rewinding.ThresholdStep
public import VCVio.CryptoFoundations.Rewinding.ThresholdBounds

/-!
# Counted semantics of recursive threshold extraction

The complete-run counter records only acceptance-oracle queries. Each recursive node composes
independent counted child attempts, preserving both their successes and their costs.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace Rewinding

/-- Interpreting a threshold finder counts each acceptance call and leaves sampling free. -/
theorem simulateQ_counted_thresholdFinderWithPools (n : ℕ) (C : Fin n → Type)
    (k : Fin n → ℕ) (pools : (i : Fin n) → List (C i)) (f : ((i : Fin n) → C i) → Bool) :
    simulateQ (coins (S := ℕ) + counted f) (thresholdFinderWithPools n C k pools) =
      thresholdProgram (fun j => StateT.lift (ProbComp.uniformFin j)) n C k pools (counted f) := by
  rw [simulateQ_thresholdFinderWithPools]
  rfl

/-- Starting a recursive attempt with an offset adds that offset to its final cost. -/
theorem thresholdProgram_counted_run (n : ℕ) (C : Fin n → Type)
    (k : Fin n → ℕ) (pools : (i : Fin n) → List (C i))
    (f : ((i : Fin n) → C i) → Bool) (count : ℕ) :
    (thresholdProgram (fun j => StateT.lift (ProbComp.uniformFin j)) n C k pools
      (counted f)).run count =
      (fun z => (z.1, count + z.2)) <$> runFinder (thresholdFinderWithPools n C k pools) f := by
  rw [← simulateQ_counted_thresholdFinderWithPools]
  simpa only [Nat.zero_add, Nat.add_zero, Nat.add_comm, runFinder] using
    counted_run_add f (thresholdFinderWithPools n C k pools) 0 count

/-- The counted successor round is a threshold step over independently counted child attempts.
-/
theorem runFinder_thresholdFinderWithPools_succ (n : ℕ) (C : Fin (n + 1) → Type)
    (k : Fin (n + 1) → ℕ) (pools : (i : Fin (n + 1)) → List (C i))
    (f : ((i : Fin (n + 1)) → C i) → Bool) :
    runFinder (thresholdFinderWithPools (n + 1) C k pools) f =
      (fun z => (z.1.bind assembleChildren, z.2)) <$>
        (thresholdChildren (fun j => StateT.lift (ProbComp.uniformFin j))
          (chargedChild (fun c =>
            (fun z => (z.1.map (fun t => (c, t)), z.2)) <$>
              runFinder (thresholdFinderWithPools n (fun i => C i.succ)
                (fun i => k i.succ) (fun i => pools i.succ)) (fun q => f (Fin.cons c q))))
          (k 0) (pools 0)).run 0 := by
  rw [runFinder, simulateQ_counted_thresholdFinderWithPools, thresholdProgram, bind_pure_comp,
    StateT.run_map]
  congr 3
  funext c
  refine StateT.ext fun count => ?_
  rw [StateT.run_bind]
  refine (congrArg (· >>= _) (thresholdProgram_counted_run n (fun i => C i.succ)
    (fun i => k i.succ) (fun i => pools i.succ) (fun q => f (Fin.cons c q)) count)).trans ?_
  simp [chargedChild]

/-- Successful stateful threshold attempts return exactly the requested number of children. -/
theorem length_thresholdChildren_run {C W : Type}
    (sample : (j : ℕ) → ProbComp (Fin (j + 1))) (child : C → StateT ℕ ProbComp (Option W))
    (k : ℕ) (pool : List C) (count : ℕ) (z : Option (List W) × ℕ)
    (hz : z ∈ support
      ((thresholdChildren (fun j => StateT.lift (sample j)) child k pool).run count))
    (ws : List W) (hws : z.1 = some ws) : ws.length = k := by
  rcases k with _ | r
  · simp_all [thresholdChildren]
  rcases pool with _ | ⟨c, cs⟩
  · simp_all [thresholdChildren]
  simp only [thresholdChildren, StateT.run_bind, StateT.run_lift, mem_support_bind_iff] at hz
  obtain ⟨i, -, ⟨_ | w, s⟩, -, hz⟩ := hz
  · simp_all
  · simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨tail, -, rfl⟩ := hz
    grind

/-- Assembly succeeds precisely when the list has the required length. -/
@[simp, grind =]
theorem isSome_assembleChildren {n : ℕ} {C : Fin (n + 1) → Type} {k : Fin (n + 1) → ℕ}
    (ws : List (C 0 × VecTree (fun i : Fin n => C i.succ) (fun i => k i.succ))) :
    (assembleChildren (C := C) (k := k) ws).isSome ↔ ws.length = k 0 := by
  unfold assembleChildren
  split <;> simp_all

/-- A successful attempt of the required length survives assembly. -/
theorem isSome_bind_assembleChildren {n : ℕ} {C : Fin (n + 1) → Type} {k : Fin (n + 1) → ℕ}
    (o : Option (List (C 0 × VecTree (fun i : Fin n => C i.succ) (fun i => k i.succ))))
    (hlen : ∀ ws, o = some ws → ws.length = k 0) :
    (o.bind (assembleChildren (C := C) (k := k))).isSome = o.isSome := by
  cases o with
  | none => rfl
  | some ws => simp [hlen ws rfl]

/-- Assembling a correctly sized child list preserves whether an attempt succeeded. -/
theorem prEvent_assembleChildren {n : ℕ} {C : Fin (n + 1) → Type}
    {k : Fin (n + 1) → ℕ}
    (mx : ProbComp (Option (List
      (C 0 × VecTree (fun i : Fin n => C i.succ) (fun i => k i.succ))) × ℕ))
    (hlen : ∀ z ∈ support mx, ∀ ws, z.1 = some ws → ws.length = k 0) :
    Pr{let z ← (fun z => (z.1.bind assembleChildren, z.2)) <$> mx}[z.1.isSome] =
      Pr{let z ← mx}[z.1.isSome] := by
  rw [prEvent_map]
  apply prEvent_congr_of_support
  intro z hz
  rw [isSome_bind_assembleChildren z.1 (hlen z hz)]

/-- The executable challenge pool lists exactly the finite challenge set. -/
@[simp, grind =]
theorem toFinset_challengePool (C : Type) [SampleableType C] [DecidableEq C] [Fintype C] :
    (challengePool C).toFinset = Finset.univ :=
  Finset.eq_univ_of_forall fun c => List.mem_toFinset.mpr (mem_challengePool c)

/-- The executable challenge pool has the cardinality of its challenge type. -/
@[simp, grind =]
theorem length_challengePool (C : Type) [SampleableType C] [DecidableEq C] [Fintype C] :
    (challengePool C).length = Fintype.card C := by
  rw [← List.toFinset_card_of_nodup (nodup_challengePool C), toFinset_challengePool,
    Finset.card_univ]

/-- Summing over the executable challenge pool is the finite sum over all challenges. -/
theorem sum_challengePool {C M : Type} [SampleableType C] [DecidableEq C] [Fintype C]
    [AddCommMonoid M] (g : C → M) :
    ((challengePool C).map g).sum = ∑ c, g c := by
  rw [← List.sum_toFinset g (nodup_challengePool C), toFinset_challengePool]

end Rewinding
