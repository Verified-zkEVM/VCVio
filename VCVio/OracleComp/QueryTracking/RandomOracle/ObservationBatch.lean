/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.Observation
import VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable

/-!
# Fixed batches characterize bounded adaptive observation

A fixed list of requests can recover a whole table restriction. Thus testing all
small restrictions and testing all adaptive readers with a distinct-key budget
give the same equivalence relation on table sources.
-/

public section
open OracleSpec
namespace OracleComp

variable {D : Type} {R : D → Type} [DecidableEq D]

/-- Read a list in order into a copy of a public default table. -/
@[expose] def readInto (base : (d : D) → R d) :
    List D → OracleComp (unifSpec + ofFn R) ((d : D) → R d)
  | [] => pure base
  | i :: is => liftM ((unifSpec + ofFn R).query (.inr i)) >>= fun y =>
      readInto (Function.update base i y) is

private theorem readInto_run (is : List D) (base g : (d : D) → R d) (c : (ofFn R).QueryCache) :
    ∃ z, fixedTableLoggedRun (readInto base is) (completeTable c g) c = pure z ∧
      freshKeysOfLog z.1.2 = is.toFinset ∧
        ∀ i, z.1.1 i = if i ∈ is then completeTable c g i else base i := by
  induction is generalizing base c with
  | nil => exact ⟨((base, []), c), by simp [readInto, fixedTableLoggedRun]⟩
  | cons i is ih =>
    rw [readInto, fixedTableLoggedRun_bind, fixedTableLoggedRun_hashQuery]
    have step : ∃ c', (((QueryImpl.ofFn (completeTable c g)).liftTarget ProbComp).withCaching i).run
        c = pure (completeTable c g i, c') ∧ completeTable c' g = completeTable c g := by
      cases hc : c i with
      | none =>
        refine ⟨_, ?_, completeTable_cacheQuery_value c g i⟩
        rw [QueryImpl.withCaching_run_none _ hc]
        rfl
      | some x =>
        refine ⟨c, ?_, rfl⟩
        rw [QueryImpl.withCaching_run_some _ hc]
        simp [completeTable, hc]
    obtain ⟨c', hc', he⟩ := step
    obtain ⟨z, hz, hk, ha⟩ := ih (Function.update base i (completeTable c g i)) c'
    rw [he] at hz ha
    simp only [hc', map_pure, pure_bind, hz, List.singleton_append]
    exact ⟨_, rfl, by simp [hk], by
      intro j
      by_cases h : j = i
      · subst j
        simp [ha]
      · simp [ha, h]⟩

/-- A reader for any statistic of a fixed restriction, with its distinct-key certificate. -/
theorem exists_restriction_reader {q : ℕ} {X : Type} (base : ∀ d, R d)
    (s : Finset D) (hs : s.card ≤ q) (stat : ((i : s) → R i.val) → X) :
    ∃ p : OracleComp (unifSpec + ofFn R) X, ReadsAtMost q p ∧
      ∀ g, (fun z => z.1.1) <$> fixedTableLoggedRun p g ∅ =
        pure (stat fun i => g i.val) := by
  let p := readInto base s.toList >>= fun f => pure (stat fun i => f i.val)
  have probe (g : (d : D) → R d) :
      ∃ z, fixedTableLoggedRun p g ∅ = pure z ∧ freshKeysOfLog z.1.2 = s ∧
        z.1.1 = stat (fun i => g i.val) := by
    obtain ⟨z, hz, hk, ha⟩ := readInto_run s.toList base g ∅
    rw [completeTable_empty] at hz ha
    have he : (fun i : s => z.1.1 i.val) = fun i : s => g i.val := by
      funext i
      simp [ha, i.property]
    unfold p
    rw [fixedTableLoggedRun_bind, hz, pure_bind]
    simp [fixedTableLoggedRun, he, hk]
  refine ⟨p, ?_, ?_⟩
  · intro g y hy
    obtain ⟨z, hz, hk, _⟩ := probe g
    rw [hz, mem_support_pure_iff] at hy
    rwa [hy, hk]
  · intro g
    obtain ⟨z, hz, _, he⟩ := probe g
    rw [hz, map_pure, he]

/-- All adaptive readers of at most `q` distinct keys see identical joint observations
exactly when all restrictions to at most `q` keys agree in law. -/
theorem agreeOnRestrictions_iff_loggedRun {q : ℕ} (μ ν : ProbComp ((d : D) → R d)) :
    AgreeOnRestrictions q μ ν ↔
      ∀ {α : Type} (p : OracleComp (unifSpec + ofFn R) α), ReadsAtMost q p →
        (μ >>= fun f => fixedTableLoggedRun p f ∅) =ᵈ
          (ν >>= fun f => fixedTableLoggedRun p f ∅) := by
  refine ⟨fun h _ _ hp => h.loggedRun hp, ?_⟩
  intro h s hs
  obtain ⟨base, _⟩ := support_nonempty μ
  obtain ⟨p, hp, he⟩ := exists_restriction_reader base s hs id
  have e := (h p hp).map (fun z => z.1.1)
  simpa only [map_bind, he, id_eq, bind_pure_comp] using e

/-- Equality of the acceptance probability of every bounded Boolean test suffices. -/
theorem agreeOnRestrictions_of_bool {q : ℕ} (μ ν : ProbComp ((d : D) → R d))
    (h : ∀ p : OracleComp (unifSpec + ofFn R) Bool, ReadsAtMost q p →
      Pr{let z ← (μ >>= fun f => fixedTableLoggedRun p f ∅)}[z.1.1 = true] =
        Pr{let z ← (ν >>= fun f => fixedTableLoggedRun p f ∅)}[z.1.1 = true]) :
    AgreeOnRestrictions q μ ν := by
  classical
  intro s hs
  refine evalDistEq_of_forall_prEvent_eq_output fun x => ?_
  obtain ⟨base, _⟩ := support_nonempty μ
  obtain ⟨p, hp, he⟩ := exists_restriction_reader base s hs (fun y => decide (y = x))
  have test (ρ : ProbComp ((d : D) → R d)) :
      Pr{let z ← (ρ >>= fun f => fixedTableLoggedRun p f ∅)}[z.1.1 = true] =
        Pr{let y ← ((fun f (i : s) => f i.val) <$> ρ)}[y = x] := by
    have he' := congrArg (fun m : ProbComp Bool => Pr{let z ← m}[z = true])
      (show (fun z => z.1.1) <$> (ρ >>= fun f => fixedTableLoggedRun p f ∅) =
        (fun f => decide ((fun i : s => f i.val) = x)) <$> ρ by
        simp only [map_bind, he, bind_pure_comp])
    simpa only [prEvent_map, decide_eq_true_eq] using he'
  rw [← test, ← test]
  exact h p hp

end OracleComp
