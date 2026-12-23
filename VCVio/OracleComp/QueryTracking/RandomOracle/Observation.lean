/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.LoggedRun
public import VCVio.EvalDist.EvalDistEq
public import VCVio.EvalDist.MeasureTVDist.Event
import VCVio.OracleComp.EvalDist.Measure
import VCVio.OracleComp.EvalDist.Sum

/-!
# Bounded observations of persistent tables

An adaptive reader may use fresh private coins and repeat a request arbitrarily.
The probability of a particular transcript only depends on the table entries
it contains. Equality on small restrictions therefore suffices to preserve
the joint law of the output, ordered log and populated cache.
-/

public section

open OracleSpec

namespace OracleComp

variable {D α : Type} {R : D → Type}

/-- Two table sources give identical joint laws on every set of at most `q` keys. -/
@[expose] def AgreeOnRestrictions (q : ℕ) (μ ν : ProbComp ((d : D) → R d)) : Prop :=
  ∀ s : Finset D, s.card ≤ q →
    (fun f (i : s) => f i.val) <$> μ =ᵈ (fun f (i : s) => f i.val) <$> ν

variable [DecidableEq D]

/-- A bound on distinct keys in every possible fixed-table execution. -/
@[expose] def ReadsAtMost (q : ℕ) (p : OracleComp (unifSpec + ofFn R) α) : Prop :=
  ∀ g, ∀ z ∈ support (fixedTableLoggedRun p g ∅), (freshKeysOfLog z.1.2).card ≤ q

/-- An event supported on transcripts where two tables agree has the same probability
against either table, starting from any common cache. -/
theorem prEvent_fixedTableLoggedRun_eq_of_agree
    (p : OracleComp (unifSpec + ofFn R) α) (f g : (d : D) → R d)
    (cache : (ofFn R).QueryCache)
    (E : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache → Prop)
    (h : ∀ z, E z → ∀ i ∈ freshKeysOfLog z.1.2, f i = g i) :
    Pr{let z ← fixedTableLoggedRun p f cache}[E z] =
    Pr{let z ← fixedTableLoggedRun p g cache}[E z] := by
  induction p using OracleComp.inductionOn generalizing cache E with
  | pure a => rfl
  | query_bind t k ih =>
    rw [fixedTableLoggedRun_bind, fixedTableLoggedRun_bind]
    cases t with
    | inl n =>
      rw [fixedTableLoggedRun_uniformQuery, fixedTableLoggedRun_uniformQuery]
      simp only [bind_map_left, List.nil_append, Prod.mk.eta]
      apply prEvent_bind_congr
      intro u
      rw [prEvent_map, prEvent_map]
      exact ih u cache E h
    | inr d =>
      rw [fixedTableLoggedRun_hashQuery, fixedTableLoggedRun_hashQuery]
      simp only [bind_map_left]
      by_cases hd : f d = g d
      · have step :
            (((QueryImpl.ofFn f).liftTarget ProbComp).withCaching d).run cache =
            (((QueryImpl.ofFn g).liftTarget ProbComp).withCaching d).run cache := by
          cases hc : cache d with
          | none =>
            rw [QueryImpl.withCaching_run_none _ hc, QueryImpl.withCaching_run_none _ hc]
            simp [QueryImpl.ofFn_apply, hd]
          | some r =>
            rw [QueryImpl.withCaching_run_some _ hc, QueryImpl.withCaching_run_some _ hc]
        rw [step]
        apply prEvent_bind_congr
        intro y
        rw [prEvent_map, prEvent_map]
        apply ih
        intro z hz i hi
        exact h _ hz i (by simpa only [List.singleton_append, freshKeysOfLog_cons,
          Finset.mem_insert] using Or.inr hi)
      · have zero (u : (d : D) → R d) :
            Pr{let z ← ((((QueryImpl.ofFn u).liftTarget ProbComp).withCaching d).run cache >>=
              fun y => (fun z => ((z.1.1, [⟨d, y.1⟩] ++ z.1.2), z.2)) <$>
                fixedTableLoggedRun (k y.1) u y.2)}[E z] = 0 := by
          rw [prEvent_bind_eq_tsum]
          apply tsum_eq_zero_iff.mpr
          intro y
          rw [prEvent_map]
          exact mul_eq_zero_of_right _ (prEvent_eq_zero_of_forall_not _ _ fun z hz =>
            hd (h _ hz d (by simp)))
        exact (zero f).trans (zero g).symm

namespace AgreeOnRestrictions

variable {q : ℕ} {μ ν : ProbComp ((d : D) → R d)}
    (h : AgreeOnRestrictions q μ ν) (p : OracleComp (unifSpec + ofFn R) α)

include h

/-- A single transcript has the same probability in the two experiments whenever
its own keys fit the budget. Other runs may exceed the budget. -/
theorem transcript (z : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache)
    (hs : (freshKeysOfLog z.1.2).card ≤ q) :
    Pr{let y ← (μ >>= fun f => fixedTableLoggedRun p f ∅)}[y = z] =
    Pr{let y ← (ν >>= fun f => fixedTableLoggedRun p f ∅)}[y = z] := by
  let s := freshKeysOfLog z.1.2
  obtain ⟨base, _⟩ := support_nonempty μ
  let complete (u : (i : s) → R i.val) (i : D) : R i :=
    if hi : i ∈ s then u ⟨i, hi⟩ else base i
  let run := fun u => fixedTableLoggedRun p (complete u) ∅
  have restrict (ρ : ProbComp ((d : D) → R d)) :
      Pr{let y ← (ρ >>= fun f => fixedTableLoggedRun p f ∅)}[y = z] =
      Pr{let y ← ((fun f (i : s) => f i.val) <$> ρ >>= run)}[y = z] := by
    rw [bind_map_left]
    apply prEvent_bind_congr
    intro f
    apply prEvent_fixedTableLoggedRun_eq_of_agree
    rintro _ rfl i hi
    simp [complete, show i ∈ s from hi]
  exact (restrict μ).trans ((((h s hs).bind_left run).prEvent_eq (· = z)).trans (restrict ν).symm)

/-- Restricting the joint law to transcripts with at most `q` distinct keys gives
equal subprobabilities for every event. -/
theorem withinBudget (E : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache → Prop) :
    Pr{let z ← (μ >>= fun f => fixedTableLoggedRun p f ∅)}[
      E z ∧ (freshKeysOfLog z.1.2).card ≤ q] =
    Pr{let z ← (ν >>= fun f => fixedTableLoggedRun p f ∅)}[
      E z ∧ (freshKeysOfLog z.1.2).card ≤ q] := by
  classical
  rw [prEvent_eq_tsum_ite, prEvent_eq_tsum_ite]
  refine tsum_congr fun z => ?_
  by_cases hz : (freshKeysOfLog z.1.2).card ≤ q
  · rw [h.transcript p z hz]
  · simp [hz]

/-- Both readers exceed the distinct-key budget with the same probability. -/
theorem overflow :
    Pr{let z ← (μ >>= fun f => fixedTableLoggedRun p f ∅)}[q < (freshKeysOfLog z.1.2).card] =
    Pr{let z ← (ν >>= fun f => fixedTableLoggedRun p f ∅)}[q < (freshKeysOfLog z.1.2).card] := by
  simp_rw [← not_le, prEvent_not_eq_one_sub]
  simpa using congrArg (fun x : ENNReal => 1 - x) (h.withinBudget p (fun _ => True))

/-- A public view of the transcript has total variation at most the overflow
probability under either table source. -/
theorem measureETVDist_le_overflow {β : Type} [MeasurableSpace β]
    (view : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache → β) :
    measureETVDist (view <$> (μ >>= fun f => fixedTableLoggedRun p f ∅))
      (view <$> (ν >>= fun f => fixedTableLoggedRun p f ∅)) ≤
      Pr{let z ← (ν >>= fun f => fixedTableLoggedRun p f ∅)}[
        q < (freshKeysOfLog z.1.2).card] := by
  rw [← h.overflow p]
  apply measureETVDist_map_le_prEvent_of_agree _ _ view
    (fun z => q < (freshKeysOfLog z.1.2).card) _ (h.overflow p).ge
  intro E
  simpa only [not_lt] using h.withinBudget p E

end AgreeOnRestrictions

/-- Bounded adaptive observations agree, including repeated reads and fresh private draws. -/
theorem AgreeOnRestrictions.loggedRun {q : ℕ} {μ ν : ProbComp ((d : D) → R d)}
    (h : AgreeOnRestrictions q μ ν) {p : OracleComp (unifSpec + ofFn R) α}
    (hp : ReadsAtMost q p) :
    (μ >>= fun f => fixedTableLoggedRun p f ∅) =ᵈ
      (ν >>= fun f => fixedTableLoggedRun p f ∅) := by
  refine evalDistEq_of_forall_prEvent_eq_output fun z => ?_
  by_cases hs : (freshKeysOfLog z.1.2).card ≤ q
  · exact h.transcript p z hs
  · have zero (ρ : ProbComp ((d : D) → R d)) :
        Pr{let y ← (ρ >>= fun f => fixedTableLoggedRun p f ∅)}[y = z] = 0 := by
      apply prEvent_eq_zero_of_not_mem_support
      intro hz
      rw [mem_support_bind_iff] at hz
      obtain ⟨f, _, hf⟩ := hz
      exact hs (hp f z hf)
    exact (zero μ).trans (zero ν).symm

end OracleComp
