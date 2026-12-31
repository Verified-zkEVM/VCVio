/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.TableProjection
public import VCVio.EvalDist.EvalDistEq
public import VCVio.EvalDist.MeasureTVDist.Event
import VCVio.OracleComp.EvalDist.Measure
import VCVio.OracleComp.EvalDist.Sum

/-!
# Bounded observations of persistent tables

Two random tables `μ` and `ν` agree on restrictions of size `q` when they give the same joint law
to every set of at most `q` keys (`AgreeOnRestrictions`). An adaptive program that reads at most `q`
distinct keys of a table (`ReadsAtMost`) then has the same joint law of output, ordered log and
final cache against both (`AgreeOnRestrictions.loggedRun`). It may draw private coins and repeat a
request.

When `ν` is a uniform table, agreement is `q`-wise independence of the function family `μ`, and the
result says that `q`-wise independence resists adaptive distinguishers with `q` queries. The proof
compares the probability of one transcript under both tables: it depends only on the entries that
the transcript contains (`AgreeOnRestrictions.transcript`).

A program with no such bound is covered up to the event that it reads more than `q` keys. This event
has the same probability under both tables (`AgreeOnRestrictions.overflow`), and it bounds the total
variation distance of every view of the run (`AgreeOnRestrictions.measureETVDist_le_overflow`).

## References

* Itay Berman, Iftach Haitner, Ilan Komargodski and Moni Naor, *Hardness-Preserving Reductions via
  Cuckoo Hashing*, [arXiv:2105.01409](https://arxiv.org/abs/2105.01409), Section 2.3.3: `k`-wise
  independent families look random to adaptive distinguishers with `k` queries, and almost `k`-wise
  independent families are only guaranteed to resist non-adaptive ones.
-/

public section

open OracleSpec

namespace OracleComp

variable {D α : Type} {R : D → Type}

/-! ## Agreement on small restrictions -/

/-- Two random tables have the same joint law on every set of at most `q` keys. -/
@[expose] def AgreeOnRestrictions (q : ℕ) (μ ν : ProbComp ((d : D) → R d)) : Prop :=
  ∀ s : Finset D, s.card ≤ q → s.restrict <$> μ =ᵈ s.restrict <$> ν

namespace AgreeOnRestrictions

variable {q n : ℕ} {μ ν ρ : ProbComp ((d : D) → R d)}

@[refl] protected theorem refl (μ : ProbComp ((d : D) → R d)) : AgreeOnRestrictions q μ μ :=
  fun _ _ => .refl _

@[symm] protected theorem symm (h : AgreeOnRestrictions q μ ν) : AgreeOnRestrictions q ν μ :=
  fun s hs => (h s hs).symm

@[trans] protected theorem trans (h : AgreeOnRestrictions q μ ν)
    (h' : AgreeOnRestrictions q ν ρ) : AgreeOnRestrictions q μ ρ :=
  fun s hs => (h s hs).trans (h' s hs)

/-- Agreement at a budget gives agreement at every smaller one. -/
theorem mono (h : AgreeOnRestrictions q μ ν) (hq : n ≤ q) : AgreeOnRestrictions n μ ν :=
  fun s hs => h s (hs.trans hq)

/-- Tables with the same law agree at every budget. -/
theorem of_evalDistEq (h : μ =ᵈ ν) : AgreeOnRestrictions q μ ν := fun _ _ => h.map _

end AgreeOnRestrictions

/-- Agreement in terms of events: at any at most `q` keys, given answers have the same probability
under both tables. -/
theorem agreeOnRestrictions_iff_prEvent {q : ℕ} {μ ν : ProbComp ((d : D) → R d)} :
    AgreeOnRestrictions q μ ν ↔ ∀ s : Finset D, s.card ≤ q → ∀ y : (d : D) → R d,
      Pr{let f ← μ}[∀ i ∈ s, f i = y i] = Pr{let f ← ν}[∀ i ∈ s, f i = y i] := by
  classical
  refine ⟨fun h s hs y => ?_, fun h s hs => evalDistEq_of_forall_prEvent_eq_output fun z => ?_⟩
  · simpa [prEvent_map, funext_iff] using (h s hs).prEvent_eq (· = s.restrict y)
  · obtain ⟨base, -⟩ := support_nonempty μ
    have hz (f : (d : D) → R d) : s.restrict f = z ↔
        ∀ i ∈ s, f i = if hi : i ∈ s then z ⟨i, hi⟩ else base i := by
      simp +contextual [funext_iff]
    simpa only [prEvent_map, hz] using h s hs _

/-- At a budget of the size of the domain, agreement is equality in distribution. -/
theorem agreeOnRestrictions_iff_evalDistEq [Fintype D] {q : ℕ} (hq : Fintype.card D ≤ q)
    {μ ν : ProbComp ((d : D) → R d)} : AgreeOnRestrictions q μ ν ↔ μ =ᵈ ν := by
  refine ⟨fun h => ?_, .of_evalDistEq⟩
  simpa [Functor.map_map] using
    (h Finset.univ hq).map fun f d => f ⟨d, Finset.mem_univ d⟩

variable [DecidableEq D]

/-- Against every fixed table, every possible run of `p` from the empty cache reads at most `q`
distinct keys. Repeated requests count once and private draws are free. -/
@[expose] def ReadsAtMost (q : ℕ) (p : OracleComp (unifSpec + ofFn R) α) : Prop :=
  ∀ g, ∀ z ∈ support (fixedTableLoggedRun p g ∅), (freshKeysOfLog z.1.2).card ≤ q

/-- The budget can be read off the log of a run that asks the table directly, with no cache. -/
theorem readsAtMost_iff_log {q : ℕ} {p : OracleComp (unifSpec + ofFn R) α} :
    ReadsAtMost q p ↔ ∀ g : (d : D) → R d, ∀ z ∈ support (simulateQ (unifSpec.passthrough +
      ((QueryImpl.ofFn g).liftTarget ProbComp).withLogging) p).run,
        (freshKeysOfLog z.2).card ≤ q := by
  refine forall_congr' fun g => ?_
  have h := fst_map_fixedTableLoggedRun p g ∅
  rw [completeTable_empty] at h
  simp only [← h, support_map, Set.forall_mem_image]

/-! ## One transcript under two tables -/

/-- If two tables agree on the keys of every run in the event `E`, then `E` has the same probability
against either table, from any common cache. -/
theorem prEvent_fixedTableLoggedRun_eq_of_agree
    (p : OracleComp (unifSpec + ofFn R) α) (f g : (d : D) → R d)
    (cache : (ofFn R).QueryCache)
    (E : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache → Prop)
    (h : ∀ z, E z → ∀ i ∈ freshKeysOfLog z.1.2, f i = g i) :
    Pr{let z ← fixedTableLoggedRun p f cache}[E z] =
    Pr{let z ← fixedTableLoggedRun p g cache}[E z] := by
  induction p using OracleComp.inductionOn generalizing cache E with
  | pure a => simp
  | query_bind t k ih =>
    cases t with
    | inl n =>
      rw [fixedTableLoggedRun_uniformQuery_bind, fixedTableLoggedRun_uniformQuery_bind]
      exact prEvent_bind_congr _ _ _ _ _ fun u => ih u cache E h
    | inr d =>
      rw [fixedTableLoggedRun_hashQuery_bind, fixedTableLoggedRun_hashQuery_bind, prEvent_map,
        prEvent_map]
      by_cases hd : f d = g d
      · rw [show completeTable cache f d = completeTable cache g d by simp [completeTable, hd]]
        exact ih _ _ _ fun z hz i hi => h _ hz i (by simp [hi])
      · have zero (z : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache) (y : R d) :
            ¬ E ((z.1.1, ⟨d, y⟩ :: z.1.2), z.2) := fun hz => hd (h _ hz d (by simp))
        simp [zero]

namespace AgreeOnRestrictions

variable {q : ℕ} {μ ν : ProbComp ((d : D) → R d)}
    (h : AgreeOnRestrictions q μ ν) (p : OracleComp (unifSpec + ofFn R) α)

include h

/-- A transcript with at most `q` distinct keys has the same probability under both tables.
Other runs of the program may read more keys. -/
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
      Pr{let y ← (s.restrict <$> ρ >>= run)}[y = z] := by
    rw [bind_map_left]
    refine prEvent_bind_congr _ _ _ _ _ fun f =>
      prEvent_fixedTableLoggedRun_eq_of_agree _ _ _ _ _ ?_
    rintro _ rfl i hi
    simp [complete, show i ∈ s from hi]
  exact (restrict μ).trans ((((h s hs).bind_left run).prEvent_eq (· = z)).trans (restrict ν).symm)

/-- Every event restricted to runs with at most `q` distinct keys has the same probability under
both tables. -/
theorem withinBudget (E : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache → Prop) :
    Pr{let z ← (μ >>= fun f => fixedTableLoggedRun p f ∅)}[
      E z ∧ (freshKeysOfLog z.1.2).card ≤ q] =
    Pr{let z ← (ν >>= fun f => fixedTableLoggedRun p f ∅)}[
      E z ∧ (freshKeysOfLog z.1.2).card ≤ q] := by
  classical
  rw [prEvent_eq_tsum_ite, prEvent_eq_tsum_ite]
  refine tsum_congr fun z => ?_
  split_ifs with hz
  exacts [h.transcript p z hz.2, rfl]

/-- The program reads more than `q` distinct keys with the same probability under both tables. -/
theorem overflow :
    Pr{let z ← (μ >>= fun f => fixedTableLoggedRun p f ∅)}[q < (freshKeysOfLog z.1.2).card] =
    Pr{let z ← (ν >>= fun f => fixedTableLoggedRun p f ∅)}[q < (freshKeysOfLog z.1.2).card] := by
  simp_rw [← not_le, prEvent_not_eq_one_sub]
  simpa using congrArg (fun x : ENNReal => 1 - x) (h.withinBudget p (fun _ => True))

/-- The total variation distance of any view of the run under the two tables is at most the
probability, under `ν`, that the program reads more than `q` distinct keys. By `overflow`, this is
also the probability under `μ`. -/
theorem measureETVDist_le_overflow {β : Type} [MeasurableSpace β]
    (view : (α × QueryLog (ofFn R)) × (ofFn R).QueryCache → β) :
    measureETVDist (view <$> (μ >>= fun f => fixedTableLoggedRun p f ∅))
      (view <$> (ν >>= fun f => fixedTableLoggedRun p f ∅)) ≤
      Pr{let z ← (ν >>= fun f => fixedTableLoggedRun p f ∅)}[
        q < (freshKeysOfLog z.1.2).card] := by
  rw [← h.overflow p]
  refine measureETVDist_map_le_prEvent_of_agree _ _ view
    (fun z => q < (freshKeysOfLog z.1.2).card) (fun E => ?_) (h.overflow p).ge
  simpa only [not_lt] using h.withinBudget p E

variable {p}

/-- **Bounded adaptive programs cannot tell the tables apart.** A program that reads at most `q`
distinct keys has the same joint law of output, ordered log and final cache under both tables. -/
theorem loggedRun (hp : ReadsAtMost q p) :
    (μ >>= fun f => fixedTableLoggedRun p f ∅) =ᵈ
      (ν >>= fun f => fixedTableLoggedRun p f ∅) := by
  refine evalDistEq_of_forall_prEvent_eq_output fun z => ?_
  have hb (ρ : ProbComp ((d : D) → R d)) := prEvent_congr_of_support
    (ρ >>= fun f => fixedTableLoggedRun p f ∅) (· = z)
    (fun y => y = z ∧ (freshKeysOfLog y.1.2).card ≤ q) fun y hy => by
      obtain ⟨f, -, hf⟩ := (mem_support_bind_iff _ _ _).1 hy
      simp [hp f y hf]
  rw [hb, hb, h.withinBudget]

end AgreeOnRestrictions

/-- A program that reads at most `q` distinct keys has the same output law when the tables answer
its hash queries directly, with no log and no cache. -/
theorem AgreeOnRestrictions.simulateQ {q : ℕ} {μ ν : ProbComp ((d : D) → R d)}
    (h : AgreeOnRestrictions q μ ν) {p : OracleComp (unifSpec + ofFn R) α}
    (hp : ReadsAtMost q p) :
    (μ >>= fun f => simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn f)) p) =ᵈ
      (ν >>= fun f => simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn f)) p) := by
  simpa only [map_bind, fst_fst_map_fixedTableLoggedRun, completeTable_empty] using
    (h.loggedRun hp).map (fun z => z.1.1)

end OracleComp
