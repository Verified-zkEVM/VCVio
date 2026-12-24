/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.OracleComp.QueryTracking.RandomOracle.CachePartial
public import VCVio.OracleComp.QueryTracking.QueryBound.Simulation
public import VCVio.OracleComp.QueryTracking.WriterCost
public import VCVio.OracleComp.SimSemantics.StateT.PreservesInv
public import VCVio.EvalDist.Monad.Measure
public import VCVio.EvalDist.ProbabilityNotation

/-!
# The fresh-answer bound for a shared lazy random oracle

A bad event of a random-oracle run is typically a predicate on the answer table that, once it
holds, keeps holding, and that a *fresh* answer makes fire with mass at most `ε` whatever the
query and whatever the not-yet-firing table.  This module turns that per-answer bound into a
bound on the whole run: along a run of `unifFwdImpl spec + spec.randomOracle` started from the
empty cache, such a predicate holds of the final cache with mass at most `q * ε` on the paths
whose final cache has at most `q` entries (`evalDist_run_setOf_le_of_fresh_bound`).

The engine is `evalDist_apply_setOf_and_le_of_potential`: for an arbitrary
`QueryImpl spec (StateT σ ProbComp)`, an arbitrary state predicate `P` and an arbitrary potential
`Φ` that never decreases along a step, if every step out of a non-firing state is either
deterministic and still non-firing, or a sample whose firing mass is at most the increment of `Φ`
that the step pays, then the mass of the paths that fire with `Φ ≤ K` is at most `K - Φ s`.  The
cache-size potential `enncard · * ε` instantiates this, since a fresh answer pays exactly `ε`.

The engine is the instance `g = pure` of `evalDist_bind_apply_setOf_and_le_of_potential`, which
follows the run by a terminal continuation `g` on its final output and state, charged by its own
hypothesis: from a final state where `P` fails, `g` fires its event below the budget `K` with mass
at most `K - Φ`, and never lowers the potential.  Taking `g` to be an independent draw
`x ← mx`, whose hazard `H x` fires at each final state with probability at most a weight `c`,
gives `prEvent_bind_draw_and_le_of_potential`, which charges the draw `c` on top of the
potential.  The continuation and draw forms take the engine's step condition as one hypothesis
`IsPotentialStep so P Φ`, which `IsPotentialStep.of_evalDist` builds from the engine's two
unfolded hypotheses.

Under a budget of `q` public-hash queries (`IsQueryBoundP oa (·.isRight) q`), every final cache
of a run from the empty cache has at most `q` entries
(`enncard_le_of_mem_support_run_unifFwdImpl_add_randomOracle`), so the cache-size conjunct of the
fresh-answer bound is discharged and the bad predicate holds of the final cache with probability
at most `q * ε` (`prEvent_run_le_of_fresh_bound_of_isQueryBoundP`).  The private-sampling
queries of `unifSpec` are free: the adversary may use arbitrarily many private coins.

## Scope

* No bad event is defined here and no union bound over several bad events is taken.  For the
  engine, `P` is an arbitrary predicate on the state and `Φ` an arbitrary `ℝ≥0∞`-valued
  potential; for the fresh-answer bound, `P` is an arbitrary predicate on the cache, and the only
  thing assumed of it is that it does not hold of the empty cache and that a fresh answer makes
  it fire with mass at most `ε`.
* Unlike `OracleComp.prEvent_randomOracle_le_of_bad_queries`, the budgeted fresh-answer bound
  allows private coins.  Unlike `OracleComp.prEvent_randomOracle_le_expectedFreshQueryCharge`, it
  is pathwise (`q * ε` under `IsQueryBoundP`) rather than an expected charge, and it bounds a
  predicate of the final cache rather than an event of the output.
* `hfresh` demands one `ε` uniformly over every non-firing cache, so the theorem bounds
  *target-hitting* events: those whose set of firing fresh answers stays small however full the
  cache already is.  A bad event whose fresh-answer bad set grows with the cache — any collision
  event — admits no `ε < 1`, because an injective cache covering the range does not yet fire
  while every fresh answer makes it fire.  Such an event must carry the budget in the predicate
  itself, as `P c := … ∧ QueryCache.enncard c ≤ q`, which then satisfies `hfresh` with an `ε`
  proportional to `q` over the size of the range.
* The measurable-space arguments of the `𝒟[…] {z | …}` statements are pinned to `⊤` by a `letI`
  inside the statement rather than taken as instance arguments: the induction of the engine
  changes the result type, so no instance argument could be fixed across it.  The continuation
  forms pin `⊤` on their result type as well, so that their `g = pure` instance is the engine's
  statement.  Pinning `⊤` is lossless wherever `DiscreteMeasurableSpace` holds, since that
  instance makes every set measurable and so equals `⊤`; the statement is therefore the one a
  `[MeasurableSpace] [DiscreteMeasurableSpace]` formulation would give, and strictly stronger in
  general.  A consumer must fix `⊤` as well, and rewriting a set equality under such a `𝒟[…]`
  needs `simp [h]` rather than `rw [h]`, since the instance is not syntactically the ambient one.
  The `prEvent_…` forms state the same bounds with the events observed in `Prop` by
  `Pr{…}[…]`, and take no measurable-space argument at all.
* `ε` is an arbitrary `ℝ≥0∞ ≠ ⊤`.  The uniform instance `ε = k / |spec.Range t|` for a bad set of
  at most `k` answers is `SampleableType.evalDist_uniformSample_le_of_encard_le`.
* Nothing here is quantum: `spec.randomOracle` is a classical lazily-sampled table and `enncard`
  is a classical query count.

## Labels

*The potential engine*:

* `OracleComp.le_of_mem_support_run_simulateQ_of_step`, `OracleComp.IsPotentialStep`,
  `OracleComp.IsPotentialStep.of_evalDist`, `OracleComp.IsPotentialStep.passthrough_add`,
  `OracleComp.evalDist_bind_apply_setOf_and_le_of_potential`,
  `OracleComp.evalDist_apply_setOf_and_le_of_potential`,
  `OracleComp.prEvent_and_le_of_potential`, `OracleComp.prEvent_bind_and_le_of_potential`,
  `OracleComp.prEvent_bind_draw_and_le_of_potential`,
  `OracleComp.prEvent_run_add_initial_potential_le_expected_final`.

*Step shapes of the shared lazy oracle*:

* `OracleComp.exists_run_unifFwdImpl_add_randomOracle_inl`.

*The fresh-answer bound*:

* `OracleComp.evalDist_run_setOf_le_of_fresh_bound`, `OracleComp.prEvent_run_le_of_fresh_bound`.

*The fresh-answer bound under a query budget*:

* `OracleComp.enncard_le_of_mem_support_run_unifFwdImpl_add_randomOracle`,
  `OracleComp.prEvent_run_le_of_fresh_bound_of_isQueryBoundP`.

*A bad cached answer*: `QueryCache.HasBadAnswer bad` says that some cached answer is bad at its
key. A run with at most `q` keyed queries ends with a bad cached answer with probability at most
`q * ⨆ t, ε t` when `ε t` bounds the probability of a bad uniform answer at `t`
(`OracleComp.prEvent_run_hasBadAnswer_le`).
-/

public section

open OracleSpec MeasureTheory
open scoped ENNReal

namespace OracleComp

/-! ## The potential engine -/

section Potential

variable {ι : Type} {spec : OracleSpec ι} {σ α τ : Type}

/-- A potential that never decreases along a step never decreases along a whole run. -/
theorem le_of_mem_support_run_simulateQ_of_step (so : QueryImpl spec (StateT σ ProbComp))
    (Φ : σ → ℝ≥0∞) (hmono : ∀ (t : spec.Domain) (s : σ), ∀ z ∈ support ((so t).run s), Φ s ≤ Φ z.2)
    (oa : OracleComp spec α) (s : σ) {z : α × σ} (hz : z ∈ support ((simulateQ so oa).run s)) :
    Φ s ≤ Φ z.2 :=
  simulateQ_run_preservesInv so (Φ s ≤ Φ ·) (fun t s' hs' z hz => hs'.trans (hmono t s' z hz))
    oa s le_rfl z hz

/-- A handler `so` charges the bad predicate `P` to the potential `Φ`: no step lowers `Φ`, and
every step out of a state where `P` fails is either deterministic and lands again where `P`
fails, or a sample `samp` with state update `upd` that fires `P` with probability at most a
weight `w` that the step adds to `Φ`. -/
structure IsPotentialStep (so : QueryImpl spec (StateT σ ProbComp)) (P : σ → Prop)
    (Φ : σ → ℝ≥0∞) : Prop where
  /-- No step lowers the potential. -/
  mono : ∀ (t : spec.Domain) (s : σ), ∀ z ∈ support ((so t).run s), Φ s ≤ Φ z.2
  /-- A step out of a state where `P` fails is deterministic and lands again where `P` fails, or
  is a sample whose probability of firing `P` is at most a weight that it adds to `Φ`. -/
  step : ∀ (t : spec.Domain) (s : σ), ¬ P s →
    (∃ a s', (so t).run s = pure (a, s') ∧ ¬ P s') ∨
    (∃ (samp : ProbComp (spec.Range t)) (upd : spec.Range t → σ) (w : ℝ≥0∞),
      (so t).run s = (fun u => (u, upd u)) <$> samp ∧
      Pr{let u ← samp}[P (upd u)] ≤ w ∧
      ∀ u, w + Φ s ≤ Φ (upd u))

/-- A handler charges `P` to `Φ` as soon as no step lowers `Φ` and every step out of a state
where `P` fails is either deterministic and lands again where `P` fails, or a sample `samp` with
state update `upd` whose firing mass `𝒟[samp] {u | P (upd u)}` is at most a weight `w` that the
step adds to `Φ`. -/
theorem IsPotentialStep.of_evalDist {so : QueryImpl spec (StateT σ ProbComp)} {P : σ → Prop}
    {Φ : σ → ℝ≥0∞}
    (hmono : ∀ (t : spec.Domain) (s : σ), ∀ z ∈ support ((so t).run s), Φ s ≤ Φ z.2)
    (hstep : ∀ (t : spec.Domain) (s : σ), ¬ P s →
      (∃ a s', (so t).run s = pure (a, s') ∧ ¬ P s') ∨
      (∃ (samp : ProbComp (spec.Range t)) (upd : spec.Range t → σ) (w : ℝ≥0∞),
        (so t).run s = (fun u => (u, upd u)) <$> samp ∧
        (letI : MeasurableSpace (spec.Range t) := ⊤; 𝒟[samp] {u | P (upd u)} ≤ w) ∧
        ∀ u, w + Φ s ≤ Φ (upd u))) :
    IsPotentialStep so P Φ where
  mono := hmono
  step t s hs := (hstep t s hs).imp id fun ⟨samp, upd, w, hrun, hw, hΦ⟩ =>
    ⟨samp, upd, w, hrun, by
      let _ : MeasurableSpace (spec.Range t) := ⊤
      rwa [prEvent_eq_evalDist_of_discrete], hΦ⟩

/-- Forwarding uniform draws beside a handler preserves its potential step, since a draw leaves
the state alone. For the random oracle this is the step of `OracleSpec.romImpl`. -/
theorem IsPotentialStep.passthrough_add {so : QueryImpl spec (StateT σ ProbComp)} {P : σ → Prop}
    {Φ : σ → ℝ≥0∞} (h : IsPotentialStep so P Φ) :
    IsPotentialStep (unifSpec.passthrough + so) P Φ := by
  have draw (n : unifSpec.Domain) (s : σ) : ((unifSpec.passthrough + so) (.inl n)).run s =
      (fun u => (u, s)) <$> (liftM (OracleSpec.query n) : ProbComp (unifSpec.Range n)) := by
    simp
  constructor
  · rintro (n | t) s z hz
    · rw [draw, support_map] at hz
      obtain ⟨_, _, rfl⟩ := hz
      exact le_rfl
    · exact h.mono t s z hz
  · rintro (n | t) s hs
    · exact .inr ⟨_, fun _ => s, 0, draw n s, by simp [hs], by simp⟩
    · exact h.step t s hs

/-- **The potential-charged first-fire bound with a terminal continuation.**  The handler `so`
charges the bad predicate `P` to the potential `Φ` (`IsPotentialStep`).  The run is followed by a
continuation `g` on its final output and state, whose result carries an event `Q` and a potential
`Ψ`: `g` never yields a `Ψ` below the `Φ` of the state it starts from, and from a final state
where `P` fails it fires `Q` with `Ψ ≤ K` with mass at most `K - Φ`.  Then from a state where
`P` fails the run followed by `g` fires `Q` with `Ψ ≤ K` with mass at most `K - Φ s`.

The measurable-space instance on `τ` is pinned to `⊤` inside the statement; a consumer must fix
`⊤` too. -/
theorem evalDist_bind_apply_setOf_and_le_of_potential {so : QueryImpl spec (StateT σ ProbComp)}
    {P : σ → Prop} {Φ : σ → ℝ≥0∞} (h : IsPotentialStep so P Φ)
    (g : α × σ → ProbComp τ) (Q : τ → Prop) (Ψ : τ → ℝ≥0∞) (K : ℝ≥0∞) (hK' : K ≠ ⊤)
    (hgmono : ∀ z, ∀ y ∈ support (g z), Φ z.2 ≤ Ψ y)
    (hg : ∀ z, ¬ P z.2 →
      (letI : MeasurableSpace τ := ⊤; 𝒟[g z] {y | Q y ∧ Ψ y ≤ K} ≤ K - Φ z.2))
    (oa : OracleComp spec α) :
    ∀ s : σ, ¬ P s →
      (letI : MeasurableSpace τ := ⊤;
        𝒟[(simulateQ so oa).run s >>= g] {y | Q y ∧ Ψ y ≤ K} ≤ K - Φ s) := by
  let _ : MeasurableSpace τ := ⊤
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro s hs
    rw [simulateQ_pure, StateT.run_pure, pure_bind]
    exact hg (x, s) hs
  | query_bind t k ih =>
    intro s hs
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
    rcases h.step t s hs with ⟨a, s', hrun, hs'⟩ | ⟨samp, upd, w, hrun, hw, hΦ⟩
    · rw [hrun, pure_bind]
      exact (ih a s' hs').trans (tsub_le_tsub_left (h.mono t s (a, s')
        (by rw [hrun, support_pure]; exact Set.mem_singleton _)) K)
    · rw [hrun]
      let _ : MeasurableSpace (spec.Range t) := ⊤
      let _ : MeasurableSpace (spec.Range t × σ) := ⊤
      rw [prEvent_eq_evalDist_of_discrete] at hw
      have hpath : ∀ y ∈ support (((fun u => (u, upd u)) <$> samp) >>= fun p =>
          (simulateQ so (k p.1)).run p.2 >>= g), w + Φ s ≤ Ψ y := by
        intro y hy
        rw [mem_support_bind_iff] at hy
        obtain ⟨p, hp, hy⟩ := hy
        rw [support_map] at hp
        obtain ⟨u, -, rfl⟩ := hp
        rw [mem_support_bind_iff] at hy
        obtain ⟨z, hz, hy⟩ := hy
        exact (hΦ u).trans ((le_of_mem_support_run_simulateQ_of_step so Φ h.mono (k u) (upd u)
          hz).trans (hgmono z y hy))
      by_cases hK : w + Φ s ≤ K
      · have hbadBound : 𝒟[(fun u => (u, upd u)) <$> samp]
            {p : spec.Range t × σ | P p.2 ∨ ∀ u, p ≠ (u, upd u)} ≤ w := by
          rw [evalDist_map_of_discrete, Measure.map_apply Measurable.of_discrete
            MeasurableSet.of_discrete]
          refine le_trans (le_of_eq (congrArg _ ?_)) hw
          ext u
          exact ⟨fun h => h.elim id fun h => absurd rfl (h u), Or.inl⟩
        refine (evalDist_bind_apply_le_add_of_bad _ _ Measurable.of_discrete
          MeasurableSet.of_discrete MeasurableSet.of_discrete hbadBound (ε₂ := K - (w + Φ s))
          ?_).trans (le_of_eq ?_)
        · rintro ⟨u, s'⟩ hgood
          have hP : ¬ P s' := fun h => hgood (Or.inl h)
          obtain ⟨u', hu'⟩ : ∃ u', (u, s') = (u', upd u') := by
            by_contra h
            exact hgood (Or.inr fun u' hu' => h ⟨u', hu'⟩)
          obtain ⟨h1, h2⟩ := Prod.mk.inj hu'
          subst h1 h2
          exact (ih u (upd u) hP).trans (tsub_le_tsub_left (hΦ u) K)
        · rw [tsub_add_eq_tsub_tsub_swap, add_tsub_cancel_of_le (ENNReal.le_sub_of_add_le_right
            (ne_top_of_le_ne_top hK' (le_add_self.trans hK)) hK)]
      · rw [evalDist.apply_eq_zero_of_disjoint_support _ MeasurableSet.of_discrete]
        · exact zero_le
        · exact fun y hy hmem => hK ((hpath y hy).trans hmem.2)

/-- **The potential-charged first-fire bound with a terminal continuation, as an event
probability.**  The handler `so` charges the bad predicate `P` to the potential `Φ`
(`IsPotentialStep`).  The run is followed by a continuation `g` on its final output and state,
whose result carries an event `Q` and a potential `Ψ`: `g` never yields a `Ψ` below the `Φ` of
the state it starts from, and from a final state where `P` fails it fires `Q` with `Ψ ≤ K` with
probability at most `K - Φ`.  Then from a state where `P` fails the run followed by `g` fires `Q`
with `Ψ ≤ K` with probability at most `K - Φ s`. -/
theorem prEvent_bind_and_le_of_potential {so : QueryImpl spec (StateT σ ProbComp)}
    {P : σ → Prop} {Φ : σ → ℝ≥0∞} (h : IsPotentialStep so P Φ)
    (g : α × σ → ProbComp τ) (Q : τ → Prop) (Ψ : τ → ℝ≥0∞) (K : ℝ≥0∞) (hK' : K ≠ ⊤)
    (hgmono : ∀ z, ∀ y ∈ support (g z), Φ z.2 ≤ Ψ y)
    (hg : ∀ z, ¬ P z.2 → Pr{let y ← g z}[Q y ∧ Ψ y ≤ K] ≤ K - Φ z.2)
    (oa : OracleComp spec α) (s : σ) (hs : ¬ P s) :
    Pr{let z ← (simulateQ so oa).run s; let y ← g z}[Q y ∧ Ψ y ≤ K] ≤ K - Φ s := by
  let _ : MeasurableSpace τ := ⊤
  rw [← map_bind, prEvent_eq_evalDist_of_discrete]
  refine evalDist_bind_apply_setOf_and_le_of_potential h g Q Ψ K hK' hgmono (fun z hz => ?_) oa
    s hs
  rw [← prEvent_eq_evalDist_of_discrete]
  exact hg z hz

/-- **The potential-charged first-fire bound with a terminal draw.**  The handler `so` charges
the bad predicate `P` to the potential `Φ` (`IsPotentialStep`).  The run is followed by an
independent draw `x ← mx`, and a hazard `H x` of the final state fires with probability at most
`c` of that state.  Then from a state where `P` fails, the run and the draw fire `P` or the
hazard, with `Φ + c ≤ K` at the final state, with probability at most `K - Φ s`: the draw is
charged its weight `c` on top of the potential. -/
theorem prEvent_bind_draw_and_le_of_potential {so : QueryImpl spec (StateT σ ProbComp)}
    {P : σ → Prop} {Φ : σ → ℝ≥0∞} (h : IsPotentialStep so P Φ) {S : Type} (mx : ProbComp S)
    (H : S → σ → Prop) (c : σ → ℝ≥0∞) (hH : ∀ s, Pr{let x ← mx}[H x s] ≤ c s) (K : ℝ≥0∞)
    (hK' : K ≠ ⊤) (oa : OracleComp spec α) (s : σ) (hs : ¬ P s) :
    Pr{let z ← (simulateQ so oa).run s; let x ← mx}[(P z.2 ∨ H x z.2) ∧ Φ z.2 + c z.2 ≤ K] ≤
      K - Φ s := by
  have key := prEvent_bind_and_le_of_potential h (fun z => (fun x => (z, x)) <$> mx)
    (fun y => P y.1.2 ∨ H y.2 y.1.2) (fun y => Φ y.1.2 + c y.1.2) K hK' (fun z y hy => ?_)
    (fun z hz => ?_) oa s hs
  · simpa only [Functor.map_map] using key
  · rw [support_map] at hy
    obtain ⟨x, -, rfl⟩ := hy
    exact le_self_add
  · rw [prEvent_map]
    by_cases hle : Φ z.2 + c z.2 ≤ K
    · refine (prEvent_mono _ _ (fun x => H x z.2) fun x hx => hx.1.resolve_left hz).trans
        ((hH z.2).trans (ENNReal.le_sub_of_add_le_left
          (ne_top_of_le_ne_top hK' (le_self_add.trans hle)) hle))
    · rw [prEvent_eq_zero_of_forall_not _ _ fun x hx => hle hx.2]
      exact zero_le

/-- **The potential-charged first-fire bound.**  `P` is a predicate on the state and `Φ` a
potential that never decreases along a step.  If every step out of a state where `P` fails is
either deterministic and lands again where `P` fails, or a sample `samp` with state update `upd`
whose firing mass `𝒟[samp] {u | P (upd u)}` is at most a weight `w` that the step adds to `Φ`,
then from a state where `P` fails the mass of the paths whose final state fires `P` with
`Φ ≤ K` is at most `K - Φ s`.

The measurable-space instance on `α × σ` is pinned to `⊤` inside the statement because the
induction that proves it changes `α`; a consumer must fix `⊤` too. -/
theorem evalDist_apply_setOf_and_le_of_potential (so : QueryImpl spec (StateT σ ProbComp))
    (P : σ → Prop) (Φ : σ → ℝ≥0∞)
    (hmono : ∀ (t : spec.Domain) (s : σ), ∀ z ∈ support ((so t).run s), Φ s ≤ Φ z.2)
    (hstep : ∀ (t : spec.Domain) (s : σ), ¬ P s →
      (∃ a s', (so t).run s = pure (a, s') ∧ ¬ P s') ∨
      (∃ (samp : ProbComp (spec.Range t)) (upd : spec.Range t → σ) (w : ℝ≥0∞),
        (so t).run s = (fun u => (u, upd u)) <$> samp ∧
        (letI : MeasurableSpace (spec.Range t) := ⊤; 𝒟[samp] {u | P (upd u)} ≤ w) ∧
        ∀ u, w + Φ s ≤ Φ (upd u)))
    (oa : OracleComp spec α) (K : ℝ≥0∞) (hK' : K ≠ ⊤) :
    ∀ s : σ, ¬ P s →
      (letI : MeasurableSpace (α × σ) := ⊤;
        𝒟[(simulateQ so oa).run s] {z | P z.2 ∧ Φ z.2 ≤ K} ≤ K - Φ s) := by
  let _ : MeasurableSpace (α × σ) := ⊤
  intro s hs
  rw [← bind_pure ((simulateQ so oa).run s)]
  refine evalDist_bind_apply_setOf_and_le_of_potential (.of_evalDist hmono hstep) pure
    (fun z => P z.2) (fun z => Φ z.2) K hK' (fun z y hy => ?_) (fun z hz => ?_) oa s hs
  · rw [support_pure, Set.mem_singleton_iff] at hy
    rw [hy]
  · rw [evalDist_pure, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.indicator_of_notMem]
    · exact zero_le
    · exact fun h => hz h.1

/-- **The potential-charged first-fire bound, as an event probability.**  `P` is a predicate on
the state and `Φ` a potential that never decreases along a step.  If every step out of a state
where `P` fails is either deterministic and lands again where `P` fails, or a sample `samp` with
state update `upd` that fires `P` with probability at most a weight `w` that the step adds to
`Φ`, then from a state where `P` fails the run ends in a state firing `P` with `Φ ≤ K` with
probability at most `K - Φ s`. -/
theorem prEvent_and_le_of_potential (so : QueryImpl spec (StateT σ ProbComp))
    (P : σ → Prop) (Φ : σ → ℝ≥0∞)
    (hmono : ∀ (t : spec.Domain) (s : σ), ∀ z ∈ support ((so t).run s), Φ s ≤ Φ z.2)
    (hstep : ∀ (t : spec.Domain) (s : σ), ¬ P s →
      (∃ a s', (so t).run s = pure (a, s') ∧ ¬ P s') ∨
      (∃ (samp : ProbComp (spec.Range t)) (upd : spec.Range t → σ) (w : ℝ≥0∞),
        (so t).run s = (fun u => (u, upd u)) <$> samp ∧
        Pr{let u ← samp}[P (upd u)] ≤ w ∧
        ∀ u, w + Φ s ≤ Φ (upd u)))
    (oa : OracleComp spec α) (K : ℝ≥0∞) (hK' : K ≠ ⊤) (s : σ) (hs : ¬ P s) :
    Pr{let z ← (simulateQ so oa).run s}[P z.2 ∧ Φ z.2 ≤ K] ≤ K - Φ s := by
  let _ : MeasurableSpace (α × σ) := ⊤
  have := prEvent_bind_and_le_of_potential ⟨hmono, hstep⟩ pure (fun z => P z.2)
    (fun z => Φ z.2) K hK' (fun z y hy => ?_) (fun z hz => ?_) oa s hs
  · simpa only [map_pure, bind_pure_comp] using this
  · rw [support_pure, Set.mem_singleton_iff] at hy
    rw [hy]
  · simp [hz]

end Potential

/-! ## Bad cached answers -/

section BadAnswer

variable {ι : Type*} {spec : OracleSpec ι}

/-- Some cached answer is bad at its key. -/
@[expose] def _root_.OracleSpec.QueryCache.HasBadAnswer (cache : spec.QueryCache)
    (bad : (t : ι) → spec.Range t → Prop) : Prop :=
  ∃ t u, cache t = some u ∧ bad t u

@[simp]
theorem _root_.OracleSpec.QueryCache.not_hasBadAnswer_empty
    (bad : (t : ι) → spec.Range t → Prop) : ¬ (∅ : spec.QueryCache).HasBadAnswer bad := by
  simp [QueryCache.HasBadAnswer]

/-- Caching an answer at a key makes a cache without bad answers bad exactly when that answer is
bad. -/
theorem _root_.OracleSpec.QueryCache.hasBadAnswer_cacheQuery_iff [DecidableEq ι]
    {bad : (t : ι) → spec.Range t → Prop} {cache : spec.QueryCache}
    (hgood : ¬ cache.HasBadAnswer bad) (t : ι) (u : spec.Range t) :
    (cache.cacheQuery t u).HasBadAnswer bad ↔ bad t u := by
  constructor
  · rintro ⟨t', u', hget, hbad⟩
    by_cases ht : t' = t
    · subst t'
      rw [QueryCache.cacheQuery_self] at hget
      cases hget
      exact hbad
    · rw [QueryCache.cacheQuery_of_ne _ _ ht] at hget
      exact False.elim (hgood ⟨t', u', hget, hbad⟩)
  · exact fun h => ⟨t, u, QueryCache.cacheQuery_self _ _ _, h⟩

end BadAnswer

/-! ## Step shapes of the shared lazy oracle -/

section Steps

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
  [∀ t : spec.Domain, SampleableType (spec.Range t)]

/-- A private-sampling step of the shared lazy oracle is a sample that leaves the cache
untouched. -/
theorem exists_run_unifFwdImpl_add_randomOracle_inl (i : unifSpec.Domain)
    (c : spec.QueryCache) :
    ∃ samp : ProbComp (unifSpec.Range i),
      ((unifFwdImpl spec + spec.randomOracle) (Sum.inl i)).run c =
        (fun u => (u, c)) <$> samp :=
  ⟨liftM (OracleSpec.query i), by simp [unifFwdImpl]⟩

/-! ## The fresh-answer bound -/

/-- **The fresh-answer bound for a shared lazy random oracle.**  `P` is a predicate on the
public-hash cache that fails of the empty cache, and `ε` bounds, uniformly in the query and in
the not-yet-firing cache, the mass of the fresh answers that make `P` fire.  Then along a whole
run of `unifFwdImpl spec + spec.randomOracle` from the empty cache, `P` holds of the final cache
with mass at most `q * ε` on the paths whose final cache has at most `q` entries.

The measurable-space instance on `α × spec.QueryCache` is pinned to `⊤` inside the statement, so
a consumer must fix `⊤` too. -/
theorem evalDist_run_setOf_le_of_fresh_bound (P : spec.QueryCache → Prop) (hP : ¬ P ∅)
    (ε : ℝ≥0∞) (hε : ε ≠ ⊤)
    (hfresh : ∀ (t : spec.Domain) (c : spec.QueryCache), ¬ P c → c t = none →
      (letI : MeasurableSpace (spec.Range t) := ⊤;
        𝒟[($ᵗ spec.Range t : ProbComp (spec.Range t))] {u | P (c.cacheQuery t u)} ≤ ε))
    {α : Type} (oa : OracleComp (unifSpec + spec) α) (q : ℕ) :
    (letI : MeasurableSpace (α × spec.QueryCache) := ⊤;
      𝒟[(simulateQ (unifFwdImpl spec + spec.randomOracle) oa).run ∅]
        {z | P z.2 ∧ QueryCache.enncard z.2 ≤ (q : ℝ≥0∞)} ≤ (q : ℝ≥0∞) * ε) := by
  let _ : MeasurableSpace (α × spec.QueryCache) := ⊤
  have hmono : ∀ (t : (unifSpec + spec).Domain) (c : spec.QueryCache),
      ∀ z ∈ support (((unifFwdImpl spec + spec.randomOracle) t).run c),
        QueryCache.enncard c * ε ≤ QueryCache.enncard z.2 * ε := by
    intro t c z hz
    have hle : c ≤ z.2 := le_snd_of_mem_support_run_unifFwdImpl_add_withCaching uniformSampleImpl
      (liftM (OracleSpec.query t) : OracleComp (unifSpec + spec) ((unifSpec + spec).Range t))
      (by simpa using hz)
    gcongr
    exact QueryCache.enncard_mono hle
  have hstep : ∀ (t : (unifSpec + spec).Domain) (c : spec.QueryCache), ¬ P c →
      (∃ a c', (((unifFwdImpl spec + spec.randomOracle) t).run c) = pure (a, c') ∧ ¬ P c') ∨
      (∃ (samp : ProbComp ((unifSpec + spec).Range t))
        (upd : (unifSpec + spec).Range t → spec.QueryCache) (w : ℝ≥0∞),
        (((unifFwdImpl spec + spec.randomOracle) t).run c) = (fun u => (u, upd u)) <$> samp ∧
        (letI : MeasurableSpace ((unifSpec + spec).Range t) := ⊤;
          𝒟[samp] {u | P (upd u)} ≤ w) ∧
        ∀ u, w + QueryCache.enncard c * ε ≤ QueryCache.enncard (upd u) * ε) := by
    rintro (i | t) c hc
    · obtain ⟨samp, hsamp⟩ := exists_run_unifFwdImpl_add_randomOracle_inl (spec := spec) i c
      exact Or.inr ⟨samp, fun _ => c, 0, hsamp, by simp [hc], fun _ => by simp⟩
    · rcases h : c t with _ | u
      · exact Or.inr ⟨$ᵗ spec.Range t, fun u => c.cacheQuery t u, ε,
          QueryImpl.withCaching_run_none _ h, hfresh t c hc h,
          fun u => by rw [QueryCache.enncard_cacheQuery c t u h, add_mul, one_mul, add_comm]⟩
      · exact Or.inl ⟨u, c, QueryImpl.withCaching_run_some _ h, hc⟩
  have key := evalDist_apply_setOf_and_le_of_potential
    (unifFwdImpl spec + spec.randomOracle) P (fun c => QueryCache.enncard c * ε) hmono hstep oa
    ((q : ℝ≥0∞) * ε) (ENNReal.mul_ne_top (by simp) hε) ∅ hP
  rw [QueryCache.enncard_empty, zero_mul, tsub_zero] at key
  refine le_trans (measure_mono fun z hz => ?_) key
  exact ⟨hz.1, by have := hz.2; gcongr⟩

/-- **The fresh-answer bound for a shared lazy random oracle, as an event probability.**  `P` is
a predicate on the public-hash cache that fails of the empty cache, and `ε` bounds, uniformly in
the query and in the not-yet-firing cache, the probability that a fresh answer makes `P` fire.
Then a whole run of `unifFwdImpl spec + spec.randomOracle` from the empty cache ends with a cache
of at most `q` entries satisfying `P` with probability at most `q * ε`. -/
theorem prEvent_run_le_of_fresh_bound (P : spec.QueryCache → Prop) (hP : ¬ P ∅)
    (ε : ℝ≥0∞) (hε : ε ≠ ⊤)
    (hfresh : ∀ (t : spec.Domain) (c : spec.QueryCache), ¬ P c → c t = none →
      Pr{let u ← ($ᵗ spec.Range t : ProbComp (spec.Range t))}[P (c.cacheQuery t u)] ≤ ε)
    {α : Type} (oa : OracleComp (unifSpec + spec) α) (q : ℕ) :
    Pr{let z ← (simulateQ (unifFwdImpl spec + spec.randomOracle) oa).run ∅}[
      P z.2 ∧ QueryCache.enncard z.2 ≤ (q : ℝ≥0∞)] ≤ (q : ℝ≥0∞) * ε := by
  let _ : MeasurableSpace (α × spec.QueryCache) := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  refine evalDist_run_setOf_le_of_fresh_bound P hP ε hε (fun t c hc ht => ?_) oa q
  let _ : MeasurableSpace (spec.Range t) := ⊤
  rw [← prEvent_eq_evalDist_of_discrete]
  exact hfresh t c hc ht

/-! ## The fresh-answer bound under a query budget -/

/-- A run of the shared lazy oracle from the empty cache, of a computation making at most `q`
public-hash queries, ends with at most `q` cache entries. -/
theorem enncard_le_of_mem_support_run_unifFwdImpl_add_randomOracle {α : Type}
    {oa : OracleComp (unifSpec + spec) α} {q : ℕ}
    (h : IsQueryBoundP oa (fun t => t.isRight = true) q) {z : α × spec.QueryCache}
    (hz : z ∈ support ((simulateQ (unifFwdImpl spec + spec.randomOracle) oa).run ∅)) :
    QueryCache.enncard z.2 ≤ q := by
  have key := h.resource_le_add_of_mem_support_run_simulateQ (fun c => c.toSet.encard)
    (fun t c w hw => ?_) hz
  · simpa [QueryCache.enncard] using key
  rcases t with i | t
  · obtain ⟨samp, hsamp⟩ := exists_run_unifFwdImpl_add_randomOracle_inl (spec := spec) i c
    rw [hsamp, support_map] at hw
    obtain ⟨u, -, rfl⟩ := hw
    simp
  · rw [QueryImpl.add_apply_inr] at hw
    rcases hc : c t with _ | u
    · rw [QueryImpl.withCaching_run_none _ hc, support_map] at hw
      obtain ⟨u, -, rfl⟩ := hw
      simpa using QueryCache.toSet_encard_cacheQuery_le c t u
    · rw [QueryImpl.withCaching_run_some _ hc] at hw
      simp_all

/-- **The fresh-answer bound under a query budget.**  `P` is a predicate on the public-hash cache
that fails of the empty cache, and `ε` bounds, uniformly in the query and in the not-yet-firing
cache, the probability that a fresh answer makes `P` fire.  Then a run of
`unifFwdImpl spec + spec.randomOracle` from the empty cache, of a computation making at most `q`
public-hash queries, ends with a cache satisfying `P` with probability at most `q * ε`. -/
theorem prEvent_run_le_of_fresh_bound_of_isQueryBoundP (P : spec.QueryCache → Prop) (hP : ¬ P ∅)
    (ε : ℝ≥0∞) (hε : ε ≠ ⊤)
    (hfresh : ∀ (t : spec.Domain) (c : spec.QueryCache), ¬ P c → c t = none →
      Pr{let u ← ($ᵗ spec.Range t : ProbComp (spec.Range t))}[P (c.cacheQuery t u)] ≤ ε)
    {α : Type} (oa : OracleComp (unifSpec + spec) α) {q : ℕ}
    (h : IsQueryBoundP oa (fun t => t.isRight = true) q) :
    Pr{let z ← (simulateQ (unifFwdImpl spec + spec.randomOracle) oa).run ∅}[P z.2] ≤
      (q : ℝ≥0∞) * ε :=
  le_trans (prEvent_mono_of_support _ _ _ fun _ hz hPz =>
      ⟨hPz, enncard_le_of_mem_support_run_unifFwdImpl_add_randomOracle h hz⟩)
    (prEvent_run_le_of_fresh_bound P hP ε hε hfresh oa q)

/-- A run of the shared lazy oracle from the empty cache, of a computation making at most `q`
public-hash queries, ends with a bad cached answer with probability at most `q * ⨆ t, ε t`. Here
`ε t` bounds the probability that a uniform answer at `t` is bad. -/
theorem prEvent_run_hasBadAnswer_le (bad : (t : ι) → spec.Range t → Prop) (ε : ι → ℝ≥0∞)
    (hbad : ∀ t, Pr{let u ← ($ᵗ spec.Range t : ProbComp (spec.Range t))}[bad t u] ≤ ε t)
    {α : Type} (oa : OracleComp (unifSpec + spec) α) {q : ℕ}
    (h : IsQueryBoundP oa (fun t => t.isRight = true) q) :
    Pr{let z ← (simulateQ (unifFwdImpl spec + spec.randomOracle) oa).run ∅}[
      z.2.HasBadAnswer bad] ≤ (q : ℝ≥0∞) * ⨆ t, ε t := by
  have hcap : min (⨆ t, ε t) 1 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  refine (prEvent_run_le_of_fresh_bound_of_isQueryBoundP (·.HasBadAnswer bad)
    (QueryCache.not_hasBadAnswer_empty bad) _ hcap
    (fun t c hgood _ => le_min ?_ (prEvent_le_one _)) oa h).trans
    (mul_le_mul_right (min_le_left _ _) _)
  exact (prEvent_mono_of_support _ _ _ fun x _ hx =>
    (QueryCache.hasBadAnswer_cacheQuery_iff hgood t x).mp hx).trans ((hbad t).trans (le_iSup ε t))

end Steps

end OracleComp

namespace OracleComp

/-- A pathwise monotone potential has expectation at least its starting value. -/
private theorem initial_le_expected_monotone_potential
    {ι σ α : Type} {spec : OracleSpec ι}
    (handler : QueryImpl spec (StateT σ ProbComp)) (potential : σ → ℝ≥0∞)
    (monotone : ∀ (t : spec.Domain) (s : σ),
      ∀ z ∈ support ((handler t).run s), potential s ≤ potential z.2)
    (program : OracleComp spec α) (state : σ) :
    potential state ≤
      ∫⁻ r, r ∂𝒟[(fun z => potential z.2) <$> (simulateQ handler program).run state] := by
  let _ : MeasurableSpace (α × σ) := ⊤
  rw [lintegral_id_evalDist_map]
  calc
    potential state = ∫⁻ _z : α × σ, potential state
        ∂𝒟[(simulateQ handler program).run state] := by
      rw [lintegral_const, measure_univ, mul_one]
    _ ≤ _ := lintegral_mono_ae
      (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete
        (fun _ hz =>
          le_of_mem_support_run_simulateQ_of_step handler potential monotone program state hz))

/-- A funded first-fire hazard costs at most the expected increase of its potential. -/
theorem prEvent_run_add_initial_potential_le_expected_final
    {ι σ α : Type} {spec : OracleSpec ι}
    (handler : QueryImpl spec (StateT σ ProbComp))
    (bad : σ → Prop) (potential : σ → ℝ≥0∞)
    (charged : IsPotentialStep handler bad potential)
    (program : OracleComp spec α) (state : σ) (initiallyGood : ¬bad state) :
    Pr{let z ← (simulateQ handler program).run state}[bad z.2] + potential state ≤
      ∫⁻ r, r ∂𝒟[(fun z => potential z.2) <$> (simulateQ handler program).run state] :=
 by
  classical
  induction program using OracleComp.inductionOn generalizing state with
  | pure value =>
    simp [initiallyGood]
  | query_bind queried next ih =>
    rcases charged.step queried state initiallyGood with
      ⟨answer, post, step, postGood⟩ | ⟨sampler, update, weight, step, fireBound, funding⟩
    · rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, step, pure_bind]
      have grows : potential state ≤ potential post :=
        charged.mono queried state (answer, post)
          (by rw [step, support_pure]; exact Set.mem_singleton _)
      exact (add_le_add le_rfl grows).trans (ih answer post postGood)
    · rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, step, bind_map_left]
      let _ : MeasurableSpace (spec.Range queried) := ⊤
      let continuation (answer : spec.Range queried) :=
        (simulateQ handler (next answer)).run (update answer)
      let futureBad (answer : spec.Range queried) : ℝ≥0∞ :=
        Pr{let z ← continuation answer}[bad z.2]
      let finalPotential (answer : spec.Range queried) : ℝ≥0∞ :=
        ∫⁻ r, r ∂𝒟[(fun z => potential z.2) <$> continuation answer]
      let goodFuture (answer : spec.Range queried) : ℝ≥0∞ :=
        if bad (update answer) then 0 else futureBad answer
      have indicatorIntegral :
          (∫⁻ answer, (if bad (update answer) then (1 : ℝ≥0∞) else 0) ∂𝒟[sampler]) =
            Pr{let answer ← sampler}[bad (update answer)] := by
        change (∫⁻ answer, ({answer | bad (update answer)} : Set _).indicator
          (fun _ => (1 : ℝ≥0∞)) answer ∂𝒟[sampler]) = _
        rw [lintegral_indicator_const MeasurableSet.of_discrete, one_mul,
          prEvent_eq_evalDist_of_discrete]
      have badUpper : (∫⁻ answer, futureBad answer ∂𝒟[sampler]) ≤
          weight + ∫⁻ answer, goodFuture answer ∂𝒟[sampler] := by
        calc
          _ ≤ ∫⁻ answer, (if bad (update answer) then (1 : ℝ≥0∞) else 0) +
              goodFuture answer ∂𝒟[sampler] := by
            apply lintegral_mono
            intro answer
            by_cases postBad : bad (update answer)
            · simpa only [goodFuture, postBad, ↓reduceIte, add_zero] using
                (prEvent_le_one ((fun z => bad z.2) <$> continuation answer))
            · simp only [goodFuture, postBad, ↓reduceIte, zero_add, le_refl]
          _ = Pr{let answer ← sampler}[bad (update answer)] +
              ∫⁻ answer, goodFuture answer ∂𝒟[sampler] := by
            rw [lintegral_add_left Measurable.of_discrete, indicatorIntegral]
          _ ≤ _ := add_le_add fireBound le_rfl
      have chargeLower : potential state + weight +
          (∫⁻ answer, goodFuture answer ∂𝒟[sampler]) ≤
            ∫⁻ answer, finalPotential answer ∂𝒟[sampler] := by
        calc
          _ = ∫⁻ answer, (potential state + weight) + goodFuture answer ∂𝒟[sampler] := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
          _ ≤ _ := by
            apply lintegral_mono
            intro answer
            by_cases postBad : bad (update answer)
            · calc
                _ = weight + potential state := by simp [goodFuture, postBad, add_comm]
                _ ≤ potential (update answer) := funding answer
                _ ≤ _ := initial_le_expected_monotone_potential handler potential
                    charged.mono (next answer) (update answer)
            · calc
                _ = futureBad answer + (weight + potential state) := by
                  simp only [goodFuture, postBad, ↓reduceIte]
                  ac_rfl
                _ ≤ futureBad answer + potential (update answer) :=
                  add_le_add le_rfl (funding answer)
                _ ≤ _ := ih answer (update answer) postBad
      rw [prEvent_bind_eq_lintegral_of_discrete, lintegral_id_evalDist_map_bind,
        lintegral_id_evalDist_map]
      change (∫⁻ answer, futureBad answer ∂𝒟[sampler]) + potential state ≤
        ∫⁻ answer, finalPotential answer ∂𝒟[sampler]
      calc
        _ ≤ (weight + ∫⁻ answer, goodFuture answer ∂𝒟[sampler]) + potential state :=
          add_le_add badUpper le_rfl
        _ = potential state + weight + ∫⁻ answer, goodFuture answer ∂𝒟[sampler] := by
          ac_rfl
        _ ≤ _ := chargeLower

end OracleComp
