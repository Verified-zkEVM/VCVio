/-
Copyright (c) 2026 Julian Sutherland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/

module

public import VCVioFoxglove.OracleComp.ROMRules
public import VCVioFoxglove.OracleComp.UnifSpec
public import Foxglove.Adequacy
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.EvalDist.Sum
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.SimSemantics.StateT.Basic

/-! # Foxglove's interpretation agrees with VCVio's probability semantics

Foxglove's adequacy theorems speak about `ProbTree.lawOf`, the law of a program's run on coin
flips.  This file transports them to VCVio's own semantics, `Pr{…}[…]` and `𝒟[…]`.

* `prEvent_eq_lawOf`: a `ProbComp` program returns `a` with the probability its interpretation
  on coin flips does, and `prEvent_eq_tsum_lawOf` is the same for an event.
* `prEvent_randomOracle_run_eq_lawSt`: a program over `hashSpec k`, run through VCVio's lazy
  random oracle `(hashSpec k).randomOracle` from any cache, puts on every joint event of its
  result and final cache the mass `lawSt` does.  `evalDist_randomOracle_run_eq_lawSt` states
  this as an equality of measures.
* `OracleComp.prEvent_run_simulateQ_randomOracle_eq_cachingOracle`: for any spec with uniform
  answers, the run through `spec.randomOracle` and the run through `spec.cachingOracle` give
  every event the same probability.  `prEvent_cachingOracle_run_eq_lawSt` is the consequence
  for `lawSt`, through which VCVio's bounds for `cachingOracle` bound `lawSt` (`ROMProb.lean`).
* `lawOf_lowerState_hashImpl`: the run through Foxglove's handler `hashImpl k` has law `lawSt`.
* `prEvent_randomOracle_run_le_of_wp` and `map_lawSt_of_wp`: a Foxglove triple about the run
  through `hashImpl k` bounds the event under `(hashSpec k).randomOracle`. -/

public section

open OracleSpec OracleComp

/-! ### The lazy random oracle and the caching oracle -/

section CachedRuns

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
  [∀ t, SampleableType (spec.Range t)]

/-- Answering the queries that `cachingOracle` forwards with uniform samples gives the lazy
random oracle. -/
theorem QueryImpl.mapStateTBase_uniformSampleImpl_cachingOracle :
    (uniformSampleImpl (spec := spec)).mapStateTBase spec.cachingOracle = spec.randomOracle := by
  ext t c : 3
  simp only [QueryImpl.mapStateTBase_apply, StateT.run_mk]
  cases h : c t <;> simp [h]

/-- **The lazy random oracle agrees with the caching oracle.**  Under uniform answers, a run
through `spec.randomOracle` in `ProbComp` and a run through `spec.cachingOracle` in
`OracleComp spec` give every event of the result and final cache the same probability.  The
bounds proved for `cachingOracle` therefore hold for `randomOracle`. -/
theorem OracleComp.prEvent_run_simulateQ_randomOracle_eq_cachingOracle
    [UniformAnswerMeasure spec] {α : Type} (oa : OracleComp spec α) (c : spec.QueryCache)
    (S : Set (α × spec.QueryCache)) :
    Pr{let v ← (simulateQ spec.randomOracle oa).run c}[v ∈ S]
      = Pr{let v ← (simulateQ spec.cachingOracle oa).run c}[v ∈ S] := by
  let : MeasurableSpace (α × spec.QueryCache) := ⊤
  rw [← QueryImpl.mapStateTBase_uniformSampleImpl_cachingOracle,
    ← QueryImpl.simulateQ_mapStateTBase_run, prEvent_eq_evalDist_of_discrete,
    prEvent_eq_evalDist_of_discrete, uniformSampleImpl.evalDist_simulateQ]

end CachedRuns

namespace Foxglove

open Iris BI Interp OracleSpec OracleComp ProbSpace

open scoped ENNReal

noncomputable section

/-! ### `ProbComp` -/

section ProbComp

variable {α : Type}

/-- `split n` is uniform, as a statement about its law. -/
lemma lawOf_split (n : ℕ) (x : Fin (n + 1)) :
    ProbTree.lawOf (split n) x = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have h := ADEQUACY_LAW (m := BernoulliM) (wp_split n) x
  rw [interp_bernoulliM] at h
  rw [h, PMF.unifFintype_apply, Fintype.card_fin]

/-- **`ProbComp` agrees with its interpretation.**  A `ProbComp` program returns `a` with the
probability that its interpretation on coin flips does. -/
theorem prEvent_eq_lawOf [Inhabited α] (oa : ProbComp α) (a : α) :
    Pr{let x ← oa}[x = a] = ProbTree.lawOf (BernoulliInterpretable.interp oa) a := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure b =>
    rw [prEvent_pure, show BernoulliInterpretable.interp (pure b : ProbComp α)
      = (PFunctor.FreeM.pure b : BernoulliM α) from rfl, ProbTree.lawOf_pure]
    exact if_congr eq_comm rfl rfl
  | query_bind n f ih =>
    rw [LawfulBernoulliInterpretable.interp_bind, ProbTree.lawOf_bind, prEvent_bind_eq_tsum]
    refine tsum_congr fun x ↦ ?_
    rw [ih x, show BernoulliInterpretable.interp
        (liftM (unifSpec.query n) : OracleComp unifSpec (Fin (n + 1))) = split n from
      interp_unifSpec_query n, lawOf_split, prEvent_liftM_query_eq_card_div,
      Finset.filter_eq' Finset.univ x]
    simp

/-- An event of a `ProbComp` program has the mass its interpretation's law puts on it. -/
theorem prEvent_eq_tsum_lawOf [Inhabited α] (oa : ProbComp α) (S : Set α) :
    Pr{let x ← oa}[x ∈ S]
      = ∑' a, S.indicator (ProbTree.lawOf (BernoulliInterpretable.interp oa)) a := by
  classical
  rw [prEvent_eq_tsum_ite]
  refine tsum_congr fun a ↦ ?_
  rw [Set.indicator_apply, prEvent_eq_lawOf]

/-- **Uniform sampling from a type.**  `$ᵗ β` reports a value uniformly distributed on `β`:
the program has its law (`wp_law`), and VCVio gives that law as the uniform one. -/
theorem wp_uniformSample (β : Type) [SampleableType β] [Fintype β] [Inhabited β] :
    ⊢ wp ($ᵗ β : ProbComp β) ⦃X, X ~ PMF.unifFintype β⦄ := by
  have h : lawPMF (BernoulliInterpretable.interp ($ᵗ β : ProbComp β)) = PMF.unifFintype β :=
    PMF.ext fun a ↦ by
      rw [lawPMF_apply, ← prEvent_eq_lawOf, SampleableType.prEvent_uniformSample_eq_singleton,
        PMF.unifFintype_apply]
  rw [← h]
  exact wp_law _

/-- **A uniform draw, by counting.**  A uniform sample satisfies `p` with probability at most
`ε` if at most an `ε` fraction of the points do: `wp_uniformSample`, weakened to the bound and
read by `ADEQUACY_PROB`. -/
theorem prEvent_uniformSample_le_of_card {β : Type} [SampleableType β] [Fintype β] [Inhabited β]
    (p : β → Prop) [DecidablePred p] (ε : ℝ≥0∞)
    (h : ((Finset.univ.filter p).card : ℝ≥0∞) / Fintype.card β ≤ ε) :
    Pr{let x ← $ᵗ β}[p x] ≤ ε := by
  change Pr{let x ← $ᵗ β}[x ∈ {x | p x}] ≤ ε
  rw [prEvent_eq_tsum_lawOf]
  refine ADEQUACY_PROB ?_
  refine entails_trans (wp_uniformSample β) (WP_CONS (m := ProbComp) fun _ ↦ ?_)
  iintro H
  iexists PMF.unifFintype β
  isplitl []
  · ipureintro
    refine le_of_eq_of_le ?_ h
    rw [PMF.toOuterMeasure_apply_fintype]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, PMF.unifFintype_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  · iexact H

/-- **A draw followed by a fixed result.**  A program that draws a state and then returns `a`
returns `a` surely: `wp_law` for the draw, `WP_PURE` for the return, sequenced by
`wp_bind_law`. -/
theorem wp_bind_pure_sure {σ α : Type} [Inhabited σ] [Inhabited α] (init : ProbComp σ) (a : α) :
    ⊢ wp (init >>= fun _ ↦ (pure a : ProbComp α)) fun X ↦ LiftPred.lift fun ω ↦ X ω = a := by
  have h_pure : ⊢ wp (pure a : ProbComp α) ⦃X, X ~ δ a⦄ := by
    iapply (WP_PURE (m := ProbComp) (Q := fun X ↦ X ~ δ a))
    exact DISTR_DIRAC
  have h : ⊢ wp (init >>= fun _ ↦ (pure a : ProbComp α))
      ⦃X, X ~ (lawPMF (BernoulliInterpretable.interp init)).bind fun _ ↦ δ a⦄ :=
    wp_bind_law (wp_law init) fun _ ↦ h_pure
  rw [PMF.bind_const] at h
  exact entails_trans h (WP_CONS (m := ProbComp) fun _ ↦ SURE_DIRAC.mp)

/-- **A draw followed by a fixed optional result.**  A program that draws a state and then
returns the optional value `o` satisfies `p` with probability `0` if the value of `o` does not:
`wp_bind_pure_sure`, read by `ADEQUACY_SURE`. -/
theorem prEvent_mk_bind_pure_eq_zero {σ α : Type} [Inhabited σ] (init : ProbComp σ)
    (o : Option α) (p : α → Prop) (h : ∀ a, o = some a → ¬ p a) :
    Pr{let out ← (OptionT.mk (init >>= fun _ ↦ pure o) : OptionT ProbComp α)}[p out] = 0 := by
  classical
  rw [OptionT.prEvent_mk]
  change Pr{let o' ← init >>= fun _ ↦ (pure o : ProbComp (Option α))}[
    o' ∈ {o' : Option α | o'.elim False p}] = 0
  rw [prEvent_eq_tsum_lawOf, tsum_eq_zero_iff]
  intro o'
  rw [Set.indicator_apply]
  split_ifs with h_mem
  · refine ADEQUACY_SURE (P := fun o' ↦ o' = o) (wp_bind_pure_sure init o) o' fun h_o ↦ ?_
    subst h_o
    cases o' with
    | none => exact h_mem
    | some a => exact h a rfl h_mem
  · rfl

end ProbComp

/-! ### The random oracle -/

section RandomOracle

variable {k : ℕ} {α β : Type}

/-- **The random-oracle bridge.**  A program over `hashSpec k`, run through VCVio's lazy random
oracle from the cache `c`, puts on every event of its result and final cache the mass that
`lawSt oa c` does. -/
theorem prEvent_randomOracle_run_eq_lawSt (oa : OracleComp (hashSpec k) α) (c : Cache k)
    (S : Set (α × Cache k)) :
    Pr{let v ← (simulateQ (hashSpec k).randomOracle oa).run c}[v ∈ S]
      = (lawSt oa c).toOuterMeasure S := by
  classical
  induction oa generalizing c with
  | pure a =>
    rw [show (simulateQ (hashSpec k).randomOracle
        (PFunctor.FreeM.pure a : OracleComp (hashSpec k) α)).run c = pure (a, c) from rfl,
      prEvent_pure]
    exact (PMF.toOuterMeasure_pure_apply (a, c) S).symm
  | queryBind q f ih =>
    rw [lawSt_queryBind, queryBind_hashSpec, simulateQ_bind, StateT.run_bind,
      show ((hashSpec k).query q : OracleComp (hashSpec k) (BitVec k))
        = liftM ((hashSpec k).query q) from rfl, simulateQ_query,
      show (OracleSpec.query q).cont <$> (hashSpec k).randomOracle (OracleSpec.query q).input
        = (hashSpec k).randomOracle q from id_map _, randomOracle.run_eq]
    unfold hashQueryLaw
    cases c q with
    | some u =>
      dsimp only
      rw [pure_bind, PMF.pure_bind]
      exact ih u c
    | none =>
      dsimp only
      rw [bind_assoc, PMF.bind_map, PMF.toOuterMeasure_bind_apply, prEvent_bind_eq_tsum]
      refine tsum_congr fun u ↦ ?_
      rw [pure_bind, SampleableType.prEvent_uniformSample_eq_singleton, PMF.unifFintype_apply]
      exact congrArg _ (ih u _)

/-- The random-oracle bridge as an equality of measures, for the discrete σ-algebra on results
paired with caches. -/
theorem evalDist_randomOracle_run_eq_lawSt (oa : OracleComp (hashSpec k) α) (c : Cache k) :
    letI : MeasurableSpace (α × Cache k) := ⊤
    𝒟[(simulateQ (hashSpec k).randomOracle oa).run c] = (lawSt oa c).toMeasure := by
  let : MeasurableSpace (α × Cache k) := ⊤
  refine MeasureTheory.Measure.ext fun S hS ↦ ?_
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hS,
    ← prEvent_randomOracle_run_eq_lawSt oa c S]
  exact (prEvent_eq_evalDist_of_discrete _ (· ∈ S)).symm

/-- The law `lawSt` in terms of the caching oracle: under uniform answers, a run through
`(hashSpec k).cachingOracle` from the cache `c` puts on every event the mass `lawSt oa c` does.
The bounds VCVio proves for `cachingOracle` are bounds on `lawSt` through this equation. -/
theorem prEvent_cachingOracle_run_eq_lawSt [UniformAnswerMeasure (hashSpec k)]
    (oa : OracleComp (hashSpec k) α) (c : Cache k) (S : Set (α × Cache k)) :
    Pr{let v ← (simulateQ (hashSpec k).cachingOracle oa).run c}[v ∈ S]
      = (lawSt oa c).toOuterMeasure S := by
  rw [← prEvent_run_simulateQ_randomOracle_eq_cachingOracle, prEvent_randomOracle_run_eq_lawSt]

/-- The image of the result and final cache under `f`, under VCVio's lazy random oracle, has
the law `lawSt` gives it. -/
theorem prEvent_randomOracle_run_map_eq (oa : OracleComp (hashSpec k) α) (c : Cache k)
    (f : α × Cache k → β) (b : β) :
    Pr{let v ← (simulateQ (hashSpec k).randomOracle oa).run c}[f v = b]
      = PMF.map f (lawSt oa c) b := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  exact prEvent_randomOracle_run_eq_lawSt oa c (f ⁻¹' {b})

/-- The run through Foxglove's handler `hashImpl k` has law `lawSt` (adequacy for
`WP_HASH_LAW`). -/
theorem lawOf_lowerState_hashImpl [Inhabited α] (oa : OracleComp (hashSpec k) α) (c : Cache k)
    (v : α × Cache k) :
    ProbTree.lawOf (lowerState c (simulateQ (hashImpl k) oa)) v = lawSt oa c v := by
  have h := ADEQUACY_LAW (m := BernoulliM) (WP_HASH_LAW oa c) v
  rwa [interp_bernoulliM] at h

/-- **Foxglove's run agrees with VCVio's.**  The run through Foxglove's handler `hashImpl k`
on coin flips and the run through VCVio's `(hashSpec k).randomOracle` put the same mass on
every result paired with a final cache. -/
theorem prEvent_randomOracle_run_eq_lawOf [Inhabited α] (oa : OracleComp (hashSpec k) α)
    (c : Cache k) (v : α × Cache k) :
    Pr{let w ← (simulateQ (hashSpec k).randomOracle oa).run c}[w = v]
      = ProbTree.lawOf (lowerState c (simulateQ (hashImpl k) oa)) v := by
  rw [lawOf_lowerState_hashImpl, ← PMF.toOuterMeasure_apply_singleton]
  exact prEvent_randomOracle_run_eq_lawSt oa c {v}

/-- **From a Foxglove triple to a VCVio probability bound.**  If the logic gives the result
and final cache of `oa`, run from `c`, some law putting mass at most `ε` on `S`, then under
VCVio's lazy random oracle `oa` lands in `S` with probability at most `ε`. -/
theorem prEvent_randomOracle_run_le_of_wp [Inhabited α] {oa : OracleComp (hashSpec k) α}
    {c : Cache k} {S : Set (α × Cache k)} {ε : ℝ≥0∞}
    (h : ⊢ wp (lowerState c (simulateQ (hashImpl k) oa))
        ⦃X, ∃ μ : PMF (α × Cache k), ⌜μ.toOuterMeasure S ≤ ε⌝ ∗ X ~ μ⦄) :
    Pr{let v ← (simulateQ (hashSpec k).randomOracle oa).run c}[v ∈ S] ≤ ε := by
  have hp := ADEQUACY_PROB (m := BernoulliM) h
  rw [interp_bernoulliM, show ProbTree.lawOf (lowerState c (simulateQ (hashImpl k) oa))
    = ⇑(lawSt oa c) from funext (lawOf_lowerState_hashImpl oa c)] at hp
  rwa [prEvent_randomOracle_run_eq_lawSt, PMF.toOuterMeasure_apply]

/-- **From a Foxglove triple about an image to the law of the image.**  If the logic gives
`f` of the result and final cache some law satisfying `φ`, then the image of `lawSt oa c`
under `f` satisfies `φ`.  With `prEvent_randomOracle_run_map_eq` this is a statement about
the run under VCVio's lazy random oracle. -/
theorem map_lawSt_of_wp [Inhabited α] {oa : OracleComp (hashSpec k) α} {c : Cache k}
    (f : α × Cache k → β) {φ : PMF β → Prop}
    (h : ⊢ wp (lowerState c (simulateQ (hashImpl k) oa))
        ⦃X, ∃ μ : PMF β, ⌜φ μ⌝ ∗ (f ∘ X) ~ μ⦄) :
    φ (PMF.map f (lawSt oa c)) := by
  obtain ⟨μ, hφ, hμ⟩ := ADEQUACY_EXISTS_MAP (m := BernoulliM) f h
  have hmap : ⊢ wp (lowerState c (simulateQ (hashImpl k) oa))
      ⦃X, ∃ μ' : PMF β, ⌜μ' = PMF.map f (lawSt oa c)⌝ ∗ (f ∘ X) ~ μ'⦄ := by
    refine entails_trans (WP_HASH_LAW oa c) (WP_CONS (m := BernoulliM) fun X ↦ ?_)
    iintro H
    iexists PMF.map f (lawSt oa c)
    isplitl []
    · ipureintro
      rfl
    · iapply DIST_FUN
      iexact H
  obtain ⟨μ', rfl, hμ'⟩ := ADEQUACY_EXISTS_MAP (m := BernoulliM) f hmap
  rwa [show PMF.map f (lawSt oa c) = μ from PMF.ext fun b ↦ (hμ' b).symm.trans (hμ b)]

end RandomOracle

end

end Foxglove
