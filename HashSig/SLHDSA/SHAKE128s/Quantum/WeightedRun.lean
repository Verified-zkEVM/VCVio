/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.FiniteDomain
import VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable
import all HashSig.SLHDSA.SHAKE128s.Quantum.Game
import all HashSig.SLHDSA.SHAKE128s.Quantum.FiniteDomain

/-!
# Weighted classical traces of the quantum signing game

The classical trace chooses the outcome of a local instrument uniformly and retains
its unnormalized post-state. The inverse probability of this auxiliary choice is
included in the final score. Coherent queries apply the original gate to the
entire matrix. This puts the score in one interleaved random-oracle
program, where the finite eager-table law applies to its entire execution.

Reading the full coherent window is bookkeeping for the gate. The result
retains the original source counts, including one direct query for the gate.
-/

public section

open OracleComp OracleSpec Quantum
open scoped ENNReal
open MeasureTheory

namespace SLHDSA.SHAKE128s.QuantumGame

private abbrev Raw := Game.World FIPS205.Answer

/-- A terminal wire result and its trace weight. An empty-outcome instrument produces no
result. -/
abbrev WeightedResult := Option Result × ℝ≥0∞

/-- The observation of a weighted trace keeps the original terminal event and its trace. -/
noncomputable def WeightedResult.score (event : Result → ℝ≥0∞)
    (z : WeightedResult) : ℝ≥0∞ :=
  z.2 * z.1.elim 0 event

/-- Multiply the weight of a trace by a nonnegative scalar. -/
noncomputable def WeightedResult.scale (m : ℝ≥0∞) (z : WeightedResult) : WeightedResult :=
  (z.1, m * z.2)

private theorem WeightedResult.score_scale (m : ℝ≥0∞) (z : WeightedResult)
    (event : Result → ℝ≥0∞) :
    (z.scale m).score event = m * z.score event := by
  simp [WeightedResult.scale, WeightedResult.score, mul_assoc]

private abbrev phaseCoin (n : ℕ) : OracleComp Raw (Fin (n + 1)) :=
  liftM (Raw.query (.inl n))

/-- A weighted trace evaluates the actual gates and records one terminal result.
Private coin branches introduced for local instruments receive compensating weights. -/
noncomputable def Program.weightedRun {B : ℕ} {E PK SK : Type} [Fintype E] [DecidableEq E]
    (scheme : Game.ExternalScheme FIPS205.Answer PK SK) (keys : SK × PK) (keygen : ℕ) :
    Program B E → Game.SigningLog → Game.Counts → ℕ → SubState (Workspace B E) →
    OracleComp (Game.World FIPS205.Answer) WeightedResult
  | .finish g, signed, counts, total, ρ => do
    let z ← Game.countAllHashes (Game.countQueries
      (fun i => Game.Counts.single .verification (Game.hashCost i))
      (scheme.verify keys.2 g.message g.signature))
    let out : Game.Outcome := ⟨g, signed, z.1.1, counts + z.1.2⟩
    return (some (out, Game.sourceCounts out keygen (total + z.2)),
      ENNReal.ofReal ρ.matrix.trace.re)
  | .block calls _ next, signed, counts, total, ρ => do
    let z ← Game.countAllHashes (Game.runPhase scheme keys.1 calls signed)
    weightedRun scheme keys keygen (next z.1.1.1) z.1.2 (counts + z.1.1.2) (total + z.2) ρ
  | .hash next, signed, counts, total, ρ => do
    let H ← readWindow B
    weightedRun scheme keys keygen next signed (counts + Game.Counts.single .hash 1) (total + 1)
      (((SubInstrument.relabel (queryPerm H)).frame E).post ρ ())
  | .act (n := 0) _ _, _, _, _, _ => pure (none, 0)
  | .act (n := n + 1) op next, signed, counts, total, ρ => do
    let i ← phaseCoin n
    WeightedResult.scale (n + 1) <$>
      weightedRun scheme keys keygen (next i) signed counts total (op.post ρ i)

private theorem observe_map {α β : Type} (c : Cache) (p : OracleComp Raw α) (g : α → β)
    (f : β → Cache → ℝ≥0∞) :
    observe c (g <$> p) f = observe c p (fun a d => f (g a) d) := by
  simp only [map_eq_bind_pure_comp, Function.comp_apply, observe_bind, observe_pure]

private theorem observe_mul {α : Type} (c : Cache) (p : OracleComp Raw α) (m : ℝ≥0∞)
    (f : α → Cache → ℝ≥0∞) :
    observe c p (fun a d => m * f a d) = m * observe c p f := by
  unfold observe
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr (fun _ => by ring)

private theorem observe_coin (c : Cache) (n : ℕ) (f : Fin (n + 1) → Cache → ℝ≥0∞) :
    observe c (phaseCoin n) f = (n + 1 : ℝ≥0∞)⁻¹ * ∑ i, f i c := by
  classical
  unfold observe
  rw [simulateQ_spec_query]
  change (∑' z, Pr{let y ← ((fun i => (i, c)) <$> (unifSpec.query n : ProbComp _))}[y = z] *
      f z.1 z.2) = _
  rw [tsum_prEvent_map_mul, tsum_fintype, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h := prEvent_liftM_query_eq_card_div (spec := unifSpec) n (fun j => j = i)
  simpa [Finset.filter_eq', ENNReal.div_eq_inv_mul] using congrArg (· * f i c) h

/-- Taking the weighted expectation of the classical trace is the original quantum observer.
This equality holds from every cache and every input substate. -/
theorem Program.observe_weightedRun_eq_eval {B : ℕ} {E PK SK : Type}
    [Fintype E] [DecidableEq E] (scheme : Game.ExternalScheme FIPS205.Answer PK SK)
    (keys : SK × PK) (kg : ℕ) (event : Result → ℝ≥0∞) (p : Program B E)
    (c : Cache) (signed : Game.SigningLog) (counts : Game.Counts) (total : ℕ)
    (ρ : SubState (Workspace B E)) :
    observe c (p.weightedRun scheme keys kg signed counts total ρ)
      (fun z _ => z.score event) = p.eval scheme keys kg event c signed counts total ρ := by
  induction p generalizing c signed counts total ρ with
  | finish g => simp only [weightedRun, observe_bind, observe_pure, eval, WeightedResult.score,
      Option.elim_some]
  | block calls fits next ih =>
    simp only [weightedRun, observe_bind, eval]
    apply congrArg (observe c _)
    funext z d
    exact ih z.1.1.1 _ _ _ _ _
  | hash next ih =>
    simp only [weightedRun, observe_bind, eval]
    apply congrArg (observe c _)
    funext H d
    exact ih _ _ _ _ _
  | @act n op next ih =>
    cases n with
    | zero => simp [weightedRun, observe_pure, eval, WeightedResult.score]
    | succ n =>
      simp only [weightedRun, observe_bind, observe_coin, observe_map, WeightedResult.score_scale,
        observe_mul, ih, eval, ← mul_assoc]
      rw [ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul]

/-- A weighted run from key generation to verification, with each quantum branch
carrying its own substate. -/
noncomputable def weightedExperiment {B : ℕ} {E PK SK : Type} [Fintype E] [DecidableEq E]
    (scheme : Game.ExternalScheme FIPS205.Answer PK SK) (a : Adversary B E PK) :
    OracleComp (Game.World FIPS205.Answer) WeightedResult := do
    let z ← Game.countAllHashes scheme.keygen
    (a.main z.1.2).weightedRun scheme z.1 z.2 [] 0 0 a.initial

/-- The complete experiment is the expectation of the weighted wire result. -/
theorem observe_weightedExperiment_eq_experiment {B : ℕ} {E PK SK : Type}
    [Fintype E] [DecidableEq E] (scheme : Game.ExternalScheme FIPS205.Answer PK SK)
    (a : Adversary B E PK) (event : Result → ℝ≥0∞) :
    observe ∅ (weightedExperiment scheme a) (fun z _ => z.score event) =
      experiment scheme a event := by
  simp only [weightedExperiment, experiment, observe_bind, Program.observe_weightedRun_eq_eval]

private theorem allQueriesSatisfy_bind_of_support {α β : Type}
    (p : OracleComp Raw α) (k : α → OracleComp Raw β) (P : Raw.Domain → Prop)
    (hp : AllQueriesSatisfy p P) (hk : ∀ z ∈ support p, AllQueriesSatisfy (k z) P) :
    AllQueriesSatisfy (p >>= k) P := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    rw [pure_bind]
    exact hk a (by simp)
  | query_bind x next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hp
    rw [bind_assoc, allQueriesSatisfy_query_bind_iff]
    refine ⟨hp.1, fun r => ih r (hp.2 r) fun z hz => hk z ?_⟩
    rw [mem_support_bind_iff]
    exact ⟨r, mem_support_query x r, hz⟩

/-- The raw keys of the original program cover the weighted trace, including the
continuations reached by its auxiliary coin draws. -/
theorem Program.weightedRun_allQueriesSatisfy {B : ℕ} {E PK SK : Type}
    [Fintype E] [DecidableEq E]
    (scheme : Game.ExternalScheme FIPS205.Answer PK SK) (keys : SK × PK) (kg : ℕ)
    (p : Program B E) (signed : Game.SigningLog) (counts : Game.Counts) (total : ℕ)
    (ρ : SubState (Workspace B E)) (D : Finset Bytes)
    (hD : p.rawKeys scheme keys signed ⊆ D) :
    AllQueriesSatisfy (p.weightedRun scheme keys kg signed counts total ρ)
      (Sum.elim (fun _ => True) (· ∈ D)) := by
  classical
  induction p generalizing signed counts total ρ with
  | finish g =>
    rw [weightedRun]
    exact allQueriesSatisfy_bind (phaseKeys_in_domain _ _ hD)
      (fun _ => allQueriesSatisfy_pure _ _)
  | block calls fits next ih =>
    rw [weightedRun]
    refine allQueriesSatisfy_bind_of_support _ _ _ (phaseKeys_in_domain _ _ hD) ?_
    intro z hz
    exact ih z.1.1.1 z.1.2 _ _ _ ((subset_phaseKeys_of_mem_support _ _ hz).trans hD)
  | hash next ih =>
    rw [weightedRun]
    refine allQueriesSatisfy_bind_of_support _ _ _ (phaseKeys_in_domain _ _ hD) ?_
    intro H hH
    exact ih signed _ _ _ ((subset_phaseKeys_of_mem_support _ _ hH).trans hD)
  | @act n op next ih =>
    cases n with
    | zero => exact allQueriesSatisfy_pure _ _
    | succ n =>
      rw [weightedRun]
      refine allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff ..).mpr trivial) fun i => ?_
      rw [map_eq_bind_pure_comp]
      refine allQueriesSatisfy_bind (ih i signed counts total (op.post ρ i) ?_)
        (fun _ => allQueriesSatisfy_pure _ _)
      exact (Finset.subset_biUnion_of_mem (u := fun j => (next j).rawKeys scheme keys signed)
        (Finset.mem_univ i)).trans hD

/-- Every finite extension of the original analysis domain contains the raw keys of the
weighted experiment. -/
theorem weightedExperiment_allQueriesSatisfy {B : ℕ} {E PK SK : Type}
    [Fintype E] [DecidableEq E]
    (scheme : Game.ExternalScheme FIPS205.Answer PK SK) (a : Adversary B E PK)
    (D : Finset Bytes) (hD : analysisDomain scheme a ⊆ D) :
    AllQueriesSatisfy (weightedExperiment scheme a) (Sum.elim (fun _ => True) (· ∈ D)) := by
  classical
  let next := fun z : (SK × PK) × ℕ => (a.main z.1.2).rawKeys scheme z.1 []
  have hphase : phaseKeys (Game.countAllHashes scheme.keygen) next ⊆ D :=
    Finset.subset_union_right.trans hD
  rw [weightedExperiment]
  refine allQueriesSatisfy_bind_of_support _ _ _ (phaseKeys_in_domain _ next hphase) ?_
  intro z hz
  exact Program.weightedRun_allQueriesSatisfy _ _ _ _ _ _ _ _ _
    ((subset_phaseKeys_of_mem_support _ next hz).trans hphase)

/-- Evaluate the complete weighted trace against a supplied table on the analysis domain.
Private coins are sampled by the ordinary uniform oracle. -/
noncomputable def weightedExperimentAt {B : ℕ} {E PK SK : Type}
    [Fintype E] [DecidableEq E] (scheme : Game.ExternalScheme FIPS205.Answer PK SK)
    (a : Adversary B E PK) (D : Finset Bytes) (h : analysisDomain scheme a ⊆ D)
    (table : D → FIPS205.Answer) : ProbComp WeightedResult :=
  simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
    (restrictRandomOracleQueries D (weightedExperiment scheme a)
      (weightedExperiment_allQueriesSatisfy scheme a D h))

/-- For a weighted game, all raw oracle calls use one uniformly sampled finite table.
The weighted observer preserves subnormalized quantum branches. -/
theorem experiment_eq_lintegral_fixed_table {B : ℕ} {E PK SK : Type}
    [Fintype E] [DecidableEq E] (scheme : Game.ExternalScheme FIPS205.Answer PK SK)
    (a : Adversary B E PK) (event : Result → ℝ≥0∞) (D : Finset Bytes)
    (h : analysisDomain scheme a ⊆ D) :
    letI : MeasurableSpace WeightedResult := ⊤
    experiment scheme a event =
      ∫⁻ z, z.score event ∂𝒟[do
        let table ← $ᵗ (D → FIPS205.Answer)
        weightedExperimentAt scheme a D h table] := by
  classical
  let : MeasurableSpace WeightedResult := ⊤
  let p := weightedExperiment scheme a
  let bound := weightedExperiment_allQueriesSatisfy scheme a D h
  let restricted := restrictRandomOracleQueries D p bound
  let spec := (D →ₒ FIPS205.Answer)
  have hproject : (fun z => z.1.1) <$> randomOracleLoggedRun restricted (∅ : spec.QueryCache) =
      (simulateQ spec.romImpl restricted).run' ∅ := by
    rw [StateT.run'_eq, ← randomOracleLoggedRun_project, Functor.map_map]
  have hfull := evalDist_simulateQ_romImpl_run'_eq_completeTable restricted (∅ : spec.QueryCache)
  simp only [completeTable_empty] at hfull
  rw [← observe_weightedExperiment_eq_experiment, observe_eq_restrict p D bound,
    restrictCache_empty]
  calc
    _ = ∑' z, Pr{let y ← ((fun w => w.1.1) <$>
        randomOracleLoggedRun restricted (∅ : spec.QueryCache))}[y = z] *
        z.score event :=
      (tsum_prEvent_map_mul (randomOracleLoggedRun restricted (∅ : spec.QueryCache))
        (fun w => w.1.1) (fun z => z.score event)).symm
    _ = _ := by rw [hproject, ← lintegral_evalDist_eq_tsum, hfull]; rfl

end SLHDSA.SHAKE128s.QuantumGame
