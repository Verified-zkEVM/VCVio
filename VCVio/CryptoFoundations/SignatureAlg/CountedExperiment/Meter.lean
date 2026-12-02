/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Devon Tuma
-/

module
public import VCVio.CryptoFoundations.SignatureAlg.CountedExperiment
public import VCVio.CryptoFoundations.SignatureAlg.CountedExperiment.CostMap
public import VCVio.OracleComp.QueryTracking.WriterCost.Meter
public import VCVio.OracleComp.QueryTracking.QueryBound.Counter

/-!
# Counted observations and passive query meters

When the policy of a counted signing experiment charges each ambient query `weight input` in
every phase and charges nothing for a signing attempt, the experiment is metered
(`OracleComp.IsMetered`): the cost it records is the total weight of the queries it makes, in all
phases. Under any stateful handler, add a counter as an extra state component that the handler
does not read, and add `weight t` to it at each query `t`. The counter then ends at its start
plus the recorded cost, and the observation and the handler's own state are unchanged
(`countedExperiment_extendState_weight_run`).

The meter sees only queries. It therefore reads the same counter on the plain experiment
`view.experiment A`, which is the program that a query bound such as `IsQueryBoundP` constrains
(`experiment_extendState_weight_run`). A policy that depends on the phase or charges signing
attempts is read through an additive projection `f : C →+ D` that is phase-independent on
ambient queries and sends every attempt charge to zero
(`experiment_extendState_weight_run_map`). When such a projection to `ℕ` charges at most one
for each `p`-query and nothing for any other query, an `IsQueryBoundP` bound of `q` on the plain
experiment bounds by `q` the projection of every possible counted cost
(`countedExperiment_cost_le_of_isQueryBoundP`). That bound counts the `p`-queries of the whole
experiment on every path, repeated queries included: key generation, the adversary's own
queries, each signing call and the final verification.

## Main statements

* `SignatureAlg.SigningView.countedExperiment_extendState_weight_run`: a meter on the counted
  experiment ends at its start plus the recorded cost.
* `SignatureAlg.SigningView.experiment_extendState_weight_run_map`: a meter on the plain
  experiment reads the projection of the counted cost.
* `SignatureAlg.SigningView.countedExperiment_cost_le_of_isQueryBoundP`: a bound on the
  `p`-queries of the plain experiment bounds the projected counted cost.
-/

public section

namespace SignatureAlg.SigningView

open OracleComp OracleSpec

universe v

variable {ι Request PK SK Sig Reply σ C : Type} [AddMonoid C] {spec : OracleSpec.{0, 0} ι}
  {m : Type → Type v} [Monad m] [LawfulMonad m]

/-- A component program charged by a phase-independent ambient policy writes the weight of its
queries. -/
theorem isMetered_costed {policy : Event spec Request → C} {weight : spec.Domain → C}
    (ambient : ∀ phase input, policy (.ambient phase input) = weight input)
    (phase : Phase) {α : Type} (body : OracleComp spec α) :
    IsMetered weight (costed policy phase body) := by
  rw [costed, funext (ambient phase)]
  exact IsMetered.withAddCost body

/-- A signing-enabled phase writes the weight of its queries, for any signer, when the ambient
policy is phase-independent and signing attempts are not charged. -/
theorem isMetered_countedPhaseUsing {policy : Event spec Request → C} {weight : spec.Domain → C}
    (ambient : ∀ phase input, policy (.ambient phase input) = weight input)
    (attempt0 : ∀ request, policy (.signingAttempt request) = 0)
    (signer : Request → OracleComp spec Reply) {α : Type}
    (body : OracleComp (spec + (Request →ₒ Reply)) α) :
    IsMetered weight (countedPhaseUsing policy signer body) := by
  induction body using OracleComp.inductionOn with
  | pure a => exact IsMetered.pure _
  | query_bind i next ih =>
    rw [countedPhaseUsing_bind]
    refine IsMetered.bind ?_ fun a => (ih a.1).bind fun b => IsMetered.pure _
    cases i with
    | inl i =>
      have hquery : countedPhaseUsing policy signer
          (liftM ((spec + (Request →ₒ Reply)).query (.inl i))) =
          (fun reply => (reply, ([] : QueryLog (Request →ₒ Reply)))) <$>
            costed policy .adversary (liftM (spec.query i)) := by
        simp only [countedPhaseUsing, simulateQ_spec_query, countedHandlerUsing,
          QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, WriterT.run_monadLift']
        rw [costed, simulateQ_spec_query]
        rfl
      rw [hquery]
      exact (isMetered_costed ambient _ _).map _
    | inr request =>
      rw [countedPhaseUsing_signingQuery, attempt0]
      exact IsMetered.addTell_zero.bind fun _ =>
        (isMetered_costed ambient _ _).bind fun _ => IsMetered.pure _

/-- Run the counted experiment under `impl` extended with a counter that starts at `start` and
adds `weight t` at each query `t`. If the policy charges each ambient query `weight input` in
every phase and charges nothing for a signing attempt, the final counter is `start` plus the
recorded cost, and the observation and the state of `impl` are those of the run under `impl`
alone.

The monad `m` only needs to be a lawful monad.
-/
theorem countedExperiment_extendState_weight_run
    (policy : Event spec Request → C) (weight : spec.Domain → C)
    (ambient : ∀ phase input, policy (.ambient phase input) = weight input)
    (attempt0 : ∀ request, policy (.signingAttempt request) = 0)
    (view : SigningView (OracleComp spec) Request PK SK Sig Reply)
    (A : PK → OracleComp (spec + (Request →ₒ Reply)) (Request × Sig))
    (impl : QueryImpl spec (StateT σ m)) (initial : σ) (start : C) :
    (simulateQ (impl.extendState (fun t _ _ _ n => n + weight t))
      (countedExperiment policy view A)).run (initial, start) =
      (fun z : Observation Request Sig Reply C × σ =>
        (z.1, (z.2, start + z.1.cost))) <$>
        (simulateQ impl (countedExperiment policy view A)).run initial := by
  have metered : IsMetered weight (do
      let (pk, sk) ← costed policy .keygen view.keygen
      countedAfterKeygen policy view pk sk A) :=
    (isMetered_costed ambient _ _).bind fun keys =>
      (isMetered_countedPhaseUsing ambient attempt0 _ _).bind fun _ =>
        (isMetered_costed ambient _ _).bind fun _ => IsMetered.pure _
  have mapped := congrArg
    (fun result : m ((Outcome Request Sig Reply × C) × (σ × C)) =>
      (fun z => (({ toOutcome := z.1.1, cost := z.1.2 } :
        Observation Request Sig Reply C), z.2)) <$> result)
    (metered.run_extendState impl initial start)
  simpa only [countedExperiment, simulateQ_map, StateT.run_map, Functor.map_map] using mapped

/-- A triple of observation, final state and counter is a possible result of the metered run
exactly when the observation and state are a possible result of the run under `impl` and the
counter is `start` plus the recorded cost. -/
theorem mem_support_countedExperiment_extendState_weight_run_iff
    [MonadAttach m] [ExactMonadAttach m]
    (policy : Event spec Request → C) (weight : spec.Domain → C)
    (ambient : ∀ phase input, policy (.ambient phase input) = weight input)
    (attempt0 : ∀ request, policy (.signingAttempt request) = 0)
    (view : SigningView (OracleComp spec) Request PK SK Sig Reply)
    (A : PK → OracleComp (spec + (Request →ₒ Reply)) (Request × Sig))
    (impl : QueryImpl spec (StateT σ m)) (initial : σ) (start : C)
    (observation : Observation Request Sig Reply C) (final : σ) (counter : C) :
    (observation, (final, counter)) ∈ support
      ((simulateQ (impl.extendState (fun t _ _ _ n => n + weight t))
        (countedExperiment policy view A)).run (initial, start)) ↔
      (observation, final) ∈ support
        ((simulateQ impl (countedExperiment policy view A)).run initial) ∧
          counter = start + observation.cost := by
  rw [countedExperiment_extendState_weight_run policy weight ambient attempt0]
  simp only [MonadAttach.support_map, Set.mem_image]
  constructor
  · rintro ⟨⟨observed, state⟩, h, equal⟩
    cases equal
    exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨(observation, final), h, rfl⟩

/-- For a policy that charges each ambient query `weight input` in every phase and nothing for a
signing attempt, a meter on the plain experiment gives the counted observation without its cost,
the final state of the handler, and the counter `start` plus the counted cost. -/
theorem experiment_extendState_weight_run
    (policy : Event spec Request → C) (weight : spec.Domain → C)
    (ambient : ∀ phase input, policy (.ambient phase input) = weight input)
    (attempt0 : ∀ request, policy (.signingAttempt request) = 0)
    (view : SigningView (OracleComp spec) Request PK SK Sig Reply)
    (A : PK → OracleComp (spec + (Request →ₒ Reply)) (Request × Sig))
    (impl : QueryImpl spec (StateT σ m)) (initial : σ) (start : C) :
    (simulateQ (impl.extendState (fun t _ _ _ n => n + weight t))
      (view.experiment A)).run (initial, start) =
      (fun z : Observation Request Sig Reply C × σ =>
        (erase z.1, (z.2, start + z.1.cost))) <$>
        (simulateQ impl (countedExperiment policy view A)).run initial := by
  rw [← countedExperiment_erases policy view A, simulateQ_map, StateT.run_map,
    countedExperiment_extendState_weight_run policy weight ambient attempt0, Functor.map_map]

/-- A passive meter on the plain experiment reads the image of the counted cost under an additive
projection `f` that charges each ambient query `weight input` in every phase and sends every
signing-attempt charge to zero. The policy itself may depend on the phase and charge attempts. -/
theorem experiment_extendState_weight_run_map {D : Type} [AddMonoid D] (f : C →+ D)
    (policy : Event spec Request → C) (weight : spec.Domain → D)
    (ambient : ∀ phase input, f (policy (.ambient phase input)) = weight input)
    (attempt0 : ∀ request, f (policy (.signingAttempt request)) = 0)
    (view : SigningView (OracleComp spec) Request PK SK Sig Reply)
    (A : PK → OracleComp (spec + (Request →ₒ Reply)) (Request × Sig))
    (impl : QueryImpl spec (StateT σ m)) (initial : σ) (start : D) :
    (simulateQ (impl.extendState (fun t _ _ _ n => n + weight t))
      (view.experiment A)).run (initial, start) =
      (fun z : Observation Request Sig Reply C × σ =>
        (erase z.1, (z.2, start + f z.1.cost))) <$>
        (simulateQ impl (countedExperiment policy view A)).run initial := by
  rw [experiment_extendState_weight_run (fun event => f (policy event)) weight ambient attempt0,
    ← countedExperiment_mapCost f, simulateQ_map, StateT.run_map, Functor.map_map]
  rfl

/-- Let an additive projection `f : C →+ ℕ` charge each ambient query `weight input` in every
phase, and send every signing-attempt charge to zero, where `weight` charges at most one for each
`p`-query and nothing for any other query. Under any handler into `StateT σ (OracleComp spec')`,
an `IsQueryBoundP` bound of `q` on the plain experiment bounds by `q` the projection of the counted
cost of every supported observation. At `f = AddMonoidHom.id ℕ` this bounds the counted cost of a
phase-independent policy that does not charge attempts. -/
theorem countedExperiment_cost_le_of_isQueryBoundP {ι' : Type} {spec' : OracleSpec.{0, 0} ι'}
    {p : ι → Prop} [DecidablePred p] (f : C →+ ℕ) (policy : Event spec Request → C)
    (weight : spec.Domain → ℕ)
    (ambient : ∀ phase input, f (policy (.ambient phase input)) = weight input)
    (attempt0 : ∀ request, f (policy (.signingAttempt request)) = 0)
    (hweight : ∀ input, weight input ≤ if p input then 1 else 0)
    (view : SigningView (OracleComp spec) Request PK SK Sig Reply)
    (A : PK → OracleComp (spec + (Request →ₒ Reply)) (Request × Sig)) {q : ℕ}
    (bound : IsQueryBoundP (view.experiment A) p q)
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (initial : σ)
    {z : Observation Request Sig Reply C × σ}
    (hz : z ∈ support ((simulateQ impl (countedExperiment policy view A)).run initial)) :
    f z.1.cost ≤ q := by
  have mem : (erase z.1, (z.2, 0 + f z.1.cost)) ∈ support
      ((simulateQ (impl.extendState (fun t _ _ _ n => n + weight t))
        (view.experiment A)).run (initial, 0)) := by
    rw [experiment_extendState_weight_run_map f policy weight ambient attempt0 view A impl
      initial 0, support_map]
    exact ⟨z, hz, rfl⟩
  have := IsQueryBoundP.cnt_le_of_mem_support_run_extendState impl
    (fun t _ _ _ c => by have := hweight t; omega) bound mem
  simpa using this

end SignatureAlg.SigningView
