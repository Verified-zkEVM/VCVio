/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Supply.Replay
public import VCVio.CryptoFoundations.ReplayForkCost
public import VCVio.OracleComp.QueryTracking.SeededOracle
public import VCVio.OracleComp.QueryTracking.RandomOracle.LoggedRun
import VCVio.OracleComp.EvalDist.Measure

/-!
# Replay from the first query log

`loggedFork` reruns the program from its root with a seed built from the first log.
The logger sees the supplied replies as well as the live ones. The resulting oracle
computation agrees with `contextFork`, including which calls are issued after the cut.
-/

public section

open OracleSpec OracleComp MeasureTheory
open scoped PFunctor OracleSpec.PrimitiveQuery ENNReal

attribute [local implicit_reducible] PFunctor.Idx PFunctor.Supply

namespace OracleComp

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}

/-- Recording the output and trace in PolyFun gives the VCVio query log. -/
theorem map_withQueryLog_eq_recordRun (x : OracleComp spec α) :
    PFunctor.FreeM.map (fun r => (r.1, FreeMonoid.ofList r.2)) x.withQueryLog =
      PFunctor.FreeM.recordRun x := by
  rw [← map_pathLogResult_withPath, ← PFunctor.FreeM.map_pathRecord_withPath,
    ← PFunctor.FreeM.comp_map]
  rfl

variable [DecidableEq ι]

/-- Running a seeded oracle consumes exactly the supplied answers, including
the unused queues in its final state. -/
theorem run_seededOracle_eq_runOr (x : OracleComp spec α) (seed : QuerySeed spec) :
    (simulateQ spec.seededOracle x).run seed =
      PFunctor.Supply.runOr (P := spec.toPFunctor) x seed := by
  induction x using OracleComp.inductionOn generalizing seed with
  | pure a => rfl
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map]
    rw [seededOracle.run_bind_query_eq_pop t next]
    change _ = PFunctor.Supply.runOr (PFunctor.FreeM.liftBind (P := spec.toPFunctor) t next) seed
    cases h : seed t with
    | nil =>
      rw [PFunctor.Supply.runOr_liftBind_of_nil (P := spec.toPFunctor) next
        (a := t) (s := seed) h]
      simp only [QuerySeed.pop, h]
      exact congrArg (PFunctor.FreeM.liftBind (P := spec.toPFunctor) t)
        (funext fun b => ih b seed)
    | cons b bs =>
      rw [PFunctor.Supply.runOr_liftBind_of_cons (P := spec.toPFunctor) next
        (a := t) (s := seed) h]
      simp only [QuerySeed.pop, h]
      exact ih b _

variable [∀ t, DecidableEq (spec.Range t)]

/-- Replay the complete prefix before the selected call. Both runs record the
entire log, so the selected occurrence has the same index in both logs. -/
@[expose] def loggedFork (x : OracleComp spec α) (qb : ι → ℕ) (a : ι)
    (choose : α → Option (Fin (qb a + 1))) : OracleComp spec (Option (α × α)) := do
  let run : OracleComp spec (α × spec.toPFunctor.TraceList) :=
    PFunctor.FreeM.map (fun r => (r.1, FreeMonoid.ofList r.2)) x.withQueryLog
  let first ← run
  match choose first.1 with
  | none => return none
  | some i =>
    match first.2.beforeAt? a i with
    | none => return none
    | some (prior, b) =>
      (fun second =>
        if some b ≠ second.2.getAt? a i ∧ choose second.1 = some i then
          some (first.1, second.1) else none) <$>
        (simulateQ spec.seededOracle run).run' prior.toSupply

/-- Both implementations perform the same live requests, including on rejected pairs. -/
theorem loggedFork_eq_forkByTrace (x : OracleComp spec α) (qb : ι → ℕ) (a : ι)
    (choose : α → Option (Fin (qb a + 1))) :
    loggedFork x qb a choose = PFunctor.FreeM.forkByTrace x choose a Fin.val := by
  have hr (s : spec.toPFunctor.Supply) :
      (simulateQ spec.seededOracle (PFunctor.FreeM.recordRun x)).run' s =
        PFunctor.FreeM.map Prod.fst (PFunctor.Supply.runOr (PFunctor.FreeM.recordRun x) s) :=
    congrArg (PFunctor.FreeM.map Prod.fst) (run_seededOracle_eq_runOr
      (spec := spec) (PFunctor.FreeM.recordRun x) s)
  unfold loggedFork
  rw [map_withQueryLog_eq_recordRun x]
  simp only [hr]
  unfold PFunctor.FreeM.forkByTrace
  refine congrArg (PFunctor.FreeM.bind (PFunctor.FreeM.recordRun x)) (funext fun r => ?_)
  cases choose r.1 with
  | none => rfl
  | some i =>
    dsimp only
    cases r.2.beforeAt? a i <;> rfl

/-- The first log suffices to implement the path-based fork from the root. -/
theorem loggedFork_eq_contextFork (x : OracleComp spec α) (qb : ι → ℕ) (a : ι)
    (choose : α → Option (Fin (qb a + 1))) :
    loggedFork x qb a choose = contextFork x qb a choose := by
  rw [loggedFork_eq_forkByTrace, PFunctor.FreeM.forkByTrace_eq_forkBy,
    contextFork_eq_forkBy, contextForkPaths_eq_forkBy]
  rfl

/-- Projecting outputs commutes with the full experiment when the selector factors
through the projection. Both members of a successful pair are projected. -/
theorem contextFork_map (f : α → β) (x : OracleComp spec α) (qb : ι → ℕ) (a : ι)
    (choose : β → Option (Fin (qb a + 1))) :
    contextFork (f <$> x) qb a choose =
      Option.map (Prod.map f f) <$> contextFork x qb a (choose ∘ f) := by
  rw [← loggedFork_eq_contextFork, ← loggedFork_eq_contextFork,
    loggedFork_eq_forkByTrace, loggedFork_eq_forkByTrace]
  exact PFunctor.FreeM.forkByTrace_map f x choose a Fin.val

/-- Prefix hits consume no live queries. The doubled bound covers all paths,
including a second run that eventually rejects the pair. -/
theorem isQueryBoundP_loggedFork (p : ι → Prop) [DecidablePred p]
    (x : OracleComp spec α) (qb : ι → ℕ) (a : ι)
    (choose : α → Option (Fin (qb a + 1))) (N : ℕ) (h : IsQueryBoundP x p N) :
    IsQueryBoundP (loggedFork x qb a choose) p (N + N) := by
  rw [loggedFork_eq_contextFork]
  exact isQueryBoundP_contextFork p x qb a choose N h

variable [OracleSpec.AnswerMeasure spec]

/-- The unequal-reply contribution at occurrence `n`, integrated over the shared prefix. -/
@[expose] noncomputable def replayValue (x : OracleComp spec α) (a : ι) (n : ℕ)
    (accept : α → ℝ≥0∞) : ℝ≥0∞ :=
  letI : ∀ i, MeasurableSpace (spec.toPFunctor.B i) := fun _ => ⊤
  let ν := fun i => OracleSpec.AnswerMeasure.toMeasure (spec := spec) i
  PFunctor.FreeM.replyDivergence (P := spec.toPFunctor) ν x
    (PFunctor.FreeM.Cursor.atCall a n) accept

/-- Exact success on the original program. Neither uniform replies nor a
separate reachability premise are needed. -/
theorem contextFork_fold (x : OracleComp spec α) (qb : ι → ℕ) (a : ι)
    (choose : α → Option (Fin (qb a + 1))) :
    Pr{let r ← contextFork x qb a choose}[r.isSome] =
      ∑ i : Fin (qb a + 1), replayValue x a i (fun y => if choose y = some i then 1 else 0) := by
  let : ∀ i, MeasurableSpace (spec.toPFunctor.B i) := fun _ => ⊤
  have : ∀ i, DiscreteMeasurableSpace (spec.toPFunctor.B i) := fun _ => ⟨fun _ => trivial⟩
  rw [contextFork_eq_forkBy x qb a choose]
  change Pr{let r ← (fun result => result.bind (classifyFork x qb a choose)) <$>
    contextForkPaths x qb a choose}[r.isSome] = _
  rw [prEvent_map, contextForkPaths_eq_forkBy, prEvent_eq_wpFold_lintegral]
  refine Eq.trans ?_ (PFunctor.FreeM.wpFold_lintegral_forkBy_diverges (P := spec.toPFunctor)
    (fun i => OracleSpec.AnswerMeasure.toMeasure (spec := spec) i) x choose
    (fun i => PFunctor.FreeM.Cursor.atCall a i))
  refine congrArg _ (funext fun result => ?_)
  cases result <;> simp [Set.indicator]

/-- A structural projection of trees preserves fresh replay success whenever
the first and second selectors factor through that projection. -/
theorem contextFork_projection (x : OracleComp spec α) (y : OracleComp spec β)
    (f : α → β) (h : f <$> x = y) (qb : ι → ℕ) (a : ι)
    (choose : β → Option (Fin (qb a + 1))) :
    Pr{let r ← contextFork x qb a (choose ∘ f)}[r.isSome] =
    Pr{let r ← contextFork y qb a choose}[r.isSome] := by
  subst y
  rw [contextFork_map, prEvent_map]
  refine prEvent_congr_of_support _ _ _ fun r _ => ?_
  cases r <;> rfl

/-- Logging every query is safe for any selector that ignores the log. -/
theorem contextFork_logging (x : OracleComp spec α) (qb : ι → ℕ) (a : ι)
    (choose : α → Option (Fin (qb a + 1))) :
    Pr{let r ← contextFork x.withQueryLog qb a (choose ∘ Prod.fst)}[r.isSome] =
    Pr{let r ← contextFork x qb a choose}[r.isSome] :=
  contextFork_projection _ _ _ (loggingOracle.fst_map_run_simulateQ x) qb a choose

/-- Log the handler but keep the state. The cut is in the ambient interface. -/
theorem contextFork_stateful {κ σ : Type} {J : OracleSpec κ}
    (impl : QueryImpl J (StateT σ (OracleComp spec))) (x : OracleComp (spec + J) α)
    (s : σ) (qb : ι → ℕ) (a : ι) (choose : α × σ → Option (Fin (qb a + 1))) :
    Pr{let r ← (contextFork (((simulateQ (spec.passthrough + impl.withLogging) x).run).run s)
      qb a (fun z => choose (z.1.1, z.2)))}[r.isSome] =
    Pr{let r ← (contextFork ((simulateQ (spec.passthrough + impl) x).run s)
      qb a choose)}[r.isSome] :=
  contextFork_projection _ _ _ (map_run_simulateQ_passthrough_add_withLogging impl x s)
    qb a choose

/-- A concrete application to the existing cached ROM handler. The target
is an ambient sampling call. The selector may inspect the final cache. -/
theorem contextFork_cached {D : Type} {R : D → Type} [DecidableEq D]
    [∀ d, SampleableType (R d)] (x : OracleComp (unifSpec + ofFn R) α)
    (cache : (ofFn R).QueryCache) (qb : ℕ → ℕ) (a : ℕ)
    (choose : α × (ofFn R).QueryCache → Option (Fin (qb a + 1))) :
    Pr{let r ← (contextFork (randomOracleLoggedRun x cache) qb a
      (fun z => choose (z.1.1, z.2)))}[r.isSome] =
    Pr{let r ← (contextFork ((simulateQ (ofFn R).romImpl x).run cache)
      qb a choose)}[r.isSome] :=
  contextFork_projection _ _ _ (randomOracleLoggedRun_project x cache) qb a choose

/-- Forget everything at the leaves except the selected occurrence. This
preserves one-run selection, a charge bound, and successful fresh forks.
The tree still runs the selector on the complete trace. -/
theorem contextFork_selector_tree {ω : Type} [Add ω] [LE ω] [Zero ω]
    (x : OracleComp spec α) (qb : ι → ℕ) (a : ι)
    (choose : α → Option (Fin (qb a + 1))) (price : ι → ω) (B : ω) :
    (Pr{let z ← x}[(choose z).isSome] = Pr{let z ← (choose <$> x)}[z.isSome]) ∧
    (PFunctor.FreeM.IsChargeBound x price B ↔
      PFunctor.FreeM.IsChargeBound (choose <$> x) price B) ∧
    Pr{let r ← contextFork x qb a choose}[r.isSome] =
      Pr{let r ← contextFork (choose <$> x) qb a id}[r.isSome] :=
  ⟨by rw [prEvent_map], (PFunctor.FreeM.isChargeBound_map_iff' choose x).symm,
    contextFork_projection x _ choose rfl qb a id⟩

end OracleComp
