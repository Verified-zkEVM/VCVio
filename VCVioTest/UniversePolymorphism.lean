/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.OracleComp.SimSemantics.Append
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Relabel
public import VCVio.CryptoFoundations.IncomparableEncoding.Retry.Basic
public import VCVio.OracleComp.StatefulOracle.FreshKeys
public import VCVio.OracleComp.QueryTracking.CostModel.Simulation

/-!
# Nonzero-Universe Consumer Canaries

Oracle interfaces whose queries and responses live above `Type 0` are ordinary downstream
usage: a protocol whose messages are polynomials, vectors, or field elements over a
universe-polymorphic carrier lands there immediately. The public simulation-composition
laws must therefore apply at that generality — a law that holds only at `Type 0` forces a
consumer to restate it locally, which is not a reusable API.

Each example below routes a query or a computation through a sum handler at a response
universe `uQuery` with *distinct* index universes, mirroring the `spec + (spec₁ + spec₂)`
layout that oracle-reduction verifiers elaborate to. The `simp`-driven examples additionally
check that the routing lemmas still fire automatically at that generality.

Companion to `VCVioTest.PFunctorFacade`, which pins the `PFunctor`/`OracleSpec` façade.
-/

public section

namespace VCVioTest.UniversePolymorphism

universe uι₁ uι₂ uι₃ uQuery uTarget

variable {ι₁ : Type uι₁} {ι₂ : Type uι₂} {ι₃ : Type uι₃}
  {spec₁ : OracleSpec.{uι₁, uQuery} ι₁} {spec₂ : OracleSpec.{uι₂, uQuery} ι₂}
  {spec₃ : OracleSpec.{uι₃, uQuery} ι₃}
  {target : Type uQuery → Type uTarget} [Monad target] [LawfulMonad target]
  {α : Type uQuery}

/-! ## Two-way routing through `QueryImpl.add` -/

example (impl₁ : QueryImpl spec₁ target) (impl₂ : QueryImpl spec₂ target)
    (x : OracleComp spec₁ α) :
    simulateQ (impl₁ + impl₂) (liftM x : OracleComp (spec₁ + spec₂) α) = simulateQ impl₁ x :=
  QueryImpl.simulateQ_add_liftM_left impl₁ impl₂ x

example (impl₁ : QueryImpl spec₁ target) (impl₂ : QueryImpl spec₂ target)
    (x : OracleComp spec₂ α) :
    simulateQ (impl₁ + impl₂) (liftM x : OracleComp (spec₁ + spec₂) α) = simulateQ impl₂ x :=
  QueryImpl.simulateQ_add_liftM_right impl₁ impl₂ x

-- query-level routing, the rung the computation-level laws are built from
example (impl₁ : QueryImpl spec₁ target) (impl₂ : QueryImpl spec₂ target) (t : spec₁.Domain) :
    simulateQ (impl₁ + impl₂)
        (liftM (spec₁.query t) : OracleComp (spec₁ + spec₂) _) = impl₁ t :=
  QueryImpl.simulateQ_add_liftM_query_left impl₁ impl₂ t

example (impl₁ : QueryImpl spec₁ target) (impl₂ : QueryImpl spec₂ target) (t : spec₂.Domain) :
    simulateQ (impl₁ + impl₂)
        (liftM (spec₂.query t) : OracleComp (spec₁ + spec₂) _) = impl₂ t :=
  QueryImpl.simulateQ_add_liftM_query_right impl₁ impl₂ t

/-! ## Two-way routing through `QueryImpl.addLift`, with components in different monads -/

example {source₁ source₂ : Type uQuery → Type uTarget}
    [Monad source₁] [LawfulMonad source₁] [MonadLiftT source₁ target]
    [LawfulMonadLiftT source₁ target] [MonadLiftT source₂ target]
    (impl₁ : QueryImpl spec₁ source₁) (impl₂ : QueryImpl spec₂ source₂)
    (x : OracleComp spec₁ α) :
    simulateQ (QueryImpl.addLift impl₁ impl₂ : QueryImpl (spec₁ + spec₂) target)
        (liftM x : OracleComp (spec₁ + spec₂) α) =
      (liftM (simulateQ impl₁ x) : target α) :=
  QueryImpl.simulateQ_addLift_liftM_left impl₁ impl₂ x

example {source₁ source₂ : Type uQuery → Type uTarget}
    [Monad source₁] [MonadLiftT source₁ target]
    [Monad source₂] [LawfulMonad source₂] [MonadLiftT source₂ target]
    [LawfulMonadLiftT source₂ target]
    (impl₁ : QueryImpl spec₁ source₁) (impl₂ : QueryImpl spec₂ source₂)
    (x : OracleComp spec₂ α) :
    simulateQ (QueryImpl.addLift impl₁ impl₂ : QueryImpl (spec₁ + spec₂) target)
        (liftM x : OracleComp (spec₁ + spec₂) α) =
      (liftM (simulateQ impl₂ x) : target α) :=
  QueryImpl.simulateQ_addLift_liftM_right impl₁ impl₂ x

/-! ## Three-way `spec + (spec₁ + spec₂)` routing — the `simOracle2` verifier layout -/

example {source₀ source : Type uQuery → Type uTarget}
    [MonadLiftT source₀ target] [Monad source] [LawfulMonad source]
    [MonadLiftT source target] [LawfulMonadLiftT source target]
    (impl : QueryImpl spec₁ source₀) (impl₂ : QueryImpl spec₂ source)
    (impl₃ : QueryImpl spec₃ source) (x : OracleComp spec₂ α) :
    simulateQ (QueryImpl.addLift impl (QueryImpl.add impl₂ impl₃)
        : QueryImpl (spec₁ + (spec₂ + spec₃)) target)
      (liftM (liftM x : OracleComp (spec₂ + spec₃) α) :
        OracleComp (spec₁ + (spec₂ + spec₃)) α) =
      (liftM (simulateQ impl₂ x) : target α) :=
  QueryImpl.simulateQ_addLift_add_liftM_left impl impl₂ impl₃ x

example {source₀ source : Type uQuery → Type uTarget}
    [MonadLiftT source₀ target] [Monad source] [LawfulMonad source]
    [MonadLiftT source target] [LawfulMonadLiftT source target]
    (impl : QueryImpl spec₁ source₀) (impl₂ : QueryImpl spec₂ source)
    (impl₃ : QueryImpl spec₃ source) (x : OracleComp spec₃ α) :
    simulateQ (QueryImpl.addLift impl (QueryImpl.add impl₂ impl₃)
        : QueryImpl (spec₁ + (spec₂ + spec₃)) target)
      (liftM (liftM x : OracleComp (spec₂ + spec₃) α) :
        OracleComp (spec₁ + (spec₂ + spec₃)) α) =
      (liftM (simulateQ impl₃ x) : target α) :=
  QueryImpl.simulateQ_addLift_add_liftM_right impl impl₂ impl₃ x

-- a query lifted from an inner component routes by `simp` alone at a nonzero universe
example (impl : QueryImpl spec₁ target) (impl₂ : QueryImpl spec₂ target)
    (impl₃ : QueryImpl spec₃ target) (t : spec₃.Domain) :
    simulateQ (impl + (impl₂ + impl₃))
      (liftM (spec₃.query t) : OracleComp (spec₁ + (spec₂ + spec₃)) (spec₃.Range t)) =
      impl₃ t := by
  simp

/-! ## Relabelling query logs -/

-- relabelling a log keeps its responses at independent message and digest universes
example {M : Type uι₁} {D : Type uι₂} {T : Type uQuery} (f : M → D) (msg : M) (τ : T) :
    OracleSpec.QueryLog.relabel f ([⟨msg, τ⟩] : OracleSpec.QueryLog (M →ₒ T)) = [⟨f msg, τ⟩] :=
  OracleSpec.QueryLog.relabel_singleton f msg τ

-- mapping every log entry commutes with simulation at a nonzero response universe
example {A B : Type uQuery} (e : A → B) (impl₁ : QueryImpl spec₁ (WriterT (List A) target))
    (impl₂ : QueryImpl spec₁ (WriterT (List B) target))
    (h : ∀ t, (impl₂ t).run = Prod.map id (List.map e) <$> (impl₁ t).run)
    (oa : OracleComp spec₁ α) :
    (simulateQ impl₂ oa).run = Prod.map id (List.map e) <$> (simulateQ impl₁ oa).run :=
  QueryImpl.run_simulateQ_map_log e impl₁ impl₂ h oa

-- a handler lifted into an append-logged writer logs nothing, at an index universe other than the
-- response universe
example {A : Type uQuery} (impl : QueryImpl spec₁ target)
    (oa : OracleComp spec₁ α) :
    (simulateQ (impl.liftTarget (WriterT (List A) target)) oa).run =
      (·, (∅ : List A)) <$> simulateQ impl oa :=
  OracleComp.writerT_run_simulateQ_liftTarget impl oa

-- translating the message oracle relabels the log at nonzero index and response universes
example {M D T : Type uQuery} (tagFn : QueryImpl (D →ₒ T) (OracleComp spec₁))
    (tagFn' : QueryImpl (M →ₒ T) (OracleComp spec₁)) (f : M → D)
    (htag : ∀ msg, tagFn' msg = tagFn (f msg)) (oa : OracleComp (spec₁ + (M →ₒ T)) α) :
    (simulateQ (spec₁.passthrough + tagFn.withLogging)
        (oa.mapLens (OracleComp.translateLens spec₁ f))).run =
      Prod.map id (OracleSpec.QueryLog.relabel f) <$>
        (simulateQ (spec₁.passthrough + tagFn'.withLogging) oa).run :=
  QueryImpl.run_simulateQ_withLogging_mapLens_translateLens tagFn tagFn' f htag oa

/-! ## Encoding retries -/

-- a retry draws its randomizer in the target monad at nonzero universes
example {PP M E : Type uι₁} {R : Type uQuery} {n radix : ℕ}
    (enc : IncomparableEncoding PP M R E n radix) (sample : target R) (pp : PP) (msg : M)
    (ep : E) (k : ℕ) :
    enc.retry sample pp msg ep (k + 1) =
      sample >>= fun r => match enc.encode pp msg r ep with
        | none => enc.retry sample pp msg ep k
        | some word => pure (some (word, r)) :=
  enc.retry_succ sample pp msg ep k

/-! ## Stateful handlers, regrouping and fresh keys -/

-- regrouping three slots through the `subSpec_add_assoc` lift commutes with the sum handlers
example (h₁ : QueryImpl spec₁ target) (h₂ : QueryImpl spec₂ target)
    (h₃ : QueryImpl spec₃ target) (p : OracleComp (spec₁ + (spec₂ + spec₃)) α) :
    simulateQ ((h₁ + h₂) + h₃) (OracleComp.liftComp p ((spec₁ + spec₂) + spec₃)) =
      simulateQ (h₁ + (h₂ + h₃)) p :=
  OracleComp.simulateQ_add_add_liftComp_assoc h₁ h₂ h₃ p

-- a stateless handler answers the same inside or beside the left factor of `parallelStateT`
example {σ₁ σ₂ : Type uQuery} (h₁ : QueryImpl spec₁ target)
    (impl₂ : QueryImpl spec₂ (StateT σ₁ target)) (impl₃ : QueryImpl spec₃ (StateT σ₂ target))
    (p : OracleComp (spec₁ + (spec₂ + spec₃)) α) :
    simulateQ ((h₁.liftTarget (StateT σ₁ target) + impl₂).parallelStateT impl₃)
        (OracleComp.liftComp p ((spec₁ + spec₂) + spec₃)) =
      simulateQ (h₁.liftTarget (StateT (σ₁ × σ₂) target) + impl₂.parallelStateT impl₃) p :=
  QueryImpl.simulateQ_parallelStateT_liftComp_assoc h₁ impl₂ impl₃ p

-- a computation lifted into the left factor of `parallelStateT` keeps the right state
example {σ₁ σ₂ : Type uQuery} (impl₁ : QueryImpl spec₁ (StateT σ₁ target))
    (impl₂ : QueryImpl spec₂ (StateT σ₂ target)) (oa : OracleComp spec₁ α) (s₁ : σ₁) (s₂ : σ₂) :
    (simulateQ (impl₁.parallelStateT impl₂) (OracleComp.liftComp oa (spec₁ + spec₂))).run
        (s₁, s₂) =
      (fun z => (z.1, z.2, s₂)) <$> (simulateQ impl₁ oa).run s₁ :=
  QueryImpl.run_simulateQ_parallelStateT_liftComp_left impl₁ impl₂ oa s₁ s₂

example (h₁ : QueryImpl spec₁ target) (h₂ : QueryImpl spec₂ target)
    (h₃ : QueryImpl spec₃ target) (p : OracleComp ((spec₁ + spec₂) + spec₃) α) :
    simulateQ (h₁ + (h₂ + h₃)) p.reassocRight = simulateQ ((h₁ + h₂) + h₃) p :=
  OracleComp.simulateQ_reassocRight h₁ h₂ h₃ p

-- a stateless right handler runs beside a stateful left handler
example {σ₁ σ₂ : Type uQuery} (impl₁ : QueryImpl spec₁ (StateT σ₁ target))
    (impl₂ : QueryImpl spec₂ target) (oa : OracleComp (spec₁ + spec₂) α) (s₁ : σ₁) (s₂ : σ₂) :
    (simulateQ (impl₁.parallelStateT (impl₂.liftTarget (StateT σ₂ target))) oa).run (s₁, s₂) =
      (fun z => (z.1, z.2, s₂)) <$>
        (simulateQ (impl₁.addLift impl₂ : QueryImpl _ (StateT σ₁ target)) oa).run s₁ :=
  QueryImpl.run_simulateQ_parallelStateT_liftTarget impl₁ impl₂ oa s₁ s₂

-- the experiment of a bundled oracle forgets the final state of its run
example (oracle : StatefulOracle spec₁ spec₂) (program : OracleComp (spec₁ + spec₂) α) :
    oracle.experiment program = Prod.fst <$> oracle.experimentWithState program :=
  StatefulOracle.experiment_eq_map_experimentWithState oracle program

-- caching is invisible on distinct keys
example {τ κ : Type uQuery} {other : OracleSpec.{uQuery, uQuery} τ}
    {keyed : OracleSpec.{uQuery, uQuery} κ} [DecidableEq κ] {σ : Type uQuery}
    (side : QueryImpl other (StateT σ target)) (so : QueryImpl keyed target)
    (program : OracleComp (other + keyed) α) {available : Set κ}
    (h : OracleComp.FreshKeyQueries (Sum.elim (fun _ => none) some) available program)
    (state : σ) (cache : keyed.QueryCache) (hc : ∀ c ∈ available, cache c = none) :
    (simulateQ (side.parallelStateT so.withCaching) program).run' (state, cache) =
      (simulateQ (side.addLift so : QueryImpl _ (StateT σ target)) program).run' state :=
  OracleComp.run'_simulateQ_parallelStateT_withCaching_eq side so program h state cache hc

section Freshness

open OracleComp

variable {ι κ ν : Type uQuery} {spec : OracleSpec.{uQuery, uQuery} ι}
  {K : Type (uTarget + 1)} {key : ι → Option K} {available : Set K}
  {program : OracleComp spec α} {next : α → OracleComp spec α}

example (x : α) : FreshKeyQueries key available (pure x : OracleComp spec α) :=
  FreshKeyQueries.pure key available x

example {q : ι} {k : spec q → OracleComp spec α} (hq : key q = none)
    (hk : ∀ x, FreshKeyQueries key available (k x)) :
    FreshKeyQueries key available (liftM (spec.query q) >>= k) :=
  FreshKeyQueries.query_bind hq hk

example {q : ι} {label : K} {k : spec q → OracleComp spec α} (hq : key q = some label)
    (ha : label ∈ available) (hk : ∀ x, FreshKeyQueries key (available \ {label}) (k x)) :
    FreshKeyQueries key available (liftM (spec.query q) >>= k) :=
  FreshKeyQueries.key_bind hq ha hk

example (h : AllQueriesSatisfy program (key · = none))
    (hk : ∀ x, FreshKeyQueries key available (next x)) :
    FreshKeyQueries key available (program >>= next) :=
  FreshKeyQueries.bind_left h hk

example (h : FreshKeyQueries key available program)
    (hk : ∀ x, AllQueriesSatisfy (next x) (key · = none)) :
    FreshKeyQueries key available (program >>= next) :=
  FreshKeyQueries.bind_right h hk

example {left : OracleSpec.{uQuery, uQuery} ι} {middle : OracleSpec.{uQuery, uQuery} κ}
    {right : OracleSpec.{uQuery, uQuery} ν} {select : ι ⊕ (κ ⊕ ν) → Option K}
    {p : OracleComp (left + (middle + right)) α} (h : FreshKeyQueries select available p) :
    FreshKeyQueries (select ∘ Equiv.sumAssoc ι κ ν) available
      (liftComp p ((left + middle) + right)) :=
  FreshKeyQueries.liftComp_add_assoc h

end Freshness

-- every logged answer of a cached run is in the final cache
example {κ : Type uQuery} {keyed : OracleSpec.{uQuery, uQuery} κ} [DecidableEq κ]
    [MonadAttach target] [ExactMonadAttach target] (so : QueryImpl keyed target)
    (program : OracleComp keyed α) (cache : keyed.QueryCache)
    {z : (α × OracleSpec.QueryLog keyed) × keyed.QueryCache}
    (hz : z ∈ support ((simulateQ so.withCaching program.withQueryLog).run cache)) :
    cache ≤ z.2 ∧ ∀ e ∈ z.1.2, z.2 e.1 = some e.2 :=
  OracleComp.le_and_cache_eq_some_of_mem_support_run_simulateQ_withCaching_withQueryLog
    so program cache hz

-- a weighted bound transfers through a stateful handler
example {σ : Type uQuery} {ω : Type uTarget} [AddCommMonoid ω] [Preorder ω]
    [IsOrderedAddMonoid ω] {program : OracleComp spec₁ α} {c₁ : CostModel spec₁ ω}
    {c₂ : CostModel spec₂ ω} {B : ω} (h : WorstCaseCostBound program c₁ B)
    (impl : QueryImpl spec₁ (StateT σ (OracleComp spec₂)))
    (hstep : ∀ q s, WorstCaseCostBound ((impl q).run s) c₂ (c₁.queryCost q)) (s : σ) :
    WorstCaseCostBound ((simulateQ impl program).run s) c₂ B :=
  h.simulateQ_run impl hstep s

-- inlining a side handler has the joint law of running it beside the keyed handler
example {σ τ : Type uQuery} (h : QueryImpl.Stateful spec₁ spec₂ σ)
    (o : QueryImpl.Stateful spec₁ spec₃ τ) (program : OracleComp (spec₁ + (spec₂ + spec₃)) α)
    (s : σ) (c : τ) :
    (fun z : (α × σ) × τ => (z.1.1, z.1.2, z.2)) <$>
      (simulateQ (spec₁.passthrough + o)
        ((QueryImpl.Stateful.inlineSide h).runState s program)).run c =
      (simulateQ (spec₁.passthrough + h.parallelStateT o) program).run (s, c) :=
  QueryImpl.Stateful.run_simulateQ_runState_inlineSide h o program s c

-- inlining preserves a count bound on the keyed summand
example {ν ι D σ : Type uQuery}
    {I : OracleSpec.{uQuery, uQuery} ν} {side : OracleSpec.{uQuery, uQuery} ι}
    {keyed : OracleSpec.{uQuery, uQuery} D} (h : QueryImpl.Stateful I side σ)
    (program : OracleComp (I + (side + keyed)) α) (s : σ)
    {counts : ν ⊕ (ι ⊕ D) → Prop} [DecidablePred counts]
    (hcounts : ∀ key, counts (.inr (.inr key))) {Q : ℕ}
    (hQ : OracleComp.IsQueryBoundP program counts Q) :
    OracleComp.IsQueryBoundP ((QueryImpl.Stateful.inlineSide h).runState s program)
      (fun t => t.isRight = true) Q :=
  OracleComp.isQueryBoundP_runState_inlineSide h program s hcounts hQ

-- inlining preserves a weighted bound with arbitrary imports and cost carrier
example {σ : Type uQuery} {ω : Type uTarget} [AddCommMonoid ω] [Preorder ω]
    [IsOrderedAddMonoid ω] (h : QueryImpl.Stateful spec₁ spec₂ σ)
    (program : OracleComp (spec₁ + (spec₂ + spec₃)) α) (weight : ι₃ → ω) (s : σ)
    {B : ω} (hbound : WorstCaseCostBound program
      ⟨Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) weight)⟩ B) :
    WorstCaseCostBound ((QueryImpl.Stateful.inlineSide h).runState s program)
      ⟨Sum.elim (fun _ => 0) weight⟩ B :=
  worstCaseCostBound_runState_inlineSide h program weight s hbound

-- a lift into the left summand costs nothing, with costs in `ℕ` and responses in `uQuery`
example (cost : CostModel (spec₁ + spec₂) ℕ) (hcost : ∀ q, cost.queryCost (.inl q) = 0)
    (program : OracleComp spec₁ α) :
    WorstCaseCostBound (OracleComp.liftComp program (spec₁ + spec₂)) cost 0 :=
  worstCaseCostBound_liftComp_add_left cost hcost program

end VCVioTest.UniversePolymorphism
