/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module

public import VCVio.CryptoFoundations.SigmaProtocol
public import VCVio.CryptoFoundations.SignatureAlg
public import VCVio.CryptoFoundations.HardnessAssumptions.HardRelation
public import VCVio.OracleComp.HasQuery.Morphism
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.QueryTracking.QueryCost
public import VCVio.OracleComp.Coercions.Add.Basic
public import VCVio.OracleComp.ProbCompLift
public import PolyFun.Control.Monad.Measure.SemanticsVia
public import VCVio.EvalDist.Defs.Measure.Core
public import ToMathlib.MeasureTheory.Measure.GiryMonad
public import VCVio.ProgramLogic.NotationCore
public import VCVio.ProgramLogic.Tactics.Unary

/-!
# Fiat-Shamir transform for Σ-protocols

This file defines the Fiat-Shamir transform without aborts. From a Σ-protocol and a generable
relation it builds a signature scheme in the random-oracle model. Key generation samples a pair
`(pk, sk)` from the relation. To sign `msg`, the signer runs the prover's commitment step to get
`c`, queries the random oracle on `(msg, c)` to get the challenge, and outputs `c` with the
prover's response `s`. To verify `(c, s)`, the verifier queries the random oracle on `(msg, c)`
and runs the Σ-protocol verifier.

The transform is defined once for any monad with a lift of `ProbComp` and query access to the
random oracle. `FiatShamir.inROM` instantiates it in `OracleComp`, and `FiatShamir.runtime`
answers the random-oracle queries with a lazily sampled random oracle. The forking argument is
in `VCVio.CryptoFoundations.FiatShamir.Sigma.Fork` and the EUF-CMA reduction in
`VCVio.CryptoFoundations.FiatShamir.Sigma.Security`.

## Main definitions

* `FiatShamir σ hr M`: the Fiat-Shamir signature scheme with messages in `M` and signatures in
  `Commit × Resp`, in any monad `m` with the required lifts and query access.
* `FiatShamir.inROM`: the scheme in `OracleComp (unifSpec + (M × Commit →ₒ Chal))`.
* `FiatShamir.runtime M`: the random-oracle semantics, a lazily sampled random oracle started
  from the empty cache.
* `FiatShamir.runtimeWithCache M cache`: the same random oracle started from `cache`, which is
  how a proof programs the random oracle.

## Main statements

* `FiatShamir.perfectlyCorrect`: perfect completeness of the Σ-protocol implies perfect
  completeness of the signature scheme under `FiatShamir.runtime`.
* `FiatShamir.map_construction`: a monad morphism that preserves random-oracle queries and the
  lift of `ProbComp` maps the scheme in one monad to the scheme in the other.
* `FiatShamir.sign_usesExactlyOneQuery`, `FiatShamir.verify_usesExactlyOneQuery`: signing and
  verification each make exactly one random-oracle query.
* `FiatShamir.sign_usesCostAsQueryCost`, `FiatShamir.verify_usesExactQueryCost`: the weighted
  query cost of signing and of verification is the weight of the one query `(msg, c)`.

-/

@[expose] public section

universe u v

open MeasureTheory OracleComp OracleSpec

variable {Stmt Wit Commit PrvState Chal Resp : Type}
    {rel : Stmt → Wit → Bool}

/-- The Fiat-Shamir signature scheme of the Σ-protocol `sigmaAlg` and the generable relation
`hr`. Key generation runs `hr.gen`. Signing `msg` runs the prover's commitment step to get
`(c, e)`, queries the random oracle on `(msg, c)` for a challenge `r`, and returns `c` with the
response to `r`. Verifying `(c, s)` queries the random oracle on `(msg, c)` and runs the
Σ-protocol verifier.

The Σ-protocol's own monad `mσ` is separate from the signature scheme's monad `m`, and is
required only to lift into it: the transform never samples a challenge from the Σ-protocol, so
a prover that queries oracles of its own is admissible here. The results below are stated at
`mσ := ProbComp`. -/
def FiatShamir
    {m : Type → Type v} [Monad m] {mσ : Type → Type}
    (sigmaAlg : SigmaProtocol mσ Stmt Wit Commit PrvState Chal Resp rel)
    (hr : GenerableRelation Stmt Wit rel) (M : Type)
    [MonadLiftT ProbComp m] [MonadLiftT mσ m] [HasQuery (M × Commit →ₒ Chal) m] :
    SignatureAlg m
      (M := M) (PK := Stmt) (SK := Wit) (S := Commit × Resp) where
  keygen := monadLift hr.gen
  sign := fun pk sk msg => do
    let (c, e) ← (monadLift (sigmaAlg.commit pk sk) : m _)
    let r ← HasQuery.query (spec := (M × Commit →ₒ Chal)) (msg, c)
    let s ← (monadLift (sigmaAlg.respond pk sk e r) : m _)
    pure (c, s)
  verify := fun pk msg (c, s) => do
    let r' ← HasQuery.query (spec := (M × Commit →ₒ Chal)) (msg, c)
    pure (sigmaAlg.verify pk c r' s)

namespace FiatShamir

variable {Stmt Wit Commit PrvState Chal Resp : Type} {rel : Stmt → Wit → Bool}

/-- The Fiat-Shamir signature scheme in the random oracle model: the transform instantiated in
`OracleComp (unifSpec + (M × Commit →ₒ Chal))`, whose hash queries `runtime M` answers with a
lazily sampled random oracle. -/
abbrev inROM (sigmaAlg : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel)
    (hr : GenerableRelation Stmt Wit rel) (M : Type) :
    SignatureAlg (OracleComp (unifSpec + (M × Commit →ₒ Chal)))
      (M := M) (PK := Stmt) (SK := Wit) (S := Commit × Resp) :=
  FiatShamir (m := OracleComp (unifSpec + (M × Commit →ₒ Chal))) sigmaAlg hr M

section semantics

variable (M : Type)
variable [SampleableType Chal]

open scoped Classical in
/-- The random-oracle semantics of the Fiat-Shamir scheme, started from the cache `cache`.

This is the cache-parametric form of `runtime`: the random oracle is preloaded with `cache`, so
queries that hit return the cached value and misses fall through to fresh uniform sampling and
get cached for later. Specializing `cache := ∅` recovers the standard fresh-RO runtime
(`runtime`).

The `cache` parameter is how a proof **programs** the random oracle: to fix the answers at
chosen points in advance, run the experiment under `runtimeWithCache cache` instead of
`runtime`. -/
noncomputable def runtimeWithCache
    (cache : (M × Commit →ₒ Chal).QueryCache) :
    ProbCompRuntime (OracleComp (unifSpec + (M × Commit →ₒ Chal))) :=
  ProbCompRuntime.rom (M × Commit →ₒ Chal) cache

open scoped Classical in
/-- The random-oracle semantics of the Fiat-Shamir scheme: uniform sampling, and a lazily
sampled random oracle for the hash queries, started from the empty cache.

Definitionally equal to `runtimeWithCache ∅`: the standard runtime is the cache-parametric one
preloaded with the empty cache. -/
noncomputable def runtime :
    ProbCompRuntime (OracleComp (unifSpec + (M × Commit →ₒ Chal))) :=
  runtimeWithCache M ∅

@[simp] lemma runtime_eq_runtimeWithCache_empty :
    (runtime M : ProbCompRuntime (OracleComp (unifSpec + (M × Commit →ₒ Chal)))) =
      runtimeWithCache M ∅ := rfl

open scoped Classical in
/-- Under `runtimeWithCache M cache`, the distribution of `oa` is the output distribution of
the lazy random-oracle simulation of `oa` started from `cache`. -/
lemma runtimeWithCache_evalDist
    (cache : (M × Commit →ₒ Chal).QueryCache)
    {α : Type} [MeasurableSpace α]
    (oa : OracleComp (unifSpec + (M × Commit →ₒ Chal)) α) :
    (runtimeWithCache M cache).evalDist oa =
      𝒟[(simulateQ (M × Commit →ₒ Chal).romImpl oa).run' cache] :=
  rfl

open scoped Classical in
/-- The Fiat-Shamir runtime commutes with binding a lifted `ProbComp` prefix:
evaluating `liftM oa >>= rest` under the runtime is the same as first sampling
`oa` and then integrating the runtime measures of `rest x`. -/
lemma runtimeWithCache_evalDist_bind_liftComp
    (cache : (M × Commit →ₒ Chal).QueryCache)
    {α β : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β]
    (oa : ProbComp α)
    (rest : α → OracleComp (unifSpec + (M × Commit →ₒ Chal)) β) :
    (runtimeWithCache M cache).evalDist (liftM oa >>= rest) =
      Measure.bind 𝒟[oa] fun x => (runtimeWithCache M cache).evalDist (rest x) :=
  ProbCompRuntime.rom_evalDist_bind_liftM cache oa rest

/-- Empty-cache instance of `runtimeWithCache_evalDist_bind_liftComp`. -/
lemma runtime_evalDist_bind_liftComp
    {α β : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β]
    (oa : ProbComp α)
    (rest : α → OracleComp (unifSpec + (M × Commit →ₒ Chal)) β) :
    (runtime M).evalDist (liftM oa >>= rest) =
      Measure.bind 𝒟[oa] fun x => (runtime M).evalDist (rest x) :=
  runtimeWithCache_evalDist_bind_liftComp M ∅ oa rest

end semantics

section naturality

variable (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel)
  (hr : GenerableRelation Stmt Wit rel) (M : Type)

variable {m : Type → Type u} [Monad m]
  {n : Type → Type v} [Monad n]
  [MonadLiftT ProbComp m] [MonadLiftT ProbComp n]
  [HasQuery (M × Commit →ₒ Chal) m] [HasQuery (M × Commit →ₒ Chal) n]

/-- Fiat-Shamir is natural in the monad: if a monad morphism `F : m → n` preserves
random-oracle queries and commutes with the lift of `ProbComp`, then mapping the scheme in `m`
along `F` gives the scheme in `n`.

The transform is defined once over `HasQuery`. This theorem lets a proof instantiate it in one
monad and move it along a query-preserving morphism into another monad used for the analysis. -/
theorem map_construction
    (F : HasQuery.QueryHom (M × Commit →ₒ Chal) m n)
    (hLift : HasQuery.PreservesProbCompLift (m := m) (n := n) F.toMonadHom) :
    SignatureAlg.map F.toMonadHom (FiatShamir (m := m) σ hr M) =
      FiatShamir (m := n) σ hr M := by
  apply SignatureAlg.ext
  · simpa [FiatShamir, liftM, MonadLiftT.monadLift, -QueryImpl.toHasQuery_query]
      using hLift hr.gen
  · funext pk sk msg
    simp [FiatShamir, hLift (σ.commit pk sk), fun e r => hLift (σ.respond pk sk e r),
      HasQuery.map_query, -QueryImpl.toHasQuery_query]
  · funext pk msg sig
    cases sig
    simp [FiatShamir, HasQuery.map_query, -QueryImpl.toHasQuery_query]

end naturality

section costAccounting

variable (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel)
  (hr : GenerableRelation Stmt Wit rel) (M : Type)

variable {m : Type → Type u} [Monad m] [LawfulMonad m]
  [MonadLiftT ProbComp m]

private lemma sign_outputs_withAddCost_eq_eval {ω : Type} [AddMonoid ω]
    (runtime : QueryImpl (M × Commit →ₒ Chal) m) (pk : Stmt) (sk : Wit) (msg : M)
    (costFn : M × Commit → ω) :
    AddWriterT.outputs
        (HasQuery.Program.withAddCost
          (fun [HasQuery (M × Commit →ₒ Chal) (AddWriterT ω m)] =>
            (FiatShamir (m := AddWriterT ω m) σ hr M).sign pk sk msg)
          runtime costFn) =
      HasQuery.Program.eval
        (fun [HasQuery (M × Commit →ₒ Chal) m] =>
          (FiatShamir (m := m) σ hr M).sign pk sk msg)
        runtime := by
  suffices h :
      (do
        let a ← WriterT.run (monadLift (σ.commit pk sk) : AddWriterT ω m (Commit × PrvState))
        let r ← runtime (msg, a.1.1)
        (fun z : Resp × Multiplicative ω ↦ (a.1.1, z.1)) <$>
          WriterT.run (monadLift (σ.respond pk sk a.1.2 r) : AddWriterT ω m Resp)) =
      (do
        let a ← (monadLift (σ.commit pk sk) : m (Commit × PrvState))
        let r ← runtime (msg, a.1)
        Prod.mk a.1 <$> (monadLift (σ.respond pk sk a.2 r) : m Resp)) by
    simpa [HasQuery.Program.eval, HasQuery.Program.withAddCost, AddWriterT.outputs, FiatShamir,
      QueryImpl.withAddCost_apply, AddWriterT.addTell] using h
  change (do
      let a ← WriterT.run (monadLift ((monadLift (σ.commit pk sk) : m (Commit × PrvState))) :
        AddWriterT ω m (Commit × PrvState))
      let r ← runtime (msg, a.1.1)
      (fun z : Resp × Multiplicative ω ↦ (a.1.1, z.1)) <$>
        WriterT.run (monadLift ((monadLift (σ.respond pk sk a.1.2 r) : m Resp)) :
          AddWriterT ω m Resp)) = _
  simp [bind_map_left]

private lemma sign_costs_withAddCost_eq {ω : Type} [AddMonoid ω]
    (runtime : QueryImpl (M × Commit →ₒ Chal) m) (pk : Stmt) (sk : Wit) (msg : M)
    (costFn : M × Commit → ω) :
    AddWriterT.costs
        (HasQuery.Program.withAddCost
          (fun [HasQuery (M × Commit →ₒ Chal) (AddWriterT ω m)] =>
            (FiatShamir (m := AddWriterT ω m) σ hr M).sign pk sk msg)
          runtime costFn) =
      (fun sig ↦ costFn (msg, sig.1)) <$>
        HasQuery.Program.eval
          (fun [HasQuery (M × Commit →ₒ Chal) m] =>
            (FiatShamir (m := m) σ hr M).sign pk sk msg)
          runtime := by
  suffices h :
      (do
        let a ← WriterT.run (monadLift (σ.commit pk sk) : AddWriterT ω m (Commit × PrvState))
        let r ← runtime (msg, a.1.1)
        (fun z : Resp × Multiplicative ω ↦
          Multiplicative.toAdd a.2 +
            (costFn (msg, a.1.1) + Multiplicative.toAdd z.2)) <$>
          WriterT.run (monadLift (σ.respond pk sk a.1.2 r) : AddWriterT ω m Resp)) =
      (do
        let a ← (monadLift (σ.commit pk sk) : m (Commit × PrvState))
        let r ← runtime (msg, a.1)
        (fun _ ↦ costFn (msg, a.1)) <$>
          (monadLift (σ.respond pk sk a.2 r) : m Resp)) by
    simpa [HasQuery.Program.eval, HasQuery.Program.withAddCost, AddWriterT.costs, FiatShamir,
      QueryImpl.withAddCost_apply, AddWriterT.addTell] using h
  change (do
      let a ← WriterT.run (monadLift ((monadLift (σ.commit pk sk) : m (Commit × PrvState))) :
        AddWriterT ω m (Commit × PrvState))
      let r ← runtime (msg, a.1.1)
      (fun z : Resp × Multiplicative ω ↦
        Multiplicative.toAdd a.2 +
          (costFn (msg, a.1.1) + Multiplicative.toAdd z.2)) <$>
        WriterT.run (monadLift ((monadLift (σ.respond pk sk a.1.2 r) : m Resp)) :
          AddWriterT ω m Resp)) = _
  simp [bind_map_left]

/-- Fiat-Shamir signing has query cost determined by its output: the signature `(c, s)` records
the unique queried commitment `c`, so the total weighted query cost is exactly
`costFn (msg, c)`. -/
theorem sign_usesCostAsQueryCost {ω : Type} [AddMonoid ω]
    (runtime : QueryImpl (M × Commit →ₒ Chal) m) (pk : Stmt) (sk : Wit) (msg : M)
    (costFn : M × Commit → ω) :
    HasQuery.UsesCostAs
      (fun [HasQuery (M × Commit →ₒ Chal) (AddWriterT ω m)] =>
        (FiatShamir (m := AddWriterT ω m) σ hr M).sign pk sk msg)
      runtime costFn (fun sig ↦ costFn (msg, sig.1)) := by
  rw [HasQuery.UsesCostAs, AddWriterT.costsAs_iff, sign_outputs_withAddCost_eq_eval]
  exact sign_costs_withAddCost_eq σ hr M runtime pk sk msg costFn

/-- Fiat-Shamir signing has expected weighted query cost equal to the expectation of the queried
commitment cost over the output signature distribution. -/
theorem sign_expectedQueryCost_eq_outputExpectation {ω : Type}
    [MeasurableSpace ω] [AddMonoid ω] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    [MeasurableSpace (Commit × Resp)]
    (runtime : QueryImpl (M × Commit →ₒ Chal) m) (pk : Stmt) (sk : Wit) (msg : M)
    (costFn : M × Commit → ω) (val : ω → ENNReal)
    (hcostMeas : Measurable fun sig : Commit × Resp ↦ costFn (msg, sig.1))
    (hval : Measurable val) :
    ExpectedQueryCost[
      (FiatShamir σ hr M).sign pk sk msg in runtime by costFn using val
    ] = ∫⁻ sig, val (costFn (msg, sig.1)) ∂𝒟[HasQuery.Program.eval
      (fun [HasQuery (M × Commit →ₒ Chal) m] ↦
        (FiatShamir (m := m) σ hr M).sign pk sk msg) runtime] := by
  rw [HasQuery.expectedQueryCost_eq_lintegral_outputs_of_usesCostAs
    (sign_usesCostAsQueryCost σ hr M runtime pk sk msg costFn) hcostMeas hval,
    sign_outputs_withAddCost_eq_eval]

/-- Fiat-Shamir signing makes exactly one random-oracle query under unit-cost instrumentation. -/
theorem sign_usesExactlyOneQuery
    (runtime : QueryImpl (M × Commit →ₒ Chal) m) (pk : Stmt) (sk : Wit) (msg : M) :
    Queries[ (FiatShamir σ hr M).sign pk sk msg in runtime ] = 1 := by
  change HasQuery.UsesCostAs
    (fun [HasQuery (M × Commit →ₒ Chal) (AddWriterT ℕ m)] =>
      (FiatShamir (m := AddWriterT ℕ m) σ hr M).sign pk sk msg)
    runtime (fun _ ↦ 1) (fun _ ↦ 1)
  exact sign_usesCostAsQueryCost σ hr M runtime pk sk msg fun _ ↦ (1 : ℕ)

/-- Fiat-Shamir verification incurs exactly the weighted cost assigned to the single
random-oracle query on `(msg, sig.1)`. -/
theorem verify_usesExactQueryCost {ω : Type} [AddMonoid ω]
    (runtime : QueryImpl (M × Commit →ₒ Chal) m) (pk : Stmt) (msg : M) (sig : Commit × Resp)
    (costFn : M × Commit → ω) :
    QueryCost[ (FiatShamir σ hr M).verify pk msg sig in runtime by costFn ] =
      costFn (msg, sig.1) := by
  rcases sig with ⟨c, s⟩
  simp [HasQuery.UsesCostExactly, AddWriterT.hasCost_iff, HasQuery.Program.withAddCost,
    FiatShamir, QueryImpl.withAddCost_apply, AddWriterT.outputs, AddWriterT.costs,
    AddWriterT.addTell]

/-- Fiat-Shamir verification has expected weighted query cost equal to the weight of its single
random-oracle query. -/
theorem verify_expectedQueryCost_eq {ω : Type}
    [MeasurableSpace ω] [AddMonoid ω] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    (runtime : QueryImpl (M × Commit →ₒ Chal) m) (pk : Stmt) (msg : M)
    (sig : Commit × Resp) (costFn : M × Commit → ω) (val : ω → ENNReal)
    (hval : Measurable val)
    [IsProbabilityMeasure 𝒟[HasQuery.queryCostDist
      (fun [HasQuery (M × Commit →ₒ Chal) (AddWriterT ω m)] ↦
        (FiatShamir σ hr M).verify pk msg sig) runtime costFn]] :
    ExpectedQueryCost[
      (FiatShamir σ hr M).verify pk msg sig in runtime by costFn using val
    ] = val (costFn (msg, sig.1)) :=
  HasQuery.expectedQueryCost_eq_of_usesCostExactly
    (verify_usesExactQueryCost σ hr M runtime pk msg sig costFn) hval

/-- Fiat-Shamir verification makes exactly one random-oracle query under unit-cost
instrumentation. -/
theorem verify_usesExactlyOneQuery
    (runtime : QueryImpl (M × Commit →ₒ Chal) m) (pk : Stmt) (msg : M)
    (sig : Commit × Resp) :
    Queries[ (FiatShamir σ hr M).verify pk msg sig in runtime ] = 1 := by
  simpa [HasQuery.UsesExactlyQueries] using
    verify_usesExactQueryCost σ hr M runtime pk msg sig fun _ ↦ (1 : ℕ)

attribute [simp] sign_usesExactlyOneQuery verify_usesExactlyOneQuery

end costAccounting

section correctness

variable (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel)
  (hr : GenerableRelation Stmt Wit rel) (M : Type)

open scoped Classical in
private lemma perfectlyCorrect_evalDist_eq [SampleableType Chal] (msg : M) :
    (runtime M).evalDist (do
      let (pk, sk) ← (FiatShamir.inROM σ hr M).keygen
      let sig ← (FiatShamir.inROM σ hr M).sign pk sk msg
      (FiatShamir.inROM σ hr M).verify pk msg sig) =
      𝒟[do
        let (pk, sk) ← hr.gen
        let (c, e) ← σ.commit pk sk
        let r ← $ᵗ Chal
        let s ← σ.respond pk sk e r
        pure (σ.verify pk c r s)] := by
  rw [runtime_eq_runtimeWithCache_empty, runtimeWithCache_evalDist]
  dsimp only [inROM, FiatShamir]
  simp only [simulateQ_bind, simulateQ_pure]
  have hpeel : ∀ {α β : Type} (oa : ProbComp α)
      (rest : α → StateT ((M × Commit →ₒ Chal).QueryCache) ProbComp β)
      (s : (M × Commit →ₒ Chal).QueryCache),
      (simulateQ (M × Commit →ₒ Chal).romImpl (monadLift oa) >>= rest).run' s =
        oa >>= fun x => (rest x).run' s :=
    fun oa rest s => roSim.run'_liftM_bind
      (randomOracle : QueryImpl (M × Commit →ₒ Chal)
        (StateT ((M × Commit →ₒ Chal).QueryCache) ProbComp)) oa rest s
  have hSimQuery : ∀ (q : M × Commit),
      simulateQ (M × Commit →ₒ Chal).romImpl (HasQuery.query q) = randomOracle q :=
    roSim.simulateQ_HasQuery_query randomOracle
  have hro_miss : ∀ {β : Type} (q : M × Commit)
      (rest : Chal → StateT ((M × Commit →ₒ Chal).QueryCache) ProbComp β),
      ((randomOracle : QueryImpl (M × Commit →ₒ Chal)
          (StateT ((M × Commit →ₒ Chal).QueryCache) ProbComp)) q >>= rest).run' ∅ =
        $ᵗ Chal >>= fun r =>
          (rest r).run' ((∅ : (M × Commit →ₒ Chal).QueryCache).cacheQuery q r) := by
    intro β q rest
    rw [StateT.run'_bind']
    simp [randomOracle, QueryImpl.withCaching_apply, uniformSampleImpl_apply]
  simp only [monad_norm]
  rw [hpeel]
  simp_rw [hpeel, hSimQuery, hro_miss, hpeel]
  have hro_hit : ∀ {β : Type} (q : M × Commit) (r : Chal)
      (rest : Chal → StateT ((M × Commit →ₒ Chal).QueryCache) ProbComp β),
      ((randomOracle : QueryImpl (M × Commit →ₒ Chal)
          (StateT ((M × Commit →ₒ Chal).QueryCache) ProbComp)) q >>= rest).run'
          ((∅ : (M × Commit →ₒ Chal).QueryCache).cacheQuery q r) =
        (rest r).run' ((∅ : (M × Commit →ₒ Chal).QueryCache).cacheQuery q r) := by
    intro β q r rest
    rw [StateT.run'_bind']
    simp [randomOracle, QueryImpl.withCaching_apply]
  simp_rw [hro_hit, StateT.run'_pure']

open scoped Classical in
/-- If the Σ-protocol is perfectly complete, the Fiat-Shamir signature scheme is perfectly
complete in the random-oracle model: for every message, the run of key generation, signing and
verification under `runtime M` accepts with probability `1`. -/
theorem perfectlyCorrect [SampleableType Chal]
    (hc : σ.PerfectlyComplete) :
    SignatureAlg.PerfectlyComplete
      (FiatShamir.inROM σ hr M)
      (runtime M) := by
  intro msg
  rw [perfectlyCorrect_evalDist_eq σ hr M msg, ← prEvent_eq_evalDist_singleton]
  vcstep
  vcstep using (fun x => OracleComp.ProgramLogic.propInd (x ∈ support hr.gen))
  · simpa [OracleComp.ProgramLogic.propInd] using
      OracleComp.ProgramLogic.triple_support (oa := hr.gen)
  · intro x
    rcases x with ⟨pk, sk⟩
    by_cases hx : (pk, sk) ∈ support hr.gen
    · have hrel : rel pk sk = true := hr.gen_sound pk sk hx
      simpa [← OracleComp.ProgramLogic.propInd_eq_ite, hx] using
        (OracleComp.ProgramLogic.triple_prEvent_eq_one
          (oa := do
            let (c, e) ← σ.commit pk sk
            let r ← $ᵗ Chal
            let s ← σ.respond pk sk e r
            pure (σ.verify pk c r s))
          (p := (· = true))
          (h := by
            rw [prEvent_eq_evalDist_singleton]
            exact hc.evalDist_uniform_challenge_eq_one hrel))
    · simpa [← OracleComp.ProgramLogic.propInd_eq_ite, hx] using
        (OracleComp.ProgramLogic.triple_zero
          (oa := do
            let (c, e) ← σ.commit pk sk
            let r ← $ᵗ Chal
            let s ← σ.respond pk sk e r
            pure (σ.verify pk c r s))
          (post := fun y => if y = true then 1 else 0))

end correctness

end FiatShamir
