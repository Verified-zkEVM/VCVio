/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.CryptoFoundations.SignatureAlg.SigningView
public import VCVio.OracleComp.QueryTracking.WriterCost
public import VCVio.OracleComp.QueryTracking.ObservationOracle

/-!
# Signature experiments with query costs

This file adds cost accounting to the experiment of a signing view
(`SignatureAlg.SigningView.experiment`). The counted experiment
`SignatureAlg.SigningView.countedExperiment policy view adv` plays the same game: it samples
`(pk, sk)` with `view.keygen`, runs `adv pk` with the ambient oracles and a logged signing
oracle, and verifies the candidate `(request, sig)` with `view.verify`. Along the way it adds up
a cost. It returns the candidate, the log of every signing reply, the verification result and the
total cost (`SignatureAlg.SigningView.Observation`). It returns no win bit: a caller applies
`SignatureAlg.SigningView.Wins` or another freshness check to the result.

A cost policy `policy : Event spec Request → C` into an additive monoid `C` sets the cost.
Each ambient query is an event `.ambient phase input` with its input and the phase that makes it
(`SignatureAlg.SigningView.Phase`): key generation, the adversary's own queries, a signing call,
or the final verification. Each signing query is also an event `.signingAttempt request`, charged
before the signing algorithm runs, whether or not it rejects the request. Every query is charged
when it is made, before a handler of the ambient oracles answers it: a query that a caching
handler answers from its cache is still charged. Charges are added in execution order, and `C`
need not be commutative.

The counted experiment leaves the ambient oracles uninterpreted. A handler of `spec`, such as a
random oracle with an initial cache, is applied to the whole counted experiment, and the same
handler answers the queries of every phase.

Dropping the cost gives the plain experiment back, with the same candidate, reply log and
verification result. This also holds after a stateful handler, with the same final state, and
after any continuation. None of these statements assumes a bound on the queries or signing
requests, or a probability semantics.

The section `Events` builds the same experiment as a program that makes an extra query for each
event, and shows that charging these queries gives the counted experiment.

## Main definitions

* `SignatureAlg.SigningView.Phase`: key generation, adversary, signer or verification.
* `SignatureAlg.SigningView.Event`: an ambient query with its phase and input, or a signing
  attempt with its request.
* `SignatureAlg.SigningView.costed policy phase body`: run `body` and charge each of its queries
  in phase `phase`.
* `SignatureAlg.SigningView.countedSigningOracle`, `SignatureAlg.SigningView.countedHandler`: the
  signing oracle and the adversary's handler with costs.
* `SignatureAlg.SigningView.countedPhase`: the adversary's run with costs: its output, the reply
  log and the cost.
* `SignatureAlg.SigningView.Observation`: an `Outcome` together with its total cost.
* `SignatureAlg.SigningView.countedExperiment`: the experiment with costs.
* `SignatureAlg.SigningView.Events.fullExperiment`, `SignatureAlg.SigningView.Events.costImpl`:
  the experiment with explicit event queries, and the handler that charges them.

## Main statements

* `SignatureAlg.SigningView.countedExperiment_erases`: dropping the cost gives
  `view.experiment adv`.
* `SignatureAlg.SigningView.countedExperiment_erases_run`: the same under a stateful handler,
  with the same final state.
* `SignatureAlg.SigningView.countedExperiment_policy_erasure`: the candidate, reply log and
  verification result do not depend on the cost policy.
* `SignatureAlg.SigningView.ofTotal_countedWinningProgram`: for an ordinary scheme, the win bit of
  the counted experiment is the SUF-CMA experiment `SignatureAlg.strongUnforgeableExperiment`.
* `SignatureAlg.SigningView.Events.simulateQ_fullKeys`,
  `SignatureAlg.SigningView.Events.runObs_fullKeys_eq_counted`: charging the event queries, with
  `Events.costImpl` or with `runObs`, gives the counted experiment.
-/

public section

open OracleSpec OracleComp

universe r v idx

namespace SignatureAlg.SigningView

/-- The phase in which an ambient query is made. -/
inductive Phase where
  /-- Queries issued by key generation. -/
  | keygen
  /-- Queries issued directly by the adversary. -/
  | adversary
  /-- Queries issued inside a signing algorithm. -/
  | signer
  /-- Queries issued by the final verifier. -/
  | verification
  deriving DecidableEq, Repr

/-- An event that a cost policy charges: an ambient query with its phase and input, or a signing
request, charged before the signing algorithm runs. -/
inductive Event {ι : Type idx} (spec : OracleSpec.{idx, r} ι) (Request : Type) : Type idx where
  /-- An ambient query's execution phase and actual input. -/
  | ambient : Phase → spec.Domain → Event spec Request
  /-- An attempted signing request, observed before its signer executes. -/
  | signingAttempt : Request → Event spec Request

variable {ι : Type idx} {spec : OracleSpec ι} {Request PK SK Sig Reply C : Type}

/-- Computations over the ambient oracles `spec` that add up a cost in `C`. -/
abbrev CostM (spec : OracleSpec.{idx, r} ι) (C : Type) := AddWriterT C (OracleComp spec)
/-- `CostM` with a log of signing requests and their replies, in execution order. -/
abbrev LoggedCostM (spec : OracleSpec.{idx, r} ι) (Request Reply C : Type) :=
  WriterT (QueryLog (Request →ₒ Reply)) (CostM spec C)

/-- Run `body` and charge each of its queries `input` the cost `policy (.ambient phase input)`,
before the query is made. -/
@[expose] def costed [AddMonoid C] (policy : Event spec Request → C) (phase : Phase)
    {α : Type} (body : OracleComp spec α) : CostM spec C α :=
  simulateQ ((QueryImpl.id' spec).withAddCost (fun input => policy (.ambient phase input))) body

/-- A computation without queries costs nothing. -/
@[simp] theorem costed_pure [AddMonoid C] (policy : Event spec Request → C) (phase : Phase)
    {α : Type} (value : α) : costed policy phase (pure value) = pure value := rfl

/-- The cost of `body >>= next` is the cost of `body` followed by that of `next`. -/
theorem costed_bind [AddMonoid C] (policy : Event spec Request → C) (phase : Phase)
    {α β : Type} (body : OracleComp spec α) (next : α → OracleComp spec β) :
    costed policy phase (body >>= next) =
      (costed policy phase body >>= fun value => costed policy phase (next value)) :=
  simulateQ_bind _ body next

/-- A single query is charged before it is made. The charge does not depend on how a handler
later answers it, for example from a cache. -/
theorem costed_query [AddMonoid C] (policy : Event spec Request → C) (phase : Phase)
    (input : spec.Domain) :
    costed policy phase (liftM (spec.query input)) = (do
      AddWriterT.addTell (policy (.ambient phase input))
      liftM (liftM (spec.query input) : OracleComp spec (spec.Range input))) := by
  rw [costed, simulateQ_spec_query, QueryImpl.withAddCost_apply]
  rfl

private def forgetCost [AddMonoid C] : CostM spec C →ᵐ OracleComp spec where
  toFun {_α} body := Prod.fst <$> body.run
  toFun_pure' := WriterT.fst_map_run_pure
  toFun_bind' := WriterT.fst_map_run_bind

/-- Dropping the cost of `costed policy phase body` gives `body` back. -/
theorem costed_erases [AddMonoid C] (policy : Event spec Request → C) (phase : Phase)
    {α : Type} (body : OracleComp spec α) :
    Prod.fst <$> (costed policy phase body).runAdd = body := by
  rw [AddWriterT.fst_map_runAdd]
  simpa only [costed, QueryImpl.withAddCost, simulateQ_id'] using
    QueryImpl.fst_map_run_withCost (QueryImpl.id' spec)
      (fun input => Multiplicative.ofAdd (policy (.ambient phase input))) body

private def forgetCostWithLog [AddMonoid C] :
    LoggedCostM spec Request Reply C →ᵐ
      WriterT (QueryLog (Request →ₒ Reply)) (OracleComp spec) where
  toFun {_α} body := WriterT.mk (forgetCost body.run)
  toFun_pure' value := by
    change forgetCost (pure (value, [])) = pure (value, [])
    exact (forgetCost (spec := spec) (C := C)).mmap_pure _
  toFun_bind' body next := by
    change forgetCost (body.run >>= fun z =>
      Prod.map id (z.2 ++ ·) <$> (next z.1).run) = _
    simp only [MonadHom.mmap_bind, MonadHom.mmap_map]
    rfl

private theorem forgetCost_costed [AddMonoid C] (policy : Event spec Request → C)
    (phase : Phase) {α : Type} (body : OracleComp spec α) :
    forgetCost (costed policy phase body) = body := by
  simpa only [forgetCost, AddWriterT.fst_map_runAdd] using costed_erases policy phase body

private theorem forgetCost_addTell [AddMonoid C] (cost : C) :
    forgetCost (AddWriterT.addTell cost : CostM spec C PUnit) = pure ⟨⟩ := by
  simp [forgetCost]

/-- The signing oracle with costs, for the signing function `signer`. On a request it charges
`policy (.signingAttempt request)`, runs `signer request` with each of its queries charged in
phase `.signer`, and logs the request with its reply. -/
@[expose] def countedSigningOracleUsing [AddMonoid C] (policy : Event spec Request → C)
    (signer : Request → OracleComp spec Reply) :
    QueryImpl (Request →ₒ Reply) (LoggedCostM spec Request Reply C) :=
  QueryImpl.withLogging
    (QueryImpl.preInsert (spec := Request →ₒ Reply)
      ⟨fun request => costed policy .signer (signer request)⟩
      (fun request => AddWriterT.addTell (policy (.signingAttempt request))))

/-- One query to `countedSigningOracleUsing`: charge the attempt, run the signer with its
queries charged, and log the reply. -/
theorem countedSigningOracleUsing_run [AddMonoid C] (policy : Event spec Request → C)
    (signer : Request → OracleComp spec Reply) (request : Request) :
    (countedSigningOracleUsing policy signer request).run = (do
      AddWriterT.addTell (policy (.signingAttempt request))
      let reply ← costed policy .signer (signer request)
      return (reply, [⟨request, reply⟩])) := by
  simp [countedSigningOracleUsing, QueryImpl.withLogging_apply, monad_norm]

/-- `countedSigningOracleUsing` with the signer `view.sign pk sk`. -/
@[expose] def countedSigningOracle [AddMonoid C] (policy : Event spec Request → C)
    (view : SignatureAlg.SigningView (OracleComp spec) Request PK SK Sig Reply)
    (pk : PK) (sk : SK) : QueryImpl (Request →ₒ Reply) (LoggedCostM spec Request Reply C) :=
  countedSigningOracleUsing policy (view.sign pk sk)

/-- Each signing request is charged before the queries of the signing algorithm, and its reply
is logged. -/
theorem countedSigningOracle_run [AddMonoid C] (policy : Event spec Request → C)
    (view : SignatureAlg.SigningView (OracleComp spec) Request PK SK Sig Reply)
    (pk : PK) (sk : SK) (request : Request) :
    (countedSigningOracle policy view pk sk request).run = (do
      AddWriterT.addTell (policy (.signingAttempt request))
      let reply ← costed policy .signer (view.sign pk sk request)
      return (reply, [⟨request, reply⟩])) := by
  simp [countedSigningOracle, countedSigningOracleUsing, QueryImpl.withLogging_apply, monad_norm]

/-- The adversary's handler with costs, for the signing function `signer`. Each ambient query is
forwarded and charged in phase `.adversary`, and each signing query is answered by
`countedSigningOracleUsing policy signer`. Both kinds of query add to one cost, and the signing
replies go to one log. -/
@[expose] def countedHandlerUsing [AddMonoid C] (policy : Event spec Request → C)
    (signer : Request → OracleComp spec Reply) :
    QueryImpl (spec + (Request →ₒ Reply)) (LoggedCostM spec Request Reply C) :=
  QueryImpl.liftTarget (LoggedCostM spec Request Reply C)
    ((QueryImpl.id' spec).withAddCost (fun input => policy (.ambient .adversary input))) +
    countedSigningOracleUsing policy signer

/-- `countedHandlerUsing` with the signer `view.sign pk sk`. -/
@[expose] def countedHandler [AddMonoid C] (policy : Event spec Request → C)
    (view : SignatureAlg.SigningView (OracleComp spec) Request PK SK Sig Reply)
    (pk : PK) (sk : SK) :
    QueryImpl (spec + (Request →ₒ Reply)) (LoggedCostM spec Request Reply C) :=
  countedHandlerUsing policy (view.sign pk sk)

/-- Run a client with `countedHandlerUsing policy signer`. The result is the client's output and
the log of signing replies. The cost covers the client's own queries, each signing attempt and
the queries of each signing call. -/
@[expose] def countedPhaseUsing [AddMonoid C] (policy : Event spec Request → C)
    (signer : Request → OracleComp spec Reply)
    {α : Type} (body : OracleComp (spec + (Request →ₒ Reply)) α) :
    CostM spec C (α × QueryLog (Request →ₒ Reply)) :=
  (simulateQ (countedHandlerUsing policy signer) body).run

/-- The run of `body >>= next` adds the costs and concatenates the reply logs of the two runs. -/
theorem countedPhaseUsing_bind [AddMonoid C] (policy : Event spec Request → C)
    (signer : Request → OracleComp spec Reply) {α β : Type}
    (body : OracleComp (spec + (Request →ₒ Reply)) α)
    (next : α → OracleComp (spec + (Request →ₒ Reply)) β) :
    countedPhaseUsing policy signer (body >>= next) = (do
      let (a, left) ← countedPhaseUsing policy signer body
      let (b, right) ← countedPhaseUsing policy signer (next a)
      return (b, left ++ right)) := by
  simp [countedPhaseUsing]

/-- A single signing query charges the attempt and the queries of the signer, and logs the
reply. -/
theorem countedPhaseUsing_signingQuery [AddMonoid C] (policy : Event spec Request → C)
    (signer : Request → OracleComp spec Reply) (request : Request) :
    countedPhaseUsing policy signer
      (liftM ((spec + (Request →ₒ Reply)).query (.inr request))) = (do
        AddWriterT.addTell (policy (.signingAttempt request))
        let reply ← costed policy .signer (signer request)
        return (reply, [⟨request, reply⟩])) := by
  rw [countedPhaseUsing, simulateQ_spec_query]
  exact countedSigningOracleUsing_run policy signer request

/-- `countedPhaseUsing` with the signer `view.sign pk sk`: the run of the adversary with costs,
before verification. -/
@[expose] def countedPhase [AddMonoid C] (policy : Event spec Request → C)
    (view : SignatureAlg.SigningView (OracleComp spec) Request PK SK Sig Reply)
    (pk : PK) (sk : SK) {α : Type} (body : OracleComp (spec + (Request →ₒ Reply)) α) :
    CostM spec C (α × QueryLog (Request →ₒ Reply)) :=
  countedPhaseUsing policy (view.sign pk sk) body

/-- The run of `body >>= next` adds the costs and concatenates the reply logs of the two runs. -/
theorem countedPhase_bind [AddMonoid C] (policy : Event spec Request → C)
    (view : SignatureAlg.SigningView (OracleComp spec) Request PK SK Sig Reply)
    (pk : PK) (sk : SK) {α β : Type}
    (body : OracleComp (spec + (Request →ₒ Reply)) α)
    (next : α → OracleComp (spec + (Request →ₒ Reply)) β) :
    countedPhase policy view pk sk (body >>= next) = (do
      let (a, left) ← countedPhase policy view pk sk body
      let (b, right) ← countedPhase policy view pk sk (next a)
      return (b, left ++ right)) := by
  simp [countedPhase, countedPhaseUsing]

/-- A single signing query charges the attempt and the queries of `view.sign pk sk request`, and
logs the reply. -/
theorem countedPhase_signingQuery [AddMonoid C] (policy : Event spec Request → C)
    (view : SignatureAlg.SigningView (OracleComp spec) Request PK SK Sig Reply)
    (pk : PK) (sk : SK) (request : Request) :
    countedPhase policy view pk sk
      (liftM ((spec + (Request →ₒ Reply)).query (.inr request))) = (do
        AddWriterT.addTell (policy (.signingAttempt request))
        let reply ← costed policy .signer (view.sign pk sk request)
        return (reply, [⟨request, reply⟩])) := by
  rw [countedPhase, countedPhaseUsing, simulateQ_spec_query]
  exact countedSigningOracle_run policy view pk sk request

private theorem forgetCostWithLog_handler [AddMonoid C]
    (policy : Event spec Request → C)
    (view : SignatureAlg.SigningView (OracleComp spec) Request PK SK Sig Reply)
    (pk : PK) (sk : SK) :
    (fun input => forgetCostWithLog (countedHandler policy view pk sk input)) =
      spec.passthrough + view.signingOracle pk sk := by
  funext input
  cases input with
  | inl input =>
    ext
    simp [countedHandler, countedHandlerUsing, forgetCostWithLog, forgetCost,
      QueryImpl.withAddCost_apply, WriterT.run_bind, Functor.map_map]
  | inr request =>
    ext
    simp [countedHandler, countedHandlerUsing, countedSigningOracleUsing, forgetCostWithLog,
      QueryImpl.withLogging_apply, MonadHom.mmap_map, forgetCost_addTell,
      forgetCost_costed, signingOracle, Functor.map_map]

/-- Dropping the cost of `countedPhase` gives the logged run of `body` with
`view.runWithSigningOracle`, with the same output and reply log. -/
theorem countedPhase_erases [AddMonoid C] (policy : Event spec Request → C)
    (view : SignatureAlg.SigningView (OracleComp spec) Request PK SK Sig Reply)
    (pk : PK) (sk : SK) {α : Type} (body : OracleComp (spec + (Request →ₒ Reply)) α) :
    Prod.fst <$> (countedPhase policy view pk sk body).runAdd =
      view.runWithSigningOracle pk sk body := by
  rw [AddWriterT.fst_map_runAdd]
  change forgetCost (countedPhase policy view pk sk body) = _
  have h := PFunctor.FreeM.liftM_natural (countedHandler policy view pk sk)
    (forgetCostWithLog (spec := spec) (Request := Request) (Reply := Reply) (C := C)) body
  have natural : forgetCostWithLog (simulateQ (countedHandler policy view pk sk) body) =
      simulateQ ⟨fun input => forgetCostWithLog (countedHandler policy view pk sk input)⟩ body := h
  change (forgetCostWithLog (simulateQ (countedHandler policy view pk sk) body)).run = _
  rw [natural, forgetCostWithLog_handler]
  rfl

/-- The result of the counted experiment: the `Outcome` (candidate, reply log and verification
result) and the total cost. -/
structure Observation (Request Sig Reply C : Type) extends Outcome Request Sig Reply where
  /-- The total cost charged by the policy, added in execution order. -/
  cost : C

/-- The `Outcome` of an observation, without the cost. -/
@[expose] def erase (observation : Observation Request Sig Reply C) : Outcome Request Sig Reply :=
  observation.toOutcome

/-- The counted experiment after key generation: run the adversary with `countedPhase`, then
verify its candidate with each query charged in phase `.verification`. Both parts add to one
cost. -/
@[expose] def countedAfterKeygen [AddMonoid C] (policy : Event spec Request → C)
    (view : SignatureAlg.SigningView (OracleComp spec) Request PK SK Sig Reply)
    (pk : PK) (sk : SK)
    (adv : PK → OracleComp (spec + (Request →ₒ Reply)) (Request × Sig)) :
    CostM spec C (Outcome Request Sig Reply) := do
  let (forgery, rawLog) ← countedPhase policy view pk sk (adv pk)
  let verified ← costed policy .verification (view.verify pk forgery.1 forgery.2)
  return ⟨forgery, rawLog, verified⟩

/-- The experiment of `view` against `adv` with costs. It samples `(pk, sk)` with `view.keygen`,
charging its queries in phase `.keygen`, runs `adv pk` with `countedHandler`, and verifies the
candidate, charging in phase `.verification`. It returns the candidate, the reply log, the
verification result and the total cost of all phases. It returns no win bit. -/
@[expose] def countedExperiment [AddMonoid C] (policy : Event spec Request → C)
    (view : SignatureAlg.SigningView (OracleComp spec) Request PK SK Sig Reply)
    (adv : PK → OracleComp (spec + (Request →ₒ Reply)) (Request × Sig)) :
    OracleComp spec (Observation Request Sig Reply C) :=
  (fun result => { toOutcome := result.1, cost := result.2 }) <$> (do
    let (pk, sk) ← costed policy .keygen view.keygen
    countedAfterKeygen policy view pk sk adv).runAdd

/-- Dropping the cost of the counted experiment gives the plain experiment `view.experiment adv`,
for every policy and adversary, with no bound on the queries. -/
theorem countedExperiment_erases [AddMonoid C] (policy : Event spec Request → C)
    (view : SignatureAlg.SigningView (OracleComp spec) Request PK SK Sig Reply)
    (adv : PK → OracleComp (spec + (Request →ₒ Reply)) (Request × Sig)) :
    erase <$> countedExperiment policy view adv = view.experiment adv := by
  simp only [countedExperiment, countedAfterKeygen, erase, AddWriterT.runAdd, Functor.map_map]
  change forgetCost (do
    let keys ← costed policy .keygen view.keygen
    let phase ← countedPhase policy view keys.1 keys.2 (adv keys.1)
    let verified ← costed policy .verification (view.verify keys.1 phase.1.1 phase.1.2)
    return (⟨phase.1, phase.2, verified⟩ : Outcome Request Sig Reply)) = _
  simp only [MonadHom.mmap_bind, MonadHom.mmap_pure, forgetCost_costed]
  have phaseErase (pk : PK) (sk : SK) :
      forgetCost (countedPhase policy view pk sk (adv pk)) =
        view.runWithSigningOracle pk sk (adv pk) := by
    simpa only [forgetCost, AddWriterT.fst_map_runAdd] using
      countedPhase_erases policy view pk sk (adv pk)
  simp only [phaseErase, experiment]

open scoped Classical in
/-- For an ordinary scheme `alg` and every cost policy, the SUF-CMA win bit (`Wins` for
`ofTotal alg`) of the counted experiment is `SignatureAlg.strongUnforgeableExperiment adv`. -/
theorem ofTotal_countedWinningProgram [AddMonoid C] (policy : Event spec Request → C)
    (alg : SignatureAlg (OracleComp spec) Request PK SK Sig)
    (adv : SignatureAlg.StrongUnforgeableAdversary alg) :
    (fun observation => decide (Wins (ofTotal alg).readback (erase observation))) <$>
      countedExperiment policy (ofTotal alg) adv.main =
        SignatureAlg.strongUnforgeableExperiment adv := by
  calc
    _ = (fun outcome => decide (Wins (ofTotal alg).readback outcome)) <$>
        (erase <$> countedExperiment policy (ofTotal alg) adv.main) := by
      rw [Functor.map_map]
    _ = _ := by
      rw [countedExperiment_erases]
      exact ofTotal_winningProgram alg adv

/-- Under any stateful handler of the ambient oracles and from any initial state, dropping the
cost of the counted experiment gives the run of the plain experiment, with the same final
state. -/
theorem countedExperiment_erases_run [AddMonoid C]
    (policy : Event spec Request → C)
    (view : SignatureAlg.SigningView (OracleComp spec) Request PK SK Sig Reply)
    (adv : PK → OracleComp (spec + (Request →ₒ Reply)) (Request × Sig))
    {m : Type → Type v} [Monad m] [LawfulMonad m] {Cache : Type}
    (handler : QueryImpl spec (StateT Cache m)) (initial : Cache) :
    Prod.map erase id <$> (simulateQ handler (countedExperiment policy view adv)).run initial =
      (simulateQ handler (view.experiment adv)).run initial := by
  change (fun pair => (erase pair.1, pair.2)) <$>
    (simulateQ handler (countedExperiment policy view adv)).run initial = _
  have equality := congrArg (fun program => (simulateQ handler program).run initial)
    (countedExperiment_erases policy view adv)
  simpa only [simulateQ_map, StateT.run_map] using equality

/-- Two cost policies give the same experiment once the cost is dropped: the candidate, reply log
and verification result do not depend on the policy. -/
theorem countedExperiment_policy_erasure [AddMonoid C] {D : Type} [AddMonoid D]
    (left : Event spec Request → C) (right : Event spec Request → D)
    (view : SignatureAlg.SigningView (OracleComp spec) Request PK SK Sig Reply)
    (adv : PK → OracleComp (spec + (Request →ₒ Reply)) (Request × Sig)) :
    erase <$> countedExperiment left view adv = erase <$> countedExperiment right view adv :=
  (countedExperiment_erases left view adv).trans (countedExperiment_erases right view adv).symm

/-- `countedExperiment_erases_run` followed by any continuation that reads the outcome and the
final state. -/
theorem countedExperiment_erases_run_bind [AddMonoid C]
    (policy : Event spec Request → C)
    (view : SignatureAlg.SigningView (OracleComp spec) Request PK SK Sig Reply)
    (adv : PK → OracleComp (spec + (Request →ₒ Reply)) (Request × Sig))
    {m : Type → Type v} [Monad m] [LawfulMonad m] {Cache β : Type}
    (handler : QueryImpl spec (StateT Cache m)) (initial : Cache)
    (continuation : Outcome Request Sig Reply × Cache → m β) :
    ((simulateQ handler (countedExperiment policy view adv)).run initial >>=
      fun result => continuation (erase result.1, result.2)) =
        ((simulateQ handler (view.experiment adv)).run initial >>= continuation) := by
  have stateEquality := countedExperiment_erases_run policy view adv handler initial
  change ((fun result => (erase result.1, result.2)) <$>
    (simulateQ handler (countedExperiment policy view adv)).run initial) = _ at stateEquality
  have equality := congrArg (fun result => result >>= continuation) stateEquality
  simpa only [bind_map_left] using equality

end SignatureAlg.SigningView

/-! ## The experiment with explicit event queries -/

namespace SignatureAlg.SigningView.Events

/-- The ambient oracles `spec` together with an event oracle, whose queries carry an `Event` and
return `PUnit`. -/
abbrev Spec {ι : Type} (spec : OracleSpec.{0, 0} ι) (Request : Type) :
    OracleSpec.{0, 0} (ι ⊕ Event spec Request) :=
  spec + (Event spec Request →ₒ PUnit)

/-- Query the event oracle with `event`. -/
@[expose] def emit {ι : Type} (spec : OracleSpec.{0, 0} ι) (Request : Type)
    (event : Event spec Request) : OracleComp (Spec spec Request) PUnit :=
  liftM ((Spec spec Request).query (.inr event))

/-- Before each ambient query `input`, emit the event `.ambient phase input`, then make the
query. -/
@[expose] def phaseImpl {ι : Type} (spec : OracleSpec.{0, 0} ι) (Request : Type)
    (phase : Phase) : QueryImpl spec (OracleComp (Spec spec Request)) :=
  QueryImpl.preInsert
    ⟨fun input => (liftM ((Spec spec Request).query (.inl input)) :
      OracleComp (Spec spec Request) (spec.Range input))⟩
    (fun input => emit spec Request (.ambient phase input))

/-- The view over `Events.Spec`: key generation, signing and verification emit
`.ambient phase input` before each of their queries, with phase `.keygen`, `.signer` or
`.verification`, and signing first emits `.signingAttempt request`. -/
@[expose] def viewWithEvents {ι Request PK SK Sig Reply : Type} {spec : OracleSpec.{0, 0} ι}
    (view : SignatureAlg.SigningView (OracleComp spec) Request PK SK Sig Reply) :
    SignatureAlg.SigningView (OracleComp (Spec spec Request)) Request PK SK Sig Reply where
  keygen := simulateQ (phaseImpl spec Request .keygen) view.keygen
  sign pk sk request := do
    emit spec Request (.signingAttempt request)
    simulateQ (phaseImpl spec Request .signer) (view.sign pk sk request)
  verify pk request sig :=
    simulateQ (phaseImpl spec Request .verification) (view.verify pk request sig)
  readback := view.readback

/-- The adversary over `Events.Spec`: it emits `.ambient .adversary input` before each of its
ambient queries and forwards its signing queries unchanged. -/
@[expose] def mainWithEvents {ι Request PK Sig Reply : Type} {spec : OracleSpec.{0, 0} ι}
    (adv : PK → OracleComp (spec + (Request →ₒ Reply)) (Request × Sig)) :
    PK → OracleComp (Spec spec Request + (Request →ₒ Reply)) (Request × Sig) :=
  fun pk => simulateQ
    (QueryImpl.add (spec₁ := spec) (spec₂ := Request →ₒ Reply)
      ⟨fun input => simulateQ
        ⟨fun native => liftM ((Spec spec Request + (Request →ₒ Reply)).query (.inl native))⟩
        (phaseImpl spec Request .adversary input)⟩
      ⟨fun request => liftM ((Spec spec Request + (Request →ₒ Reply)).query (.inr request))⟩)
    (adv pk)

/-- The experiment of `viewWithEvents view` against `mainWithEvents main`: the plain experiment
with an event query before each step that a cost policy charges. It returns the key pair and the
`Outcome`. -/
@[expose] def fullExperiment
    {ι Request PK SK Sig Reply : Type} {spec : OracleSpec.{0, 0} ι}
    (view : SignatureAlg.SigningView (OracleComp spec) Request PK SK Sig Reply)
    (main : PK → OracleComp (spec + (Request →ₒ Reply)) (Request × Sig)) :
    OracleComp (Spec spec Request) ((PK × SK) × Outcome Request Sig Reply) := do
  let marked := viewWithEvents view
  let keys ← marked.keygen
  let (forgery, rawLog) ← marked.runWithSigningOracle keys.1 keys.2 (mainWithEvents main keys.1)
  let verified ← marked.verify keys.1 forgery.1 forgery.2
  return (keys, ⟨forgery, rawLog, verified⟩)

/-- Suppose the key generation of `left` samples a seed with `seedPrefix`, runs the key
generation of `right seed` and rebuilds the secret key with `rebuild`, and the two views sign
alike on the generated keys and verify alike. Then `fullExperiment left main` is the seed
sampling followed by `fullExperiment (right seed) main`, with the secret key rebuilt. -/
theorem fullExperiment_keyPrefix
    {ι Request PK SKLeft SKRight Sig Reply Seed : Type}
    {spec : OracleSpec.{0, 0} ι}
    (left : SigningView (OracleComp spec) Request PK SKLeft Sig Reply)
    (right : Seed → SigningView (OracleComp spec) Request PK SKRight Sig Reply)
    (seedPrefix : OracleComp spec Seed)
    (rebuild : Seed → PK → SKRight → SKLeft)
    (hkeygen : left.keygen = (do
      let seed ← seedPrefix
      let keys ← (right seed).keygen
      return (keys.1, rebuild seed keys.1 keys.2)))
    (hsign : ∀ seed, ∀ keys ∈ support (right seed).keygen, ∀ request,
      left.sign keys.1 (rebuild seed keys.1 keys.2) request =
        (right seed).sign keys.1 keys.2 request)
    (hverify : ∀ seed pk request signature,
      left.verify pk request signature = (right seed).verify pk request signature)
    (main : PK → OracleComp (spec + (Request →ₒ Reply)) (Request × Sig)) :
    fullExperiment left main = (do
      let seed ← simulateQ (phaseImpl spec Request .keygen) seedPrefix
      (fun result =>
        ((result.1.1, rebuild seed result.1.1 result.1.2), result.2)) <$>
          fullExperiment (right seed) main) := by
  unfold fullExperiment
  change (simulateQ (phaseImpl spec Request .keygen) left.keygen >>= _) = _
  rw [hkeygen]
  simp only [simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind, map_bind, map_pure]
  apply OracleComp.bind_congr_of_forall_mem_support
  intro seed _member
  apply OracleComp.bind_congr_of_forall_mem_support
  intro keys member
  have originalMember : keys ∈ support (right seed).keygen :=
    support_simulateQ_subset (phaseImpl spec Request .keygen) (right seed).keygen member
  have signEq : (viewWithEvents left).sign keys.1 (rebuild seed keys.1 keys.2) =
      (viewWithEvents (right seed)).sign keys.1 keys.2 := by
    funext request
    simp only [viewWithEvents, hsign seed keys originalMember request]
  simp only [SigningView.runWithSigningOracle, SigningView.signingOracle, signEq]
  simp only [viewWithEvents, hverify seed]

/-- Two views with the same key generation and verification, whose signers agree on every key
pair that key generation can output, have the same `fullExperiment`. -/
theorem fullExperiment_congr_generated
    {ι Request PK SK Sig Reply : Type} {spec : OracleSpec.{0, 0} ι}
    (left right : SignatureAlg.SigningView (OracleComp spec) Request PK SK Sig Reply)
    (hkeygen : left.keygen = right.keygen)
    (hverify : ∀ pk request sig, left.verify pk request sig = right.verify pk request sig)
    (hsign : ∀ keys ∈ support left.keygen, ∀ request,
      left.sign keys.1 keys.2 request = right.sign keys.1 keys.2 request)
    (main : PK → OracleComp (spec + (Request →ₒ Reply)) (Request × Sig)) :
    fullExperiment left main = fullExperiment right main := by
  unfold fullExperiment
  change (simulateQ (phaseImpl spec Request .keygen) left.keygen >>= _) =
    (simulateQ (phaseImpl spec Request .keygen) right.keygen >>= _)
  rw [← hkeygen]
  apply OracleComp.bind_congr_of_forall_mem_support
  intro keys member
  have originalMember : keys ∈ support left.keygen :=
    support_simulateQ_subset (phaseImpl spec Request .keygen) left.keygen member
  have signEq : (viewWithEvents left).sign keys.1 keys.2 =
      (viewWithEvents right).sign keys.1 keys.2 := by
    funext request
    simp only [viewWithEvents, hsign keys originalMember request]
  simp only [SigningView.runWithSigningOracle, SigningView.signingOracle, signEq]
  simp only [viewWithEvents, hverify]

/-- Answer the ambient queries with `handler`, and each event query with `PUnit.unit`. -/
@[expose, simps -isSimp] def handlerWithEvents {ι Request : Type} {spec : OracleSpec.{0, 0} ι}
    {m : Type → Type v} [Monad m] (handler : QueryImpl spec m) :
    QueryImpl (Spec spec Request) m where
  toFun input := match input with
    | .inl native => handler native
    | .inr _ => pure ⟨⟩

/-- Forward the ambient queries unchanged, and charge each event query `policy event`. Running
`fullExperiment` with it gives the counted experiment (`Events.simulateQ_fullKeys`). -/
@[expose, simps -isSimp]
def costImpl {ι Request C : Type} [AddMonoid C] {spec : OracleSpec.{0, 0} ι}
    (policy : Event spec Request → C) : QueryImpl (Spec spec Request) (CostM spec C) where
  toFun input := match input with
    | .inl native => liftM (liftM (spec.query native) : OracleComp spec (spec.Range native))
    | .inr event => do
      AddWriterT.addTell (policy event)
      pure ⟨⟩

private theorem simulateQ_phaseImpl {ι Request α C : Type} [AddMonoid C]
    {spec : OracleSpec.{0, 0} ι}
    (policy : Event spec Request → C) (phase : Phase) (body : OracleComp spec α) :
    simulateQ (costImpl policy) (simulateQ (phaseImpl spec Request phase) body) =
      costed policy phase body := by
  unfold costed
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro input
  simp [phaseImpl, emit, costImpl, QueryImpl.withAddCost_apply, monad_norm]

private theorem simulateQ_client {ι Request PK SK Sig Reply C : Type} [AddMonoid C]
    {spec : OracleSpec.{0, 0} ι} (policy : Event spec Request → C)
    (view : SignatureAlg.SigningView (OracleComp spec) Request PK SK Sig Reply)
    (pk : PK) (sk : SK)
    (adv : PK → OracleComp (spec + (Request →ₒ Reply)) (Request × Sig)) :
    simulateQ (costImpl policy)
      ((viewWithEvents view).runWithSigningOracle pk sk (mainWithEvents adv pk)) =
      countedPhase policy view pk sk (adv pk) := by
  have source := simulateQ_runWithSigningOracle_mapClient (phaseImpl spec Request .adversary)
    (costImpl policy) (viewWithEvents view) pk sk (adv pk)
  apply source.trans
  congr 2
  ext input : 1
  cases input with
  | inl native =>
    have interpreted := simulateQ_phaseImpl policy .adversary (liftM (spec.query native))
    simp only [simulateQ_spec_query] at interpreted
    simp [QueryImpl.add, countedHandlerUsing, 
      interpreted, costed, QueryImpl.withAddCost_apply]
  | inr request =>
    have charge : simulateQ (costImpl policy) (emit spec Request (.signingAttempt request)) =
        AddWriterT.addTell (policy (.signingAttempt request)) := by
      simp [emit, costImpl, AddWriterT.addTell]
    simp [QueryImpl.add, countedHandlerUsing, countedSigningOracleUsing,
      viewWithEvents, simulateQ_bind, charge, simulateQ_phaseImpl, seqRight_eq_bind]

/-- Running `fullExperiment view adv` with `costImpl policy` gives the counted experiment
together with the key pair: key generation charged in phase `.keygen`, then
`countedAfterKeygen`. -/
theorem simulateQ_fullKeys
    {ι Request PK SK Sig Reply C : Type} {spec : OracleSpec.{0, 0} ι} [AddMonoid C]
    (view : SignatureAlg.SigningView (OracleComp spec) Request PK SK Sig Reply)
    (adv : PK → OracleComp (spec + (Request →ₒ Reply)) (Request × Sig))
    (policy : Event spec Request → C) :
    simulateQ (costImpl policy) (fullExperiment view adv) =
      (do
        let keys ← costed policy .keygen view.keygen
        let outcome ← countedAfterKeygen policy view keys.1 keys.2 adv
        return (keys, outcome)) := by
  unfold fullExperiment
  simp only [simulateQ_bind, simulateQ_pure]
  change (do
    let keys ← simulateQ (costImpl policy)
      (simulateQ (phaseImpl spec Request .keygen) view.keygen)
    let phase ← simulateQ (costImpl policy)
      ((viewWithEvents view).runWithSigningOracle keys.1 keys.2 (mainWithEvents adv keys.1))
    let verified ← simulateQ (costImpl policy)
      (simulateQ (phaseImpl spec Request .verification) (view.verify keys.1 phase.1.1 phase.1.2))
    return (keys, (⟨phase.1, phase.2, verified⟩ : Outcome Request Sig Reply))) = _
  simp_rw [simulateQ_phaseImpl, simulateQ_client]
  simp only [countedAfterKeygen, bind_assoc, pure_bind]

/-- Running `fullExperiment view adv` with `runObs`, which answers the ambient queries with
`handler` and records the policy cost of each event query as an observation, gives the key pair,
outcome, total cost and final state of the counted experiment run with `handler`. The cost of the
counted experiment is thus the observation trace of the event queries. -/
theorem runObs_fullKeys_eq_counted
    {ι Request PK SK Sig Reply Cache C : Type} {spec : OracleSpec.{0, 0} ι}
    [AddMonoid C]
    (view : SignatureAlg.SigningView (OracleComp spec) Request PK SK Sig Reply)
    (adv : PK → OracleComp (spec + (Request →ₒ Reply)) (Request × Sig))
    (policy : Event spec Request → C)
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    (handler : QueryImpl spec (StateT Cache m)) (initial : Cache) :
    let marked := fullExperiment view adv
    let counted : CostM spec C ((PK × SK) × Outcome Request Sig Reply) := do
      let keys ← costed policy .keygen view.keygen
      let outcome ← countedAfterKeygen policy view keys.1 keys.2 adv
      return (keys, outcome)
    (fun result => ((result.1.1, Multiplicative.toAdd result.1.2), result.2)) <$>
      (runObs handler (fun event => Multiplicative.ofAdd (policy event)) marked).run initial =
      (simulateQ handler counted.runAdd).run initial := by
  intro marked counted
  have hfree : simulateQ (costImpl policy) marked = counted :=
    simulateQ_fullKeys view adv policy
  let morph : CostM spec C →ᵐ AddWriterT C (StateT Cache m) := {
    toFun := fun {_α} body => WriterT.mk (simulateQ handler body.run)
    toFun_pure' := fun _ => by
      apply WriterT.ext
      simp
    toFun_bind' := fun body next => by
      apply WriterT.ext
      simp only [WriterT.run_mk, WriterT.run_bind, simulateQ_bind, simulateQ_map] }
  have hhandlers : (fun input => morph (costImpl policy input)) =
      (eraseObsImpl handler).withCost
        (obsCostFn (fun event => Multiplicative.ofAdd (policy event))) := by
    ext input : 1
    apply WriterT.ext
    cases input <;>
      simp [morph, costImpl, QueryImpl.withCost, eraseObsImpl, obsCostFn,
        AddWriterT.addTell, monad_norm]
  have natural := PFunctor.FreeM.liftM_natural (costImpl policy) morph marked
  change morph (simulateQ (costImpl policy) marked) =
    simulateQ ⟨fun input => morph (costImpl policy input)⟩ marked at natural
  rw [hfree, hhandlers] at natural
  have hrun := congrArg (fun body => body.run.run initial) natural.symm
  change (runObs handler (fun event => Multiplicative.ofAdd (policy event)) marked).run initial =
    (simulateQ handler counted.run).run initial at hrun
  rw [hrun, AddWriterT.runAdd, simulateQ_map, StateT.run_map]
  rfl

end SignatureAlg.SigningView.Events
