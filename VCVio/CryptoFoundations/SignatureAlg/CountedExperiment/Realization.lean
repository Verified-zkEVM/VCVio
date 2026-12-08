/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module
public import VCVio.CryptoFoundations.SignatureAlg.CountedExperiment
public import VCVio.OracleComp.SimSemantics.QueryImpl.Compose
import VCVio.OracleComp.QueryTracking.WriterCost.Fusion
import ToMathlib.Control.WriterT.Map

/-!
# Realizing the oracles of a counted experiment by programs

A handler `impl : QueryImpl S (OracleComp T)` realizes the source oracles `S` by programs over
the target oracles `T`. This file shows that applying `impl` to the counted experiment of a source
view gives the counted experiment of a target view, with the same candidate, signing replies,
verification result and cost. The hypotheses are:

* the target view's key generation, signing and verification are those of the source view run
  through `impl`, with the secret key changed by a map `keyMap` and the public key unchanged;
* for every phase, the target policy charges the realization `impl q` of a source query `q`
  exactly what the source policy charges `q`, on every run;
* the two policies charge each signing attempt alike.

The adversary's ambient queries are run through `impl`, and its signing queries are forwarded
unchanged. The statements are about the raw reply log and make no assumption on `readback` or on
the win condition.

## Main statements

* `SignatureAlg.SigningView.costed_simulateQ`: the cost of one phase is preserved by `impl`.
* `SignatureAlg.SigningView.countedExperiment_realize`: applying `impl` to the counted source
  experiment gives the counted target experiment.
* `SignatureAlg.SigningView.countedExperiment_realize_injected`: the same for a target adversary
  run in the source experiment through a right inverse of `impl`.
-/

public section

universe idx idx'

namespace SignatureAlg.SigningView

open OracleComp OracleSpec

variable {ι : Type idx} {κ : Type idx'} {Request PK SKs SKt Sig Reply C : Type}
  {S : OracleSpec.{idx, 0} ι} {T : OracleSpec.{idx', 0} κ} [AddMonoid C]

private abbrev mapCost (impl : QueryImpl S (OracleComp T)) : CostM S C →ᵐ CostM T C :=
  WriterT.mapHom (ω := Multiplicative C) (simulateQ' impl)

private theorem mapCost_runAdd (impl : QueryImpl S (OracleComp T)) {α : Type}
    (body : CostM S C α) :
    (mapCost impl body).runAdd = simulateQ impl body.runAdd := by
  simp only [mapCost, AddWriterT.runAdd, WriterT.run_mapHom, simulateQ_map]

private theorem mapCost_addTell (impl : QueryImpl S (OracleComp T)) (amount : C) :
    mapCost impl (AddWriterT.addTell amount) = AddWriterT.addTell amount := by
  apply WriterT.ext
  simp only [mapCost, WriterT.run_mapHom, AddWriterT.run_addTell, simulateQ_pure]

private theorem mapCost_lift (impl : QueryImpl S (OracleComp T)) {α : Type}
    (body : OracleComp S α) :
    mapCost impl (liftM body : CostM S C α) = liftM (simulateQ impl body) := by
  apply WriterT.ext
  simp only [mapCost, WriterT.run_mapHom, WriterT.run_monadLift, simulateQ_map]

private theorem mapCost_query (impl : QueryImpl S (OracleComp T))
    (cs : Event S Request → C) (phase : Phase) (q : S.Domain) :
    mapCost impl (((QueryImpl.id' S).withAddCost (fun t => cs (.ambient phase t))) q) = (do
      AddWriterT.addTell (cs (.ambient phase q))
      liftM (impl q)) := by
  simp only [QueryImpl.withAddCost_apply, MonadHom.mmap_bind, mapCost_addTell,
    mapCost_lift, QueryImpl.id'_apply, simulateQ_spec_query]

private theorem mapCost_costed_phase (impl : QueryImpl S (OracleComp T))
    (cs : Event S Request → C) (ct : Event T Request → C) (phase : Phase)
    (compatible : ∀ q, costed ct phase (impl q) = (do
      AddWriterT.addTell (cs (.ambient phase q)); liftM (impl q)))
    {α : Type} (body : OracleComp S α) :
    mapCost impl (costed cs phase body) = costed ct phase (simulateQ impl body) := by
  refine QueryImpl.mapHom_simulateQ_withAddCost_of_compose impl
    (fun q => cs (.ambient phase q)) (fun q => ct (.ambient phase q)) ?_ body
  ext q : 1
  rw [QueryImpl.withAddCost_apply]
  exact compatible q

private theorem mapCost_costed (impl : QueryImpl S (OracleComp T))
    (cs : Event S Request → C) (ct : Event T Request → C)
    (compatible : ∀ phase q, costed ct phase (impl q) = (do
      AddWriterT.addTell (cs (.ambient phase q)); liftM (impl q)))
    (phase : Phase) {α : Type} (body : OracleComp S α) :
    mapCost impl (costed cs phase body) = costed ct phase (simulateQ impl body) :=
  mapCost_costed_phase impl cs ct phase (compatible phase) body

/-- Exact query-cost compatibility extends to each complete phase component.

The hypothesis says that the realization of each query, charged at the target, costs what the
query is charged at the source: it is the handler equation
`(QueryImpl.id' T).withAddCost ct ∘ₛ impl = impl.withAddCost cs` at the given phase
(`QueryImpl.mapHom_simulateQ_withAddCost_of_compose`). Every run of a query's realization must
therefore cost the same amount.
The cost monoid need not be commutative.
The interpretation may expand a source query into several target queries.
-/
theorem costed_simulateQ (impl : QueryImpl S (OracleComp T))
    (cs : Event S Request → C) (ct : Event T Request → C) (phase : Phase)
    (compatible : ∀ q, costed ct phase (impl q) = (do
      AddWriterT.addTell (cs (.ambient phase q)); liftM (impl q)))
    {α : Type} (body : OracleComp S α) :
    simulateQ impl (costed cs phase body).runAdd =
      (costed ct phase (simulateQ impl body)).runAdd := by
  rw [← mapCost_runAdd, mapCost_costed_phase impl cs ct phase compatible]

/-- The base map `mapCost` under the chronological log writer. -/
private abbrev mapLog (impl : QueryImpl S (OracleComp T)) :
    LoggedCostM S Request Reply C →ᵐ LoggedCostM T Request Reply C :=
  WriterT.mapBaseAppendHom (mapCost impl)

private theorem mapLog_signing (impl : QueryImpl S (OracleComp T))
    (cs : Event S Request → C) (ct : Event T Request → C)
    (source : SigningView (OracleComp S) Request PK SKs Sig Reply)
    (target : SigningView (OracleComp T) Request PK SKt Sig Reply) (keyMap : SKs → SKt)
    (compatible : ∀ phase q, costed ct phase (impl q) = (do
      AddWriterT.addTell (cs (.ambient phase q)); liftM (impl q)))
    (attempt : ∀ request, cs (.signingAttempt request) = ct (.signingAttempt request))
    (sign : ∀ pk sk request, simulateQ impl (source.sign pk sk request) =
      target.sign pk (keyMap sk) request) (pk : PK) (sk : SKs) (request : Request) :
    mapLog impl (countedSigningOracle cs source pk sk request) =
      countedSigningOracle ct target pk (keyMap sk) request := by
  apply WriterT.ext
  change mapCost impl (countedSigningOracle cs source pk sk request).run = _
  rw [countedSigningOracle_run, countedSigningOracle_run]
  simp only [MonadHom.mmap_bind, mapCost_addTell, mapCost_costed impl cs ct compatible,
    sign, MonadHom.mmap_pure, attempt]

private theorem mapLog_handler (impl : QueryImpl S (OracleComp T))
    (cs : Event S Request → C) (ct : Event T Request → C)
    (source : SigningView (OracleComp S) Request PK SKs Sig Reply)
    (target : SigningView (OracleComp T) Request PK SKt Sig Reply) (keyMap : SKs → SKt)
    (compatible : ∀ phase q, costed ct phase (impl q) = (do
      AddWriterT.addTell (cs (.ambient phase q)); liftM (impl q)))
    (attempt : ∀ request, cs (.signingAttempt request) = ct (.signingAttempt request))
    (sign : ∀ pk sk request, simulateQ impl (source.sign pk sk request) =
      target.sign pk (keyMap sk) request) (pk : PK) (sk : SKs)
    (input : (S + (Request →ₒ Reply)).Domain) :
    mapLog impl (countedHandler cs source pk sk input) =
      ((countedHandler ct target pk (keyMap sk)) ∘ₛ
        impl.addLift (QueryImpl.id' (Request →ₒ Reply))) input := by
  cases input with
  | inl q =>
    apply WriterT.ext
    change (mapLog impl (liftM (((QueryImpl.id' S).withAddCost
      (fun input => cs (.ambient .adversary input))) q))).run = _
    simp only [mapLog, WriterT.run_mapBaseAppendHom, WriterT.run_monadLift', MonadHom.mmap_map]
    change (fun x => (x, ∅)) <$> mapCost impl
      (((QueryImpl.id' S).withAddCost (fun t => cs (.ambient .adversary t))) q) = _
    rw [mapCost_query, ← compatible]
    simp only [QueryImpl.apply_compose, QueryImpl.addLift_def, QueryImpl.add_apply_inl,
      QueryImpl.liftTarget_apply, countedHandler, countedHandlerUsing,
      QueryImpl.simulateQ_add_liftM_left,
      writerT_run_simulateQ_liftTarget]
    rfl
  | inr request =>
    simp only [countedHandler, countedHandlerUsing, QueryImpl.add_apply_inr,
      QueryImpl.apply_compose,
      QueryImpl.addLift_def, QueryImpl.liftTarget_apply, QueryImpl.id'_apply,
      QueryImpl.simulateQ_add_liftM_right, simulateQ_spec_query]
    exact mapLog_signing impl cs ct source target keyMap compatible attempt sign pk sk request

private theorem mapCost_phase (impl : QueryImpl S (OracleComp T))
    (cs : Event S Request → C) (ct : Event T Request → C)
    (source : SigningView (OracleComp S) Request PK SKs Sig Reply)
    (target : SigningView (OracleComp T) Request PK SKt Sig Reply) (keyMap : SKs → SKt)
    (compatible : ∀ phase q, costed ct phase (impl q) = (do
      AddWriterT.addTell (cs (.ambient phase q)); liftM (impl q)))
    (attempt : ∀ request, cs (.signingAttempt request) = ct (.signingAttempt request))
    (sign : ∀ pk sk request, simulateQ impl (source.sign pk sk request) =
      target.sign pk (keyMap sk) request) (pk : PK) (sk : SKs)
    {α : Type} (body : OracleComp (S + (Request →ₒ Reply)) α) :
    mapCost impl (countedPhase cs source pk sk body) =
      countedPhase ct target pk (keyMap sk)
        (simulateQ (impl.addLift (QueryImpl.id' (Request →ₒ Reply))) body) := by
  have natural : mapLog impl (simulateQ (countedHandler cs source pk sk) body) =
      simulateQ (countedHandler ct target pk (keyMap sk))
        (simulateQ (impl.addLift (QueryImpl.id' (Request →ₒ Reply))) body) := by
    calc
      _ = simulateQ ⟨fun q => mapLog impl (countedHandler cs source pk sk q)⟩ body :=
        PFunctor.FreeM.liftM_natural _ (mapLog impl) body
      _ = simulateQ ((countedHandler ct target pk (keyMap sk)) ∘ₛ
            impl.addLift (QueryImpl.id' (Request →ₒ Reply))) body := by
        congr 1
        ext q : 1
        exact mapLog_handler impl cs ct source target keyMap compatible attempt sign pk sk q
      _ = _ := QueryImpl.simulateQ_compose _ _ body
  exact congrArg (fun result : LoggedCostM T Request Reply C _ => result.run) natural

private theorem costed_map (policy : Event T Request → C) (phase : Phase)
    {α β : Type} (body : OracleComp T α) (f : α → β) :
    costed policy phase (f <$> body) = f <$> costed policy phase body := by
  exact simulateQ_map _ body f

/-- The counted experiment before its accumulated cost is read off. -/
private def experimentBody {ι : Type idx} {SK : Type} {spec : OracleSpec.{idx, 0} ι}
    (policy : Event spec Request → C)
    (view : SigningView (OracleComp spec) Request PK SK Sig Reply)
    (A : PK → OracleComp (spec + (Request →ₒ Reply)) (Request × Sig)) :
    CostM spec C (Outcome Request Sig Reply) := do
  let (pk, sk) ← costed policy .keygen view.keygen
  let (forgery, rawLog) ← countedPhase policy view pk sk (A pk)
  let verified ← costed policy .verification (view.verify pk forgery.1 forgery.2)
  return ⟨forgery, rawLog, verified⟩

/-- Applying `impl` to the counted experiment of `source` against the source adversary `AS` gives
the counted experiment of `target` against `AS` with its ambient queries run through `impl` and
its signing queries unchanged.

The equality keeps every signing reply and the cost of every phase, in order. Only the secret
key changes, by `keyMap`. It needs no assumption on `readback` or on the win condition.
-/
theorem countedExperiment_realize (impl : QueryImpl S (OracleComp T))
    (cs : Event S Request → C) (ct : Event T Request → C)
    (source : SigningView (OracleComp S) Request PK SKs Sig Reply)
    (target : SigningView (OracleComp T) Request PK SKt Sig Reply) (keyMap : SKs → SKt)
    (compatible : ∀ phase q, costed ct phase (impl q) = (do
      AddWriterT.addTell (cs (.ambient phase q)); liftM (impl q)))
    (attempt : ∀ request, cs (.signingAttempt request) = ct (.signingAttempt request))
    (keygen : target.keygen = (fun keys : PK × SKs => (keys.1, keyMap keys.2)) <$>
      simulateQ impl source.keygen)
    (sign : ∀ pk sk request, simulateQ impl (source.sign pk sk request) =
      target.sign pk (keyMap sk) request)
    (verify : ∀ pk request sig, simulateQ impl (source.verify pk request sig) =
      target.verify pk request sig)
    (AS : PK → OracleComp (S + (Request →ₒ Reply)) (Request × Sig)) :
    simulateQ impl (countedExperiment cs source AS) =
      countedExperiment ct target
        (fun pk => simulateQ (impl.addLift (QueryImpl.id' (Request →ₒ Reply))) (AS pk)) := by
  have body : mapCost impl (experimentBody cs source AS) =
      experimentBody ct target
        (fun pk => simulateQ (impl.addLift (QueryImpl.id' (Request →ₒ Reply))) (AS pk)) := by
    unfold experimentBody
    rw [keygen, costed_map]
    simp only [MonadHom.mmap_bind, mapCost_costed impl cs ct compatible, bind_map_left]
    apply congrArg (fun next => costed ct .keygen (simulateQ impl source.keygen) >>= next)
    funext keys
    rcases keys with ⟨pk, sk⟩
    apply congrArg₂
      (fun (action : CostM T C ((Request × Sig) × QueryLog (Request →ₒ Reply)))
        (next : ((Request × Sig) × QueryLog (Request →ₒ Reply)) →
          CostM T C (Outcome Request Sig Reply)) => action >>= next)
    · exact mapCost_phase impl cs ct source target keyMap compatible attempt sign pk sk (AS pk)
    · funext result
      rcases result with ⟨forgery, rawLog⟩
      simp only [verify, MonadHom.mmap_pure]
  change simulateQ impl ((fun result =>
    ({ toOutcome := result.1, cost := result.2 } : Observation Request Sig Reply C)) <$>
      (experimentBody cs source AS).runAdd) = _
  rw [simulateQ_map, ← mapCost_runAdd, body]
  rfl

/-- Run a target adversary `A` in the source experiment through a handler
`inject : QueryImpl T (OracleComp S)` with `impl ∘ₛ inject = QueryImpl.id' T`. Applying `impl` to
that counted source experiment gives the counted target experiment against `A` itself.

The hypothesis `impl ∘ₛ inject = QueryImpl.id' T` is an equation of handlers, and the target
adversary on the right is `A`, not some other adversary.
-/
theorem countedExperiment_realize_injected (impl : QueryImpl S (OracleComp T))
    (inject : QueryImpl T (OracleComp S)) (roundtrip : impl ∘ₛ inject = QueryImpl.id' T)
    (cs : Event S Request → C) (ct : Event T Request → C)
    (source : SigningView (OracleComp S) Request PK SKs Sig Reply)
    (target : SigningView (OracleComp T) Request PK SKt Sig Reply) (keyMap : SKs → SKt)
    (compatible : ∀ phase q, costed ct phase (impl q) = (do
      AddWriterT.addTell (cs (.ambient phase q)); liftM (impl q)))
    (attempt : ∀ request, cs (.signingAttempt request) = ct (.signingAttempt request))
    (keygen : target.keygen = (fun keys : PK × SKs => (keys.1, keyMap keys.2)) <$>
      simulateQ impl source.keygen)
    (sign : ∀ pk sk request, simulateQ impl (source.sign pk sk request) =
      target.sign pk (keyMap sk) request)
    (verify : ∀ pk request sig, simulateQ impl (source.verify pk request sig) =
      target.verify pk request sig)
    (A : PK → OracleComp (T + (Request →ₒ Reply)) (Request × Sig)) :
    simulateQ impl (countedExperiment cs source
      (fun pk => simulateQ (inject.addLift (QueryImpl.id' (Request →ₒ Reply))) (A pk))) =
      countedExperiment ct target A := by
  rw [countedExperiment_realize impl cs ct source target keyMap compatible attempt
    keygen sign verify]
  have front : (impl.addLift (QueryImpl.id' (Request →ₒ Reply))) ∘ₛ
      (inject.addLift (QueryImpl.id' (Request →ₒ Reply))) =
        QueryImpl.id' (T + (Request →ₒ Reply)) := by
    ext (q | request)
    · simp only [QueryImpl.apply_compose, QueryImpl.addLift_def, QueryImpl.add_apply_inl,
        QueryImpl.liftTarget_apply, QueryImpl.simulateQ_add_liftM_left]
      have h : simulateQ impl (inject q) = QueryImpl.id' T q := by
        rw [← QueryImpl.apply_compose, roundtrip]
      rw [simulateQ_liftTarget]
      exact congrArg (fun body : OracleComp T (T.Range q) =>
        (liftM body : OracleComp (T + (Request →ₒ Reply)) (T.Range q))) h
    · simp only [QueryImpl.apply_compose, QueryImpl.addLift_def, QueryImpl.add_apply_inr,
        QueryImpl.liftTarget_apply, QueryImpl.id'_apply,
        QueryImpl.simulateQ_add_liftM_right, simulateQ_spec_query]
      rfl
  simp only [← QueryImpl.simulateQ_compose, front, simulateQ_id']

end SignatureAlg.SigningView
