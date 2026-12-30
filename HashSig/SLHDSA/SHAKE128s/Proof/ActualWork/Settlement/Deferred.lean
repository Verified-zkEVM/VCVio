/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Proof.ActualWork.Transcript.ReplyLog

import HashSig.SLHDSA.SHAKE128s.Bridge.Encodings
import HashSig.SLHDSA.Security.Transport
import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
import VCVio.OracleComp.QueryTracking.RandomOracle.Defer
import VCVio.OracleComp.SimSemantics.StateT.PreservesInv
import VCVio.OracleComp.SimSemantics.StateT.StateProjection
import VCVio.OracleComp.SimSemantics.StateT.StateSeparating
import VCVio.OracleComp.SimSemantics.WriterT.Core
import all HashSig.SLHDSA.SHAKE128s.Bridge.SharedExperiment.Pure
import all HashSig.SLHDSA.Security.CoverageRun
import all HashSig.SLHDSA.Security.NativeCounts
import all HashSig.SLHDSA.Security.NativeRelative
import all HashSig.SLHDSA.Security.SeedCoupling
import all VCVio.CryptoFoundations.SignatureAlg.CountedExperiment
import all VCVio.OracleComp.QueryTracking.RandomOracle.ClassIndexedTape
import all HashSig.SLHDSA.SHAKE128s.Proof.ActualWork.Transcript.RoleInvariant
public import HashSig.SLHDSA.SHAKE128s.Proof.ActualWork.Price.WinningEvent
public import HashSig.SLHDSA.SHAKE128s.Proof.ActualWork.Coupling.Tapes
import all HashSig.SLHDSA.SHAKE128s.Proof.ActualWork.Coupling.KeySampler
import all HashSig.SLHDSA.SHAKE128s.Proof.ActualWork.Work.Counters
import all HashSig.SLHDSA.SHAKE128s.Proof.ActualWork.Coupling.Guarded
import all HashSig.SLHDSA.SHAKE128s.Proof.ActualWork.Transcript.DeferredLaw
import all HashSig.SLHDSA.SHAKE128s.Proof.ActualWork.Transcript.CacheOrigins
import all HashSig.SLHDSA.SHAKE128s.Proof.ActualWork.Transcript.KeyMarginal
import all HashSig.SLHDSA.SHAKE128s.Proof.ActualWork.Settlement.Support

/-!
# Deferred signing log and verification on a nonaborting run

The signing log identifies private cells that remain hidden on a surviving run. If the graph
has no conflict and the public cache misses encoded secret points, the verifier can replay
against the cache before the remaining cells are filled.
-/

public section

section

open OracleComp OracleSpec SignatureAlg
open SLHDSA SLHDSA.Security SLHDSA.SHAKE128s
open SLHDSA.SHAKE128s.Bridge.SharedExperiment
open SLHDSA.SHAKE128s.Bridge.SharedExperiment.Guarded
open MeasureTheory
open SLHDSA.Security.CanonicalGames SLHDSA.DigestTransport
open scoped ENNReal

namespace SLHDSA.SHAKE128s.Bridge.SharedExperiment.Native

/-- The deferred graph behind the raw table router, with event markers answered without
effect. -/
private noncomputable abbrev routedDeferredImpl (s : FIPS205.core.PkSeed) :
    QueryImpl LabCommon (StateT (Raw.QueryCache × CoverageDeferred.D FIPS205.core) ProbComp) :=
  QueryImpl.Stateful.link (routeLab s)
    (eraseObsImpl (Ev := Ev) (slhGraph FIPS205.core s).deferredImpl)

/-- The routed deferred graph on lab and raw queries alone. -/
private noncomputable def ambientDeferredImpl (s : FIPS205.core.PkSeed) :
    QueryImpl A (StateT (Raw.QueryCache × CoverageDeferred.D FIPS205.core) ProbComp) :=
  ⟨fun input => routedDeferredImpl s (.inl input)⟩

@[simp]
private theorem ambientDeferredImpl_apply (s : FIPS205.core.PkSeed) (input : A.Domain) :
    ambientDeferredImpl s input = routedDeferredImpl s (.inl input) := rfl

/-- The inclusion of lab queries among the lab and raw queries. -/
private def liftLab : QueryImpl Lab (OracleComp A) :=
  ⟨fun input => liftM (A.query (.inl input))⟩

@[simp]
private theorem liftLab_apply (input : Lab.Domain) :
    liftLab input = liftM (A.query (.inl input)) := rfl

/-- A nonaborted deferred interpretation is a run of the marked source under the routed
deferred graph, with the same transcript, raw cache and graph state. -/
private theorem mem_support_routedDeferredImpl_of_not_aborted
    (s : FIPS205.core.PkSeed) (adv : Game.Adversary FIPS205.Answer PK)
    (reserve : Bool) (caps : Nat × Nat)
    (fallback : (input : LabCommon.Domain) → LabCommon.Range input)
    (out : (((Guarded.Full × (PUnit × Paid)) × Raw.QueryCache) × Meta) ×
      (LabState FIPS205.core × List (DeriveQuery FIPS205.core ⊕ NodeKey FIPS205.core)))
    (hout : out ∈ support ((simulateQ (slhGraph FIPS205.core s).deferredImpl
      (deferredProgram s adv reserve caps fallback)).run ((∅, ∅), [])))
    (hnotAborted : out.1.1.1.2.2.2 = false) :
    (out.1.1.1.1, (out.1.1.2, out.2)) ∈ support
      ((simulateQ (routedDeferredImpl s) (commonSource true s adv)).run (∅, ((∅, ∅), []))) := by
  classical
  let D := CoverageDeferred.D FIPS205.core
  let graph := (slhGraph FIPS205.core s).deferredImpl
  let native := eraseObsImpl (Ev := Ev) graph
  let observed := native.extendState (aux (spec := Lab) (metadataCost true s))
  let routed := QueryImpl.Stateful.link (routeLab s) observed
  let charge := Sum.elim (fun _ : A.Domain => (0, 0)) (policy reserve s)
  let reshape := fun result :
      (((Guarded.Full × (PUnit × Paid)) × Raw.QueryCache) × Meta) × D =>
    (result.1.1.1.1, ((result.1.1.2, (result.2, result.1.2)), result.1.1.1.2.2))
  have guarded : reshape out ∈ support
      ((simulateQ (QueryImpl.guardQueryBudget caps charge routed fallback)
        (commonSource true s adv)).run ((∅, (((∅, ∅), []), (0, .keygen))),
          ((0, 0), false))) := by
    rw [← deferred_guarded_front_run_eq s adv reserve caps fallback, support_map]
    exact ⟨out, hout, rfl⟩
  have unguarded : ((reshape out).1, (reshape out).2.1) ∈ support
      ((simulateQ routed (commonSource true s adv)).run
        (∅, (((∅, ∅), []), (0, .keygen)))) :=
    mem_support_source_of_guard_not_aborted caps charge routed fallback
      (commonSource true s adv) (∅, (((∅, ∅), []), (0, .keygen)))
      (reshape out) guarded hnotAborted
  rw [← deferred_forget_metadata_run_eq s (commonSource true s adv)
    (∅, (((∅, ∅), []), (0, .keygen))), support_map]
  exact ⟨((reshape out).1, (reshape out).2.1), unguarded, rfl⟩

/-- Forgetting the event markers, the routed deferred graph runs the common source as key
generation, the logged client and verification of its forgery. -/
private theorem simulateQ_routedDeferredImpl_commonSource (s : FIPS205.core.PkSeed)
    (adv : Game.Adversary FIPS205.Answer PK) :
    let view := commonView true s
    let full := do
      let keys ← view.keygen
      let (candidate, replies) ← view.runWithSigningOracle keys.1 keys.2
        (commonMain adv keys.1)
      let verified ← view.verify keys.1 candidate.1 candidate.2
      pure (keys, (⟨candidate, replies, verified⟩ : RawOutcome))
    simulateQ (routedDeferredImpl s) (commonSource true s adv) =
      simulateQ (ambientDeferredImpl s) full := by
  intro view full
  have sourceEvents : routedDeferredImpl s ∘ₛ commonProjection =
      SigningView.Events.handlerWithEvents (Request := Message) (ambientDeferredImpl s) := by
    ext input : 1
    cases input with
    | inl input => simp [commonProjection, QueryImpl.add,
        SigningView.Events.handlerWithEvents]
    | inr event =>
      cases hevent : commonEvent event <;>
        simp [commonProjection, hevent, QueryImpl.add,
          SigningView.Events.handlerWithEvents, StateT.ext_iff,
          routeLab, QueryImpl.Stateful.link_impl_apply_run, eraseObsImpl,
          QueryImpl.Stateful.Frame.linkReshape, QueryImpl.Stateful.Frame.prod,
          PFunctor.Lens.State.fst_put, PFunctor.Lens.State.snd_put]
  rw [commonSource, ← QueryImpl.simulateQ_compose, sourceEvents]
  dsimp only [full]
  rw [← erase_full_signing_events view (commonMain adv)]
  symm
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro input
  cases input <;>
    simp [SigningView.Events.handlerWithEvents]

/-- On lab queries the routed deferred graph runs the deferred graph and ignores the raw
cache. -/
private theorem map_run_ambientDeferredImpl_liftLab (s : FIPS205.core.PkSeed) {alpha : Type}
    (program : OracleComp Lab alpha)
    (before : Raw.QueryCache × CoverageDeferred.D FIPS205.core) :
    Prod.map id Prod.snd <$>
        (simulateQ (ambientDeferredImpl s) (simulateQ liftLab program)).run before =
      (simulateQ (slhGraph FIPS205.core s).deferredImpl program).run before.2 := by
  rw [← QueryImpl.simulateQ_compose]
  apply map_run_simulateQ_eq_of_query_map_eq
  rintro input ⟨raw, st⟩
  simp [routeLab, eraseObsImpl, QueryImpl.add,
    simulateQ_map, StateT.run_map, StateT.run_mk,
    QueryImpl.Stateful.link_impl_apply_run,
    QueryImpl.Stateful.Frame.linkReshape, QueryImpl.Stateful.Frame.prod,
    PFunctor.Lens.State.fst_put, PFunctor.Lens.State.snd_put, Functor.map_map]

/-- A supported run of a lab program behind the raw table router projects to a supported run
of the deferred graph. -/
private theorem mem_support_deferredImpl_of_ambientDeferredImpl {s : FIPS205.core.PkSeed}
    {alpha : Type} (program : OracleComp Lab alpha)
    (before : Raw.QueryCache × CoverageDeferred.D FIPS205.core)
    (after : alpha × (Raw.QueryCache × CoverageDeferred.D FIPS205.core))
    (hafter : after ∈ support
      ((simulateQ (ambientDeferredImpl s) (simulateQ liftLab program)).run before)) :
    (after.1, after.2.2) ∈ support
      ((simulateQ (slhGraph FIPS205.core s).deferredImpl program).run before.2) := by
  rw [← map_run_ambientDeferredImpl_liftLab s program before, support_map]
  exact ⟨after, hafter, rfl⟩

/-- The ambient queries open to the external client: uniform samples and raw hashes. -/
private def IsClientQuery : A.Domain → Prop
  | .inl (.inl (.inl (.inl _))) => True
  | .inr _ => True
  | _ => False

/-- The client main program issues only client queries, besides its signing requests. -/
private theorem allQueriesSatisfy_commonMain (adv : Game.Adversary FIPS205.Answer PK)
    (key : PK) :
    AllQueriesSatisfy (commonMain adv key) (Sum.elim IsClientQuery (fun _ => True)) := by
  unfold commonMain
  refine (allQueriesSatisfy_of_forall (fun _ => True.intro)
    (Game.Counted.externalMain adv key)).simulateQ ?_
  rintro ((sample | bytes) | request) _ <;>
    exact (allQueriesSatisfy_query_iff (spec := A + Sign) _ _).2 trivial

/-- A client query keeps the hidden cells of a signing log undrawn. -/
private theorem hiddenUndrawn_of_mem_support_clientQuery {s : FIPS205.core.PkSeed} {key : PK}
    {log : QueryLog (List Byte →ₒ GeneralScheme.SignatureCore FIPS205.params FIPS205.core)}
    {before : Raw.QueryCache × CoverageDeferred.D FIPS205.core}
    (hbefore : HiddenUndrawn FIPS205.core key log before.2.1)
    (input : A.Domain) (hi : IsClientQuery input)
    (after : A.Range input × (Raw.QueryCache × CoverageDeferred.D FIPS205.core))
    (hafter : after ∈ support ((ambientDeferredImpl s input).run before)) :
    HiddenUndrawn FIPS205.core key log after.2.2.1 := by
  classical
  let hd : FIPS205.core.KeyDiscipline FIPS205.params :=
    Concrete.keyDiscipline_approvedPrimitives .SLHDSA_SHAKE_128s
  let graph := (slhGraph FIPS205.core s).deferredImpl
  rcases input with labInput | bytes
  · rcases labInput with (((sample | point) | (secret | nonce)) | (touch | read))
    · have hgraph := mem_support_deferredImpl_of_ambientDeferredImpl
        (liftM (Lab.query (.inl (.inl (.inl sample))))) before after
        (by simpa only [simulateQ_spec_query, liftLab] using hafter)
      rw [simulateQ_spec_query] at hgraph
      exact hiddenUndrawn_of_mem_support_deferredImpl hd s hbefore hgraph
    all_goals simp only [IsClientQuery] at hi
  · let publicHandler : QueryImpl (unifSpec + H)
        (StateT (CoverageDeferred.D FIPS205.core) ProbComp) :=
      ⟨fun input => graph (.inl (.inl input))⟩
    let rawProgram := ((encoding s).tableRouter bytes).run before.1
    have normal : (ambientDeferredImpl s (.inr bytes)).run before =
        (fun result => (result.1.1, (result.1.2, result.2))) <$>
          (simulateQ publicHandler rawProgram).run before.2 := by
      rcases before with ⟨raw, state⟩
      change (fun r => (r.1.1, (r.1.2, r.2))) <$>
        (simulateQ (eraseObsImpl (Ev := Ev) graph)
          (simulateQ (QueryImpl.ofLift (unifSpec + H) (OracleComp (Lab + O)))
            (((encoding s).tableRouter bytes).run raw))).run state = _
      rw [← QueryImpl.simulateQ_compose]
      have same : eraseObsImpl (Ev := Ev) graph ∘ₛ
            QueryImpl.ofLift (unifSpec + H) (OracleComp (Lab + O)) =
          ⟨fun input => graph (.inl (.inl input))⟩ := by
        ext input : 1
        have qi : QueryImpl.ofLift (unifSpec + H) (OracleComp (Lab + O)) input =
            (liftM ((Lab + O).query (.inl (.inl (.inl input)))) :
              OracleComp (Lab + O) ((unifSpec + H).Range input)) := by
          rcases input with n | (⟨seed, key, values⟩ | ⟨r, seed, root, msg⟩) | non
          all_goals rfl
        rw [QueryImpl.apply_compose, qi, simulateQ_spec_query]
        rfl
      rw [same]
    rw [normal, support_map] at hafter
    obtain ⟨result, hresult, rfl⟩ := hafter
    have allowed := allQueriesSatisfy_of_forall (fun _ => True.intro) rawProgram
    exact allowed.holds_of_mem_support_run_simulateQ
        (fun current : CoverageDeferred.D FIPS205.core =>
          HiddenUndrawn FIPS205.core key log current.1)
        (fun _ _ _ hcurrent _ hstep =>
          hiddenUndrawn_of_mem_support_deferredImpl hd s hcurrent hstep) hbefore hresult

/-- A signing reply at the graph's public seed keeps the hidden cells of the log extended by
that reply undrawn. -/
private theorem hiddenUndrawn_of_mem_support_commonView_sign {s : FIPS205.core.PkSeed}
    {key : PK} (hseed : key.pkSeed = s) (request : Message) {entries : QueryLog Sign}
    {before : Raw.QueryCache × CoverageDeferred.D FIPS205.core}
    (hbefore : HiddenUndrawn FIPS205.core key (Settlement.typedLog entries) before.2.1)
    (after : Option (List Byte) × (Raw.QueryCache × CoverageDeferred.D FIPS205.core))
    (hafter : after ∈ support ((simulateQ (ambientDeferredImpl s)
      ((commonView true s).sign key key request)).run before)) :
    HiddenUndrawn FIPS205.core key (Settlement.typedLog (entries ++ [⟨request, after.1⟩]))
      after.2.2.1 := by
  classical
  let hd : FIPS205.core.KeyDiscipline FIPS205.params :=
    Concrete.keyDiscipline_approvedPrimitives .SLHDSA_SHAKE_128s
  cases framed : (External.encodePureMessage request.context request.message).toOption with
  | none =>
    simp only [commonView_eq_rejectingEncoding,
      ite_true, SigningView.rejectingEncoding_sign, framed, simulateQ_pure, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at hafter
    subst after
    simpa only [Settlement.typedLog_append_rejected] using hbefore
  | some message =>
    let program := (labScheme FIPS205.core (fun pk => pure pk.pkSeed) s).sign key key message
    simp only [commonView_eq_rejectingEncoding, ite_true,
      SigningView.rejectingEncoding_sign, framed, SignatureAlg.map_sign, simulateQ_map,
      StateT.run_map, support_map] at hafter
    obtain ⟨signed, hsigned, hshape⟩ := hafter
    have hg := mem_support_deferredImpl_of_ambientDeferredImpl program before signed hsigned
    have kept := hiddenUndrawn_of_mem_support_labScheme_sign s hd
      (fun pk => pure pk.pkSeed) hseed message hbefore hg
    have reply := (congrArg Prod.fst hshape).symm
    have stateEq := (congrArg (fun z => z.2.2) hshape).symm
    change after.1 = some (SLHDSA.encodeSignature FIPS205.params
      (SLHDSA.Concrete.shakeWireCodec FIPS205.params.params) signed.1) at reply
    change after.2.2 = signed.2.2 at stateEq
    have d : Settlement.typedLog (entries ++ [⟨request, after.1⟩]) =
        Settlement.typedLog entries ++ [⟨message, signed.1⟩] := by
      rw [reply]
      exact Settlement.typedLog_append_accepted entries request message _ signed.1 framed
        (Settlement.parsed_encoded signed.1)
    rw [d, stateEq]
    exact kept

/-- The verifier keeps the hidden cells of a signing log undrawn. -/
private theorem hiddenUndrawn_of_mem_support_commonView_verify {s : FIPS205.core.PkSeed}
    (key : PK)
    {log : QueryLog (List Byte →ₒ GeneralScheme.SignatureCore FIPS205.params FIPS205.core)}
    (request : Message) (wire : List Byte)
    {before : Raw.QueryCache × CoverageDeferred.D FIPS205.core}
    (hbefore : HiddenUndrawn FIPS205.core key log before.2.1)
    (after : Bool × (Raw.QueryCache × CoverageDeferred.D FIPS205.core))
    (hafter : after ∈ support ((simulateQ (ambientDeferredImpl s)
      ((commonView true s).verify key request wire)).run before)) :
    HiddenUndrawn FIPS205.core key log after.2.2.1 := by
  classical
  let hd : FIPS205.core.KeyDiscipline FIPS205.params :=
    Concrete.keyDiscipline_approvedPrimitives .SLHDSA_SHAKE_128s
  cases framed : (External.encodePureMessage request.context request.message).toOption with
  | none =>
    simp only [commonView_eq_rejectingEncoding,
      ite_true, SigningView.rejectingEncoding_verify, framed, simulateQ_pure, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at hafter
    subst after
    exact hbefore
  | some message =>
    cases decoded : (SLHDSA.decodeSignature FIPS205.params
        (SLHDSA.Concrete.shakeWireCodec FIPS205.params.params) wire).toOption with
    | none =>
      simp only [commonView_eq_rejectingEncoding,
        ite_true, SigningView.rejectingEncoding_verify, framed, decoded, simulateQ_pure,
        StateT.run_pure, support_pure, Set.mem_singleton_iff] at hafter
      subst after
      exact hbefore
    | some signature =>
      have hgraph := mem_support_deferredImpl_of_ambientDeferredImpl
        ((labScheme FIPS205.core (fun pk => pure pk.pkSeed) s).verify key message signature)
        before after (by simpa only [commonView_eq_rejectingEncoding,
          SLHDSA.SHAKE128s.Bridge.SharedExperiment.Guarded.partialView, ite_true,
          SigningView.map, SignatureAlg.map_sign, SignatureAlg.map_verify,
          SignatureAlg.map_keygen, SigningView.rejectingEncoding_keygen,
          SigningView.rejectingEncoding_verify, framed, decoded, liftLab] using hafter)
      exact (allQueriesSatisfy_labScheme_verify (pkSeed := s) (fun pk => pure pk.pkSeed)
        key message signature).holds_of_mem_support_run_simulateQ
        (fun current : CoverageDeferred.D FIPS205.core =>
          HiddenUndrawn FIPS205.core key log current.1)
        (by
          rintro ((input | _) | _) allowed current hcurrent result hresult
          · exact hiddenUndrawn_of_mem_support_deferredImpl hd s hcurrent hresult
          all_goals exact allowed.elim) hbefore hgraph

/-- Key generation from the empty state returns one public key at the graph's seed, as both
its public and its secret key, and leaves every hidden cell of the empty log undrawn. -/
private theorem hiddenUndrawn_of_mem_support_commonView_keygen {s : FIPS205.core.PkSeed}
    (keys : (PK × PK) × (Raw.QueryCache × CoverageDeferred.D FIPS205.core))
    (hkeys : keys ∈ support ((simulateQ (ambientDeferredImpl s)
      (commonView true s).keygen).run (∅, ((∅, ∅), [])))) :
    keys.1.1.pkSeed = s ∧ keys.1.2 = keys.1.1 ∧
      HiddenUndrawn FIPS205.core keys.1.1 (Settlement.typedLog []) keys.2.2.1 := by
  classical
  let hd : FIPS205.core.KeyDiscipline FIPS205.params :=
    Concrete.keyDiscipline_approvedPrimitives .SLHDSA_SHAKE_128s
  have keyGraph := mem_support_deferredImpl_of_ambientDeferredImpl
    (labScheme FIPS205.core (fun pk => pure pk.pkSeed) s).keygen
    (∅, ((∅, ∅), [])) keys (by
      simpa only [commonView_eq_rejectingEncoding,
        SLHDSA.SHAKE128s.Bridge.SharedExperiment.Guarded.partialView, ite_true, SigningView.map,
        SignatureAlg.map_sign, SignatureAlg.map_verify, SignatureAlg.map_keygen,
        SigningView.rejectingEncoding_keygen,
        liftLab] using hkeys)
  simp only [labScheme, simulateQ_bind, StateT.run_bind, mem_support_bind_iff,
    simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at keyGraph
  obtain ⟨root, hroot, keyShape⟩ := keyGraph
  have firstKey : keys.1.1 = (⟨s, root.1⟩ : PK) := by
    have h := congrArg (fun result => result.1.1) keyShape
    exact h
  have secondKey : keys.1.2 = keys.1.1 := by
    exact (congrArg (fun result => result.1.2) keyShape).trans firstKey.symm
  have keyState : keys.2.2 = root.2 := by
    exact congrArg Prod.snd keyShape
  refine ⟨by rw [firstKey], secondKey, ?_⟩
  rw [firstKey, keyState]
  intro cell hidden
  exact (hiddenKept_of_readsUnhidden s hroot
    (readsUnhidden_labXmssNode s hd _ _ _) cell hidden).trans rfl

/-- The logged client keeps the hidden cells of its decoded signing log undrawn. -/
private theorem hiddenUndrawn_of_mem_support_runWithSigningOracle {s : FIPS205.core.PkSeed}
    (adv : Game.Adversary FIPS205.Answer PK) {key : PK} (hseed : key.pkSeed = s)
    {before : Raw.QueryCache × CoverageDeferred.D FIPS205.core}
    (hbefore : HiddenUndrawn FIPS205.core key (Settlement.typedLog []) before.2.1)
    (client : ((Message × List Byte) × QueryLog Sign) ×
      (Raw.QueryCache × CoverageDeferred.D FIPS205.core))
    (hclient : client ∈ support ((simulateQ (ambientDeferredImpl s)
      ((commonView true s).runWithSigningOracle key key (commonMain adv key))).run before)) :
    HiddenUndrawn FIPS205.core key (Settlement.typedLog client.1.2) client.2.2.1 := by
  have h := QueryImpl.holds_of_mem_support_run_add_withLogging (ambientDeferredImpl s)
    ⟨(commonView true s).sign key key⟩ (allowed := IsClientQuery)
    (fun entries world => HiddenUndrawn FIPS205.core key
      (Settlement.typedLog entries) world.2.1)
    (fun input hi _ _ hcurrent result hresult =>
      hiddenUndrawn_of_mem_support_clientQuery hcurrent input hi result hresult)
    (fun request _ _ hcurrent result hresult =>
      hiddenUndrawn_of_mem_support_commonView_sign hseed request hcurrent result hresult)
    (allQueriesSatisfy_commonMain adv key) hbefore
    (by simpa only [SigningView.runWithSigningOracle, SigningView.signingOracle,
      QueryImpl.passthrough_add, HasQuery.toQueryImpl_eq_id'] using hclient)
  simpa only [List.nil_append] using h

/-- A supported verifier answer replays in the public cache merged with a secret, when the
final graph state has no conflict and its public cache holds no encoded point of that
secret. -/
private theorem simulateQ_merge_toPartialImpl_of_mem_support_commonView_verify
    {s : FIPS205.core.PkSeed} {key : PK} {request : Message} {wire message : List Byte}
    {signature : GeneralScheme.SignatureCore FIPS205.params FIPS205.core}
    (framed : (External.encodePureMessage request.context request.message).toOption =
      some message)
    (decoded : (SLHDSA.decodeSignature FIPS205.params
      (SLHDSA.Concrete.shakeWireCodec FIPS205.params.params) wire).toOption = some signature)
    {before : Raw.QueryCache × CoverageDeferred.D FIPS205.core}
    (checked : Bool × (Raw.QueryCache × CoverageDeferred.D FIPS205.core))
    (hchecked : checked ∈ support ((simulateQ (ambientDeferredImpl s)
      ((commonView true s).verify key request wire)).run before))
    (secret : Secret) (hconflict : ¬(slhGraph FIPS205.core s).Conflict checked.2.2.1)
    (hnoEncoded : ¬∃ cell, (checked.2.2.1.1
      ((secretEncoding FIPS205.core (Equiv.refl _) s).enc secret cell)).isSome) :
    simulateQ (((secretEncoding FIPS205.core (Equiv.refl _) s).merge secret
        ((slhGraph FIPS205.core s).toSplitCache checked.2.2.1)).fst).toPartialImpl
      (GeneralScheme.verifyInternalM FIPS205.params FIPS205.core message signature key) =
        some checked.1 := by
  classical
  let hd : FIPS205.core.KeyDiscipline FIPS205.params :=
    Concrete.keyDiscipline_approvedPrimitives .SLHDSA_SHAKE_128s
  have graphVerify := mem_support_deferredImpl_of_ambientDeferredImpl
    ((labScheme FIPS205.core (fun pk => pure pk.pkSeed) s).verify
      key message signature) before checked (by
        simpa only [commonView_eq_rejectingEncoding,
          SLHDSA.SHAKE128s.Bridge.SharedExperiment.Guarded.partialView, ite_true, SigningView.map,
          SignatureAlg.map_sign, SignatureAlg.map_verify, SignatureAlg.map_keygen,
          SigningView.rejectingEncoding_keygen,
          SigningView.rejectingEncoding_verify, framed, decoded,
          liftLab] using hchecked)
  let publicProgram := (GeneralScheme.verifyInternalM FIPS205.params FIPS205.core
    message signature key : OracleComp (publicHashSpec FIPS205.core) Bool)
  let publicHom := HasQuery.QueryHom.ofSimulateQ
    (spec := publicHashSpec FIPS205.core) (m := OracleComp Lab)
  have publicSource : (labScheme FIPS205.core (fun pk => pure pk.pkSeed) s).verify
      key message signature =
      simulateQ (HasQuery.toQueryImpl (spec := publicHashSpec FIPS205.core)
        (m := OracleComp Lab)) publicProgram := by
    simpa only [labScheme, publicProgram, publicHom, HasQuery.QueryHom.ofSimulateQ_apply] using
      (GeneralScheme.verifyInternalM_natural FIPS205.params FIPS205.core
        publicHom message signature key).symm
  rw [publicSource] at graphVerify
  have read :=
    (slhGraph FIPS205.core s).simulateQ_toPartialImpl_merge_fst_of_mem_support_deferredImpl
      publicProgram graphVerify le_rfl hconflict
  have mergeLe := merge_le_merge_toSplitCache (e := Equiv.refl _) (s := secret)
    (st := checked.2.2.1) hd.keySeparated hnoEncoded
  exact QueryCache.simulateQ_toPartialImpl_mono
    (QueryCache.fst_mono mergeLe) publicProgram read

/-- The actual nonaborted deferred transcript retains its seed and hidden cells, and its
public verifier replays already on the prefill graph cache. Secret merging is permitted only
off a graph conflict and an encoded public-cache point, as required by cache monotonicity. -/
theorem deferred_nonabort_hidden_log_and_verify
    (s : FIPS205.core.PkSeed) (adv : Game.Adversary FIPS205.Answer PK)
    (reserve : Bool) (caps : Nat × Nat)
    (fallback : (input : LabCommon.Domain) → LabCommon.Range input)
    (out : (((Guarded.Full × (PUnit × Paid)) × Raw.QueryCache) × Meta) ×
      (LabState FIPS205.core × List (DeriveQuery FIPS205.core ⊕ NodeKey FIPS205.core)))
    (hout : out ∈ support ((simulateQ (slhGraph FIPS205.core s).deferredImpl
      (deferredProgram s adv reserve caps fallback)).run ((∅, ∅), [])))
    (hnotAborted : out.1.1.1.2.2.2 = false) :
    let full := out.1.1.1.1
    let G := slhGraph FIPS205.core s
    let E := secretEncoding FIPS205.core (Equiv.refl _) s
    let typedLog := Settlement.typedLog full.2.rawLog
    full.1.1.pkSeed = s ∧ HiddenUndrawn FIPS205.core full.1.1 typedLog out.2.1 ∧
      ∀ secret : Secret, ¬G.Conflict out.2.1 →
        (¬∃ cell, (out.2.1.1 (E.enc secret cell)).isSome) →
        ∀ (message : List Byte)
          (signature : GeneralScheme.SignatureCore FIPS205.params FIPS205.core),
          (External.encodePureMessage full.2.forgery.1.context
            full.2.forgery.1.message).toOption = some message →
          (SLHDSA.decodeSignature FIPS205.params
            (SLHDSA.Concrete.shakeWireCodec FIPS205.params.params)
            full.2.forgery.2).toOption = some signature →
          simulateQ ((E.merge secret (G.toSplitCache out.2.1)).fst).toPartialImpl
            (GeneralScheme.verifyInternalM FIPS205.params FIPS205.core
              message signature full.1.1) = some full.2.verified := by
  classical
  dsimp only
  have physical := mem_support_routedDeferredImpl_of_not_aborted s adv reserve caps fallback
    out hout hnotAborted
  rw [simulateQ_routedDeferredImpl_commonSource] at physical
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at physical
  obtain ⟨keys, hkeys, client, hclient, checked, hchecked, hshape⟩ := physical
  obtain ⟨keySeed, secondKey, initial⟩ := hiddenUndrawn_of_mem_support_commonView_keygen keys hkeys
  rw [secondKey] at hclient
  have afterClient := hiddenUndrawn_of_mem_support_runWithSigningOracle adv keySeed initial
    client hclient
  have finalHidden := hiddenUndrawn_of_mem_support_commonView_verify keys.1.1 client.1.1.1
    client.1.1.2 afterClient checked hchecked
  have keyEq : out.1.1.1.1.1.1 = keys.1.1 := congrArg (fun result => result.1.1.1) hshape
  have logEq : out.1.1.1.1.2.rawLog = client.1.2 :=
    congrArg (fun result => result.1.2.rawLog) hshape
  have cacheEq : out.2 = checked.2.2 := congrArg (fun result => result.2.2) hshape
  refine ⟨by simpa only [keyEq] using keySeed,
    by simpa only [keyEq, logEq, cacheEq] using finalHidden, ?_⟩
  intro secret hconflict hnoEncoded message signature framed decoded
  have candidateEq : client.1.1 = out.1.1.1.1.2.forgery :=
    (congrArg (fun result => result.1.2.forgery) hshape).symm
  have verifiedEq : checked.1 = out.1.1.1.1.2.verified :=
    (congrArg (fun result => result.1.2.verified) hshape).symm
  have replay := simulateQ_merge_toPartialImpl_of_mem_support_commonView_verify
    (by simpa only [candidateEq] using framed) (by simpa only [candidateEq] using decoded)
    checked hchecked secret (by simpa only [cacheEq] using hconflict)
    (by simpa only [cacheEq] using hnoEncoded)
  simpa only [keyEq, cacheEq, verifiedEq] using replay

/-- A nonaborted deferred interpretation leaves the hidden cells of its actual decoded log
undrawn. The key and chronological raw replies are those returned by the same marked source;
metadata and the private raw table are retained in the supported output. -/
theorem deferred_nonabort_hidden_log
    (s : FIPS205.core.PkSeed) (adv : Game.Adversary FIPS205.Answer PK)
    (reserve : Bool) (caps : Nat × Nat)
    (fallback : (input : LabCommon.Domain) → LabCommon.Range input)
    (out : (((Guarded.Full × (PUnit × Paid)) × Raw.QueryCache) × Meta) ×
      (LabState FIPS205.core × List (DeriveQuery FIPS205.core ⊕ NodeKey FIPS205.core)))
    (hout : out ∈ support ((simulateQ (slhGraph FIPS205.core s).deferredImpl
      (deferredProgram s adv reserve caps fallback)).run ((∅, ∅), [])))
    (hnotAborted : out.1.1.1.2.2.2 = false) :
    let full := out.1.1.1.1
    let typedLog := Settlement.typedLog full.2.rawLog
    full.1.1.pkSeed = s ∧ HiddenUndrawn FIPS205.core full.1.1 typedLog out.2.1 := by
  have core := deferred_nonabort_hidden_log_and_verify s adv reserve caps fallback out
    hout hnotAborted
  exact ⟨core.1, core.2.1⟩


end SLHDSA.SHAKE128s.Bridge.SharedExperiment.Native
end
