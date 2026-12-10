/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Proof.CacheReplay
public import HashSig.SLHDSA.SHAKE128s.Bridge.Scheme
public import HashSig.SLHDSA.SHAKE128s.Bridge.Wire.QueryBudget
public import VCVio.OracleComp.Coinductive.DynSystem
import HashSig.SLHDSA.SHAKE128s.Proof.HonestProbes.Keygen
import HashSig.SLHDSA.SHAKE128s.Proof.VerifierNaturality
import VCVio.OracleComp.QueryTracking.RandomOracle.FixedTrace
import VCVio.OracleComp.QueryTracking.RunLog

/-!
# Fixed-table query witnesses for the wire verifier

A verifier probe in the paper model occurs in the chronological log of
the FIPS 205 verifier when its fixed table corresponds to the replay.
The first-hit comparison uses one fixed ledger during verification.
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.SHAKE128s.HiddenVerifier

open CacheReplay

/-- If two tables agree outside a fixed event, the existence of a query to
that event is the same in both runs. The continuation after a first hit is irrelevant. -/
theorem queriesUnder_hit_iff {α : Type} (p : OracleComp HashSpec α)
    (left right : QueryCache HashSpec) (hit : Bytes → Prop)
    (agree : ∀ input, ¬ hit input → replay left input = replay right input) :
    (∃ input, QueriesUnder left p input ∧ hit input) ↔
      ∃ input, QueriesUnder right p input ∧ hit input := by
  classical
  induction p using OracleComp.inductionOn with
  | pure value =>
    constructor <;> rintro ⟨input, hquery, _⟩ <;> cases hquery
  | query_bind input next ih =>
    by_cases h : hit input
    · exact ⟨fun _ => ⟨input, .head input next, h⟩, fun _ => ⟨input, .head input next, h⟩⟩
    · have changeAnswer := agree input h
      constructor
      · rintro ⟨probe, hquery, hhit⟩
        rcases HonestProbes.queriesUnder_query_bind_cases hquery with rfl | htail
        · exact (h hhit).elim
        · obtain ⟨probe, hquery, hhit⟩ := (ih (replay left input)).1 ⟨probe, htail, hhit⟩
          exact ⟨probe, .tail input probe next (changeAnswer ▸ hquery), hhit⟩
      · rintro ⟨probe, hquery, hhit⟩
        rcases HonestProbes.queriesUnder_query_bind_cases hquery with rfl | htail
        · exact (h hhit).elim
        · obtain ⟨probe, hquery, hhit⟩ :=
            (ih (replay left input)).2 ⟨probe, changeAnswer.symm ▸ htail, hhit⟩
          exact ⟨probe, .tail input probe next hquery, hhit⟩

/-- The deterministic wire handler matching a paper replay cache.
The verifier's raw queries use the right summand. -/
@[expose, simps]
def replayWire (cache : QueryCache HashSpec) : QueryImpl (Game.World FIPS205.Answer) Id where
  toFun input := match input with
    | .inl n => pure (0 : Fin (n + 1))
    | .inr x => Bridge.answerEquiv (replay cache x)

private abbrev translate {α : Type} (p : OracleComp HashSpec α) :
    OracleComp (Game.World FIPS205.Answer) α :=
  simulateQ (Bridge.relabel Bridge.answerEquiv)
    (simulateQ (QueryImpl.ofLift HashSpec (OracleComp OracleWorld)) p)

private theorem translate_query {α : Type} (input : Bytes)
    (next : HashOutput → OracleComp HashSpec α) :
    translate (query (spec := HashSpec) input >>= next) =
      ((liftM ((Game.World FIPS205.Answer).query (.inr input)) :
        OracleComp (Game.World FIPS205.Answer) FIPS205.Answer) >>= fun answer =>
        translate (next (Bridge.answerEquiv.symm answer))) := by
  simp only [translate, simulateQ_bind]
  change (Bridge.relabel Bridge.answerEquiv (.inr input) >>= _) = _
  rw [Bridge.relabel_apply_inr]
  change (Bridge.answerEquiv.symm <$> (query (spec := Game.World FIPS205.Answer) (.inr input) :
    OracleComp (Game.World FIPS205.Answer) FIPS205.Answer)) >>= (fun v => translate (next v)) = _
  exact bind_map_left _ _ _

private theorem translated_log_cons {α : Type} (cache : QueryCache HashSpec) (input : Bytes)
    (next : HashOutput → OracleComp HashSpec α) :
    (simulateQ (replayWire cache).withLogging
        (translate (query (spec := HashSpec) input >>= next))).run.run.2 =
      ⟨.inr input, Bridge.answerEquiv (replay cache input)⟩ ::
        (simulateQ (replayWire cache).withLogging
          (translate (next (replay cache input)))).run.run.2 := by
  rw [translate_query, simulateQ_query_bind]
  simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, monadLift_self,
    WriterT.run_bind', QueryImpl.run_withLogging_apply, Id.run_bind, Id.run_map, Prod.map_snd,
    replayWire_apply, Id.run_pure, List.singleton_append]
  change _ :: (simulateQ (replayWire cache).withLogging
    (translate (next
      (Bridge.answerEquiv.symm (Bridge.answerEquiv (replay cache input)))))).run.run.2 = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem translated_log_eq_map {α : Type} (cache : QueryCache HashSpec)
    (p : OracleComp HashSpec α) :
    (simulateQ (replayWire cache).withLogging (translate p)).run.run.2 =
      ((simulateQ (replay cache).withLogging p).run.run.2.map fun entry =>
        ⟨.inr entry.1, Bridge.answerEquiv entry.2⟩) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [translate]
  | query_bind input next ih =>
    change (simulateQ (replayWire cache).withLogging
      (translate (query (spec := HashSpec) input >>= next))).run.run.2 =
      ((simulateQ (replay cache).withLogging
        (query (spec := HashSpec) input >>= next)).run.run.2.map fun entry =>
          ⟨.inr entry.1, Bridge.answerEquiv entry.2⟩)
    rw [translated_log_cons, OracleComp.run_withLogging_query_bind, List.map_cons, ih]
    rfl

private theorem mem_replayLog_iff_queriesUnder {α : Type} (cache : QueryCache HashSpec)
    (p : OracleComp HashSpec α) (probe : Bytes) :
    (∃ e ∈ (simulateQ (replay cache).withLogging p).run.run.2, e.1 = probe) ↔
      QueriesUnder cache p probe := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    constructor
    · simp
    · intro h
      cases h
  | query_bind input next ih =>
    change (∃ e ∈ (simulateQ (replay cache).withLogging
      (query (spec := HashSpec) input >>= next)).run.run.2, e.1 = probe) ↔ _
    rw [OracleComp.run_withLogging_query_bind]
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro (rfl | ht)
      · exact .head input next
      · exact .tail input probe next ((ih (replay cache input)).mp ht)
    · intro h
      rcases HonestProbes.queriesUnder_query_bind_cases h with rfl | ht
      · exact Or.inl rfl
      · exact Or.inr ((ih (replay cache input)).mpr ht)

/-- The raw FIPS 205 verifier log under a fixed paper replay table. -/
noncomputable def wireVerifyLog (cache : QueryCache HashSpec) (pk : PublicKey)
    (request : Message) (wire : Bytes) : QueryLog (Game.World FIPS205.Answer) :=
  (simulateQ (replayWire cache).withLogging
    (FIPS205.scheme.verify (Bridge.pkMap pk) request wire)).run.run.2

/-- The stock FIPS 205 verifier's decision under a fixed paper replay table. -/
noncomputable def wireVerifyResult (cache : QueryCache HashSpec) (pk : PublicKey)
    (request : Message) (wire : Bytes) : Bool :=
  (simulateQ (replayWire cache)
    (FIPS205.scheme.verify (Bridge.pkMap pk) request wire)).run

/-- If the left verifier log avoids the inputs on which two tables may disagree, both
stock verifier runs give the same decision. -/
theorem wire_verify_eq_of_no_hit (left right : QueryCache HashSpec) (pk : PublicKey)
    (request : Message) (wire : Bytes) (hit : Bytes → Prop)
    (agree : ∀ input, ¬ hit input → replay left input = replay right input)
    (noHit : ¬ ∃ input, (∃ e ∈ wireVerifyLog left pk request wire, e.1 = .inr input) ∧ hit input) :
    wireVerifyResult left pk request wire = wireVerifyResult right pk request wire := by
  apply evalWithAnswerFn_eq_of_forall_mem_runLog
  intro e he
  have logged : e ∈ wireVerifyLog left pk request wire := by
    simpa only [wireVerifyLog, run_simulateQ_withLogging_eq_runLog, Id.run] using he
  cases hi : e.1 with
  | inl _ => rfl
  | inr input =>
    exact congrArg Bridge.answerEquiv (agree input (fun hhit =>
      noHit ⟨input, ⟨e, logged, hi⟩, hhit⟩))

/-- The stock verifier's ordered raw query log is the hash-only verifier log,
with each answer encoded as one 30-byte oracle response. -/
theorem wire_verify_log_eq_map (cache : QueryCache HashSpec) (pk : PublicKey)
    (request : Message) (wire : Bytes) :
    wireVerifyLog cache pk request wire =
      ((simulateQ (replay cache).withLogging
        (Scheme.verify (m := OracleComp HashSpec) pk request wire)).run.run.2.map fun entry =>
          ⟨.inr entry.1, Bridge.answerEquiv entry.2⟩) := by
  unfold wireVerifyLog
  rw [← Bridge.simulateQ_relabel_verify]
  let forward := QueryImpl.ofLift HashSpec (OracleComp OracleWorld)
  rw [← VerifierNaturality.verify_simulate forward (fun _ => rfl)]
  exact translated_log_eq_map cache _

/-- A raw query occurs in the wire verifier's log exactly when it is reached by
the corresponding hash-only replay. -/
theorem mem_wire_verify_log_iff (cache : QueryCache HashSpec) (pk : PublicKey)
    (request : Message) (wire probe : Bytes) :
    (∃ entry ∈ wireVerifyLog cache pk request wire, entry.1 = .inr probe) ↔
      QueriesUnder cache (Scheme.verify (m := OracleComp HashSpec) pk request wire) probe := by
  rw [wire_verify_log_eq_map, ← mem_replayLog_iff_queriesUnder]
  simp only [List.mem_map]
  constructor
  · rintro ⟨_, ⟨entry, hmem, rfl⟩, hkey⟩
    exact ⟨entry, hmem, Sum.inr.inj hkey⟩
  · rintro ⟨entry, hmem, rfl⟩
    exact ⟨_, ⟨entry, hmem, rfl⟩, rfl⟩

/-- The stock verifier has the same raw first-hit event under any two fixed
tables agreeing away from that event. -/
theorem wire_verify_hit_iff (left right : QueryCache HashSpec) (pk : PublicKey)
    (request : Message) (wire : Bytes) (hit : Bytes → Prop)
    (agree : ∀ input, ¬ hit input → replay left input = replay right input) :
    (∃ input, (∃ entry ∈ wireVerifyLog left pk request wire, entry.1 = .inr input) ∧ hit input) ↔
      ∃ input, (∃ entry ∈ wireVerifyLog right pk request wire, entry.1 = .inr input) ∧
        hit input := by
  simp_rw [mem_wire_verify_log_iff]
  exact queriesUnder_hit_iff _ left right hit agree

/-- Every concrete verifier log fits the syntactic wire verification budget. -/
theorem wire_verify_log_length_le (cache : QueryCache HashSpec) (pk : PublicKey)
    (request : Message) (wire : Bytes) :
    (wireVerifyLog cache pk request wire).length ≤ Bridge.verifierCap := by
  let handler : OracleHandler (Game.World FIPS205.Answer) :=
    OracleHandler.ofFn (replayWire cache)
  change (simulateQ (QueryImpl.ofFn handler).withLogging
    (FIPS205.scheme.verify (Bridge.pkMap pk) request wire)).run.run.2.length ≤ _
  rw [OracleComp.run_simulateQ_ofFn_withLogging]
  exact OracleComp.transcript_length_le_of_isTotalQueryBound handler
    (Bridge.isTotalQueryBound_FIPS205_verify _ _ _)

/-- The verifier log is the transcript of the verifier against the deterministic wire handler. -/
theorem wireVerifyLog_eq_transcript (cache : QueryCache HashSpec) (pk : PublicKey)
    (request : Message) (wire : Bytes) :
    wireVerifyLog cache pk request wire =
      OracleComp.transcript (OracleHandler.ofFn (replayWire cache))
        (FIPS205.scheme.verify (Bridge.pkMap pk) request wire) := by
  change (simulateQ (QueryImpl.ofFn (OracleHandler.ofFn (replayWire cache))).withLogging
    (FIPS205.scheme.verify (Bridge.pkMap pk) request wire)).run.run.2 = _
  rw [OracleComp.run_simulateQ_ofFn_withLogging]
  rfl

end SLHDSA.SHAKE128s.HiddenVerifier
