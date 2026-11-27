/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.HiddenVerifier
import VCVio.OracleComp.QueryTracking.RandomOracle.FixedTrace
import all HashSig.SLHDSA.SHAKE128s.Quantum.HiddenVerifier
import all HashSig.SLHDSA.SHAKE128s.Quantum.SameRandomizer

/-!
# Sparse replay of the wire verifier

The sparse cache starts with the supplied entries and records the stock verifier's
actual raw queries. Replaying that cache preserves the ordered wire log and gives a
possible lazy-oracle execution.
-/

public section

open OracleComp OracleSpec

namespace SLHDSA.SHAKE128s.HiddenVerifier

open CacheReplay

/-- If two tables agree at each raw request of the left verifier execution, the ordered
wire log is the same under both tables. -/
theorem wire_verify_log_eq_of_agree (left right : QueryCache HashSpec) (pk : PublicKey)
    (request : Message) (wire : Bytes)
    (agree : ∀ x, (∃ e ∈ wireVerifyLog left pk request wire, e.1 = .inr x) →
      replay left x = replay right x) :
    wireVerifyLog left pk request wire = wireVerifyLog right pk request wire := by
  unfold wireVerifyLog
  apply congrArg Prod.snd
  apply run_simulateQ_withLogging_eq_of_agree
  intro e he
  cases hi : e.1 with
  | inl _ => rfl
  | inr x => exact congrArg Bridge.answerEquiv (agree x ⟨e, he, hi⟩)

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

/-- Record the actual raw verifier inputs in a sparse cache extending the supplied cache. -/
noncomputable def verifierTraceCache (table initial : QueryCache HashSpec) (pk : PublicKey)
    (request : Message) (wire : Bytes) : QueryCache HashSpec :=
  cacheOfFixedTrace (replay table) (Scheme.verify (m := OracleComp HashSpec) pk request wire)
    initial

/-- The sparse cache contains the fixed answer at every raw verifier query. -/
theorem verifierTraceCache_apply_of_log (table initial : QueryCache HashSpec) (pk : PublicKey)
    (request : Message) (wire input : Bytes)
    (inLog : ∃ e ∈ wireVerifyLog table pk request wire, e.1 = .inr input) :
    verifierTraceCache table initial pk request wire input = some (replay table input) := by
  exact cacheOfFixedTrace_apply_of_mem _ _ _ ((mem_replayLog_iff_queriesUnder _ _ _).mpr
    ((mem_wire_verify_log_iff table pk request wire input).mp inLog))

/-- Sparse replay preserves the entire stock verifier trace. -/
theorem wireVerifyLog_verifierTraceCache (table initial : QueryCache HashSpec)
    (pk : PublicKey) (request : Message) (wire : Bytes) :
    wireVerifyLog (verifierTraceCache table initial pk request wire) pk request wire =
      wireVerifyLog table pk request wire := by
  symm
  apply wire_verify_log_eq_of_agree
  intro input h
  change replay table input = (verifierTraceCache table initial pk request wire input).getD default
  rw [verifierTraceCache_apply_of_log table initial pk request wire input h]
  rfl

/-- Sparse replay preserves any cached answer consistent with the fixed table. -/
theorem verifierTraceCache_preserves (table initial : QueryCache HashSpec) (pk : PublicKey)
    (request : Message) (wire input : Bytes) (answer : HashOutput)
    (agree : initial.AgreesWithFn (replay table)) (cached : initial input = some answer) :
    verifierTraceCache table initial pk request wire input = some answer := by
  classical
  let verify := Scheme.verify (m := OracleComp HashSpec) pk request wire
  by_cases logged : ∃ e ∈ (simulateQ (replay table).withLogging verify).run.run.2,
      e.1 = input
  · exact (cacheOfFixedTrace_apply_of_mem _ _ _ logged).trans (congrArg some (agree cached))
  · exact (cacheOfFixedTrace_apply_of_not_mem _ _ _ logged).trans cached

/-- Each new entry in the sparse verifier cache returns the fixed table answer and occurs
in the stock verifier log. The other entries come from the supplied cache. -/
theorem verifierTraceCache_entry (table initial : QueryCache HashSpec) (pk : PublicKey)
    (request : Message) (wire input : Bytes) (output : HashOutput)
    (entry : verifierTraceCache table initial pk request wire input = some output) :
    initial input = some output ∨
      (∃ e ∈ wireVerifyLog table pk request wire, e.1 = .inr input) ∧
        replay table input = output := by
  classical
  let verify := Scheme.verify (m := OracleComp HashSpec) pk request wire
  by_cases logged : ∃ e ∈ (simulateQ (replay table).withLogging verify).run.run.2,
      e.1 = input
  · have hfixed := (cacheOfFixedTrace_apply_of_mem _ _ initial logged).symm.trans entry
    exact Or.inr ⟨(mem_wire_verify_log_iff table pk request wire input).mpr
      ((mem_replayLog_iff_queriesUnder _ _ _).mp logged), Option.some.inj hfixed⟩
  · exact Or.inl ((cacheOfFixedTrace_apply_of_not_mem _ _ initial logged).symm.trans entry)

/-- The sparse verifier cache and the stock decision form an outcome of the lazy
hash-only verifier started from agreeing cached answers. -/
theorem wireVerifyResult_mem_support_verifierTraceCache
    (table initial : QueryCache HashSpec) (pk : PublicKey)
    (request : Message) (wire : Bytes) (agree : initial.AgreesWithFn (replay table)) :
    (wireVerifyResult table pk request wire, verifierTraceCache table initial pk request wire) ∈
      support ((simulateQ randomOracle
        (Scheme.verify (m := OracleComp HashSpec) pk request wire)).run initial) := by
  let verify := Scheme.verify (m := OracleComp HashSpec) pk request wire
  have h := mem_support_cacheOfFixedTrace verify (replay table) initial agree
  have result := SameRandomizer.fixed_verify (replayWire table) pk request wire
  have paperEq : SameRandomizer.paperTable (replayWire table) = replay table :=
    funext fun x => Bridge.answerEquiv.symm_apply_apply _
  rw [paperEq] at result
  let : HasQuery HashSpec Id := (replay table).toHasQuery
  rw [← VerifierNaturality.verify_simulate (replay table) (fun _ => rfl)] at result
  have log_result := QueryImpl.fst_map_run_withLogging (replay table) verify
  change (simulateQ (replay table).withLogging verify).run.run.1 =
      simulateQ (replay table) verify at log_result
  rwa [log_result, ← result] at h

end SLHDSA.SHAKE128s.HiddenVerifier
