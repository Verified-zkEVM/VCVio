/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Game
import HashSig.SLHDSA.SHAKE128s.Encoding

/-!
# Public equations for the quantum signature game

An ordinary import suffices to bound a signing step, read a query address classically and
bound the probability of the winning event. Splitting a classical block lets a continuation
use the budget left by its branch. A length guard on a signing reply gives a finite
window for hashing that reply and preserves the counted signing phase.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace SLHDSA.SHAKE128s.QuantumGame

/-- One attempt suffices to sign once and finish, regardless of the reply. -/
theorem sign_then_finish_within_one (request : Message) (forgery : Game.Forgery) :
    (Program.sign request (fun _ => .finish forgery) : Program 0 Unit).Within 0 1 := by
  apply (Program.within_sign_iff ..).2
  exact ⟨Nat.zero_lt_one, fun _ => trivial⟩

example (request : Message) (forgery : Game.Forgery) :
    ¬ (Program.sign request (fun _ => .finish forgery) : Program 0 Unit).Within 0 0 := by
  rw [Program.within_sign_iff]
  simp

example {B : ℕ} (x : Address B) :
    Fits B (liftM ((Game.World FIPS205.Answer + Game.SigningSpec).query
      (.inl (.inr x.bytes)))) := by
  apply (allQueriesSatisfy_query_iff ..).2
  change x.bytes.length ≤ B
  rw [x.bytes_length]
  exact Nat.le_of_lt_succ x.1.isLt

example {B : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : Adversary B E (SLHDSA.PublicKeyCore FIPS205.core)) : advantage a ≤ 1 := by
  rw [advantage_eq_experiment]
  apply experiment_le_one
  intro result
  split <;> simp


private abbrev Calls := Game.World FIPS205.Answer + Game.SigningSpec

private def hashReply (reply : Option Bytes) : OracleComp Calls Unit :=
  match reply with
  | none => pure ()
  | some bytes => (liftM (Calls.query (.inl (.inr bytes)))) >>= fun _ => pure ()

private def hashReplyWithGuard (reply : Option Bytes) : OracleComp Calls Unit :=
  match reply with
  | none => hashReply none
  | some bytes => if bytes.length = 7856 then hashReply (some bytes) else pure ()

private def signThen (request : Message) (next : Option Bytes → OracleComp Calls Unit) :
    OracleComp Calls Unit :=
  (liftM (Calls.query (.inr request))) >>= next

example (request : Message) (B : ℕ) : ¬ Fits B (signThen request hashReply) := by
  intro fit
  have h := (allQueriesSatisfy_query_bind_iff ..).1 fit
  have tooLong := h.2 (some (List.replicate (B + 1) 0))
  have hlen : (List.replicate (B + 1) (0 : UInt8)).length ≤ B :=
    ((allQueriesSatisfy_query_bind_iff ..).1 tooLong).1
  simp at hlen

example (request : Message) : Fits 7856 (signThen request hashReplyWithGuard) := by
  apply (allQueriesSatisfy_query_bind_iff ..).2
  refine ⟨trivial, ?_⟩
  intro reply
  cases reply with
  | none => exact allQueriesSatisfy_pure ..
  | some bytes =>
    by_cases h : bytes.length = 7856
    · simp [hashReplyWithGuard, hashReply, h]
    · simp [hashReplyWithGuard, h]

private theorem honestReply_length (key : SLHDSA.SecretKeyCore FIPS205.core) (request : Message)
    {bytes : Bytes} (h : some bytes ∈ support (FIPS205.scheme.sign key request)) :
    bytes.length = 7856 := by
  change some bytes ∈ support (FIPS205.signingView.sign
    (FIPS205.SecretKeyCore.publicKey key) key request) at h
  rw [FIPS205.signingView_sign] at h
  split at h
  · simp at h
  · obtain ⟨signature, _, encoded⟩ := mem_support_map_peel _ _ h
    have heq := Option.some.inj encoded
    rw [heq, SLHDSA.encodeSignature_length, Bridge.params_signatureBytes]
    decide

example (key : SLHDSA.SecretKeyCore FIPS205.core) (request : Message) (log : Game.SigningLog) :
    Game.runPhase FIPS205.scheme key (signThen request hashReplyWithGuard) log =
      Game.runPhase FIPS205.scheme key (signThen request hashReply) log := by
  simp only [signThen, Game.runPhase_query_bind_sign]
  apply OracleComp.bind_congr_of_forall_mem_support
  intro reply hreply
  cases reply with
  | none => rfl
  | some bytes =>
    rw [hashReplyWithGuard, ite_eq_left (honestReply_length key request hreply)]

private def coin : OracleComp Calls (Fin 2) :=
  liftM (Calls.query (.inl (.inl 1)))

private def emptyRead : OracleComp Calls FIPS205.Answer :=
  liftM (Calls.query (.inl (.inr [])))

private def coinAndRead : OracleComp Calls (Fin 2) :=
  coin >>= fun x => if x = 0 then pure x else emptyRead >>= fun _ => pure x

private theorem coinAndRead_fits : Fits 0 coinAndRead := by
  apply (allQueriesSatisfy_query_bind_iff ..).2
  constructor
  · trivial
  · intro x
    change Fin 2 at x
    by_cases h : x = 0
    · simp [h]
    · simp [h, emptyRead]

private def combinedBlock (forgery : Game.Forgery) : Program 0 Unit :=
  .block coinAndRead coinAndRead_fits fun x =>
    if x = 0 then .hash (.finish forgery) else .finish forgery

private def splitBlock (forgery : Game.Forgery) : Program 0 Unit :=
  .block coin (by apply (allQueriesSatisfy_query_iff ..).2; trivial) fun x =>
    if x = 0 then .hash (.finish forgery) else
      .block emptyRead (by apply (allQueriesSatisfy_query_iff ..).2; trivial)
        (fun _ => .finish forgery)

-- Each branch spends exactly one hash query. The combined block reserves its worst-case cost.
example (forgery : Game.Forgery) : ¬ (combinedBlock forgery).Within 1 0 := by
  rintro ⟨q, hq, _, _, hhash, _, hnext⟩
  have reads := ((isQueryBoundP_query_bind_iff ..).1 hhash).2 (1 : Fin 2)
  have hpos : 0 < q := by
    simpa [emptyRead, SignatureAlg.IsHashQuery] using reads
  have remaining : 0 < 1 - q := by
    simpa [Program.Within] using hnext 0
  omega

example (forgery : Game.Forgery) : (splitBlock forgery).Within 1 0 := by
  refine ⟨0, Nat.zero_le _, 0, le_rfl, ?_, ?_, ?_⟩
  · simp [coin, SignatureAlg.IsHashQuery]
  · simp [coin, SignatureAlg.IsSignQuery]
  · intro x
    by_cases h : x = 0
    · simp [h, Program.Within]
    · simp only [ite_eq_right h, Nat.sub_zero]
      refine ⟨1, le_rfl, 0, le_rfl, ?_, ?_, fun _ => trivial⟩
      · simp [emptyRead, SignatureAlg.IsHashQuery]
      · simp [emptyRead, SignatureAlg.IsSignQuery]

end SLHDSA.SHAKE128s.QuantumGame
