/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsWire
public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.StockBridge
import all HashSig.SLHDSA.SHAKE128s.Quantum.Serial.Witness

/-!
# First reads of available structural targets

A first read is independent of the database value at its own address.
The full wire verifier supplies the bounded transcript, including on rejection.
-/

public section
open Quantum OracleComp OracleSpec
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumGame QuantumComp ForsCoverage RandomizerGate HiddenVerifier CacheReplay
open Serial (databaseBase_eq_of_agree replayWire_handler_inl replayWire_handler_inr
  exists_first_getElem?)

variable (D : Finset Bytes) (env : Setup) (y : Game.Forgery)

/-- Ordered queries of the full wire verifier. -/
@[expose] noncomputable def wireQueries (f : Database D DigestBits) :
    List (Game.World FIPS205.Answer).Domain :=
  (wireVerifyLog
    (QueryCache.ofFn (some ∘ full env (databaseBase D f)))
    env.pk y.message y.signature).map Sigma.fst

/-- Return the cell at index `m` only if this is its first verifier read. -/
@[expose] noncomputable def firstWireRead (m : Fin Bridge.verifierCap)
    (f : Database D DigestBits) : Option D :=
  match ((wireQueries D env y f)[m.val]?).bind Sum.getRight? with
  | some x =>
    if hx : x ∈ D ∧ Sum.inr x ∉ (wireQueries D env y f).take m.val then
      some ⟨x, hx.1⟩
    else none
  | none => none

/-- A first verifier read names a cell exactly when the query at that index reads the cell and no
earlier query does. -/
theorem firstWireRead_eq_some_iff (m : Fin Bridge.verifierCap)
    (f : Database D DigestBits) (p : D) :
    firstWireRead D env y m f = some p ↔
      (wireQueries D env y f)[m.val]? = some (.inr p.1) ∧
        Sum.inr p.1 ∉ (wireQueries D env y f).take m.val := by
  classical
  unfold firstWireRead
  cases hq : (wireQueries D env y f)[m.val]? with
  | none => simp
  | some q =>
    cases q with
    | inl n => simp [Sum.getRight?]
    | inr x =>
      simp only [Option.bind_some, Sum.getRight?_inr, Option.some.injEq, Sum.inr.injEq]
      split_ifs with hx
      · constructor
        · intro h
          cases h
          exact ⟨rfl, hx.2⟩
        · rintro ⟨rfl, -⟩
          rfl
      · simp only [false_iff, not_and]
        rintro rfl hp
        exact hx ⟨p.2, hp⟩

/-- Changing only the value at a cell preserves the index of its first read.
Earlier queries avoid the cell and receive identical answers. -/
theorem firstWireRead_eq_some_of_agree (m : Fin Bridge.verifierCap)
    (f f' : Database D DigestBits) (p : D)
    (hp : firstWireRead D env y m f = some p) (agree : ∀ j, j ≠ p → f j = f' j) :
    firstWireRead D env y m f' = some p := by
  rw [firstWireRead_eq_some_iff] at hp ⊢
  obtain ⟨hat, hfirst⟩ := hp
  let cache := fun g : Database D DigestBits =>
    QueryCache.ofFn (some ∘ full env (databaseBase D g))
  let handler := fun g => OracleHandler.ofFn (replayWire (cache g))
  let verify := FIPS205.scheme.verify (Bridge.pkMap env.pk) y.message
    y.signature
  have hqs (g : Database D DigestBits) :
      wireQueries D env y g = (transcript (handler g) verify).map Sigma.fst := by
    rw [wireQueries, wireVerifyLog_eq_transcript]
  have hanswer : ∀ q, q ≠ Sum.inr p.1 → handler f' q = handler f q := by
    intro q hq
    cases q with
    | inl n => exact replayWire_handler_inl _ _ n
    | inr x =>
      have hx : x ≠ p.1 := fun h => hq (h ▸ rfl)
      refine replayWire_handler_inr _ _ x ?_
      change some (full env (databaseBase D f') x) =
        some (full env (databaseBase D f) x)
      rw [full, full, databaseBase_eq_of_agree agree hx]
  have hprefix := take_map_fst_transcript_eq_of_agree (handler f) (handler f') verify m.val
    (fun e he => hanswer e.1 fun h => hfirst (by
      rw [hqs, ← List.map_take]
      exact List.mem_map.mpr ⟨e, he, h⟩))
  rw [← hqs, ← hqs] at hprefix
  refine ⟨?_, ?_⟩
  · rw [← List.getElem?_take_of_lt (Nat.lt_succ_self m.val), hprefix,
      List.getElem?_take_of_lt (Nat.lt_succ_self m.val), hat]
  · have htake := congrArg (List.take m.val) hprefix
    simp only [List.take_take, min_eq_left (Nat.le_succ m.val)] at htake
    rw [htake]
    exact hfirst

/-- A verifier read of an input gives a first read of it at an index below the verifier cap. -/
theorem exists_firstWireRead_eq_some
    (f : Database D DigestBits) (p : D)
    (read : Sum.inr p.1 ∈ wireQueries D env y f) :
    ∃ m, firstWireRead D env y m f = some p := by
  classical
  obtain ⟨m, hm, hat, hfirst⟩ := exists_first_getElem? _ read
  have hcap := wire_verify_log_length_le
    (QueryCache.ofFn (some ∘ full env (databaseBase D f)))
    env.pk y.message y.signature
  rw [wireQueries, List.length_map] at hm
  exact ⟨⟨m, lt_of_lt_of_le hm hcap⟩,
    (firstWireRead_eq_some_iff D env y _ f p).mpr ⟨hat, hfirst⟩⟩

/-- The available target in the classification is witnessed at its first read. -/
theorem available_target_read (cover : canonicalDomain ⊆ D)
    (f : Database D DigestBits) (h : List HashOutput)
    (hit : GoodTargetReadAtAvailable env (rawBase D f.lookup) h y) :
    TargetRead (projectedTargets D env h) (firstWireRead D env y) f := by
  obtain ⟨input, ⟨entry, hentry, hin⟩, ht, ha⟩ := hit
  have mem := cover (mem_canonicalDomain_of_canonicalTarget_some ht)
  have read : Sum.inr input ∈ wireQueries D env y f :=
    List.mem_map.mpr ⟨entry, hentry, hin⟩
  obtain ⟨m, hm⟩ := exists_firstWireRead_eq_some D env y f ⟨input, mem⟩ read
  refine ⟨m, ⟨input, mem⟩, targetFiber (Hashing.truncate (rawBase D f.lookup input)), hm, ?_, ?_⟩
  · change (availableParentTarget env h input).map targetFiber = _
    rw [ha, Option.map_some]
  · cases hf : f ⟨input, mem⟩ with
    | none => trivial
    | some v =>
      change v ∈ targetFiber _
      rw [show input = (⟨input, mem⟩ : D).1 from rfl, rawBase_val,
        Database.lookup, hf, Option.getD_some]
      simp only [targetFiber, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [digestLabel]

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
