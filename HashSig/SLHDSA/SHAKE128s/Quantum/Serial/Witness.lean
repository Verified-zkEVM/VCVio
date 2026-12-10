/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Serial.Basic
public import HashSig.SLHDSA.SHAKE128s.Quantum.Classification.FreshForgery
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Wire
import HashSig.SLHDSA.SHAKE128s.Quantum.Classification.TargetTable
import HashSig.SLHDSA.SHAKE128s.Quantum.Structural.ForgeryFrameDomain
import VCVio.OracleComp.Coinductive.TranscriptAgree

/-!
# The serial bound: the verifier witnesses of a leaf

For each key and decompressed database `f` of the serial comparison, the verifier of a leaf's
forgery runs on the full canonical table of the framed patch of the raw table of `f`
(`Serial.verifierBase`). This file fixes the witnesses that the stock terminal domination reads
from that run, and classifies the accepted forgeries.

* `Serial.leafForgery` and `Serial.forgedRandomizer`: the forgery of a leaf and the randomizer of
  its parsed signature.
* `Serial.verifierQueries` and `Serial.firstVerifierRead`: the queries of the verifier, and the
  database cell that the verifier reads for the first time at a query index.
* `Serial.firstVerifierRead_eq_some_of_agree`: a first read stays a first read when the database
  changes only at other cells.
* `Serial.stockAccept_cases`: on a good key, a stock acceptance whose signing log tracks the
  database and whose forged randomizer is not the key is a verifier hit, a first read of a
  projected target cell holding a target value or blank, or a fresh covered digest.
-/

public section

open Quantum OracleComp OracleSpec

namespace SLHDSA.SHAKE128s.CanonicalOverlay.Serial

open QuantumGame QuantumComp ForsCoverage RandomizerGate HiddenVerifier CacheReplay
open SLHDSA.SHAKE128s.CanonicalGraph (Cells Padding)

variable {B : ℕ} {E : QReg} (a : Adversary B E (PublicKeyCore FIPS205.core))

/-! ## The witnesses -/

/-- The verifier table at a key and a decompressed database: the framed patch, at the key, of the
raw table of the database. -/
@[expose] noncomputable def verifierBase (t : suffixes a → HashOutput) (seed : Digest) :
    Digest → Database (domain a) DigestBits → Bytes → HashOutput :=
  fun key f => framedPatch (tape a t) key seed (databaseBase (domain a) f)

/-- The forgery of an ordinary leaf, and a fixed forgery at a stopped leaf. -/
@[expose] def leafForgery : (Σ U, StockLeaf B E U ⊕ Unit) → Game.Forgery
  | ⟨_, .inl w⟩ => w.2.1
  | ⟨_, .inr _⟩ => ⟨⟨[], []⟩, []⟩

/-- The randomizer of the parsed forged signature of a leaf. -/
@[expose] def forgedRandomizer (b : List HashOutput × (Σ U, StockLeaf B E U)) : Option Digest :=
  (Signature.fromBytes? b.2.2.2.1.signature).map Signature.randomizer

/-- The queries, in order, of the verifier of a leaf's forgery on the full canonical table of the
verifier table at the key and the database. -/
@[expose] noncomputable def verifierQueries (t : suffixes a → HashOutput) (seed : Digest)
    (pad : Padding) (ck : Cells × Digest) (b : List HashOutput × (Σ U, StockLeaf B E U))
    (f : Database (domain a) DigestBits) : List (Game.World FIPS205.Answer).Domain :=
  (wireVerifyLog
    (QueryCache.ofFn (some ∘ full (setup seed pad ck.1) (verifierBase a t seed ck.2 f)))
    (setup seed pad ck.1).pk b.2.2.2.1.message b.2.2.2.1.signature).map Sigma.fst

/-- The database cell that the verifier of a leaf reads at query index `m`, if that query reads a
cell of the database for the first time. -/
@[expose] noncomputable def firstVerifierRead (t : suffixes a → HashOutput) (seed : Digest)
    (pad : Padding) (ck : Cells × Digest) (b : List HashOutput × (Σ U, StockLeaf B E U))
    (m : Fin Bridge.verifierCap) (f : Database (domain a) DigestBits) : Option (domain a) :=
  match ((verifierQueries a t seed pad ck b f)[m.val]?).bind Sum.getRight? with
  | some x =>
    if hx : x ∈ domain a ∧ Sum.inr x ∉ (verifierQueries a t seed pad ck b f).take m.val then
      some ⟨x, hx.1⟩
    else none
  | none => none

/-- A first verifier read names a cell exactly when the query at that index reads the cell and no
earlier query does. -/
theorem firstVerifierRead_eq_some_iff (t : suffixes a → HashOutput) (seed : Digest)
    (pad : Padding) (ck : Cells × Digest) (b : List HashOutput × (Σ U, StockLeaf B E U))
    (m : Fin Bridge.verifierCap) (f : Database (domain a) DigestBits) (p : domain a) :
    firstVerifierRead a t seed pad ck b m f = some p ↔
      (verifierQueries a t seed pad ck b f)[m.val]? = some (.inr p.1) ∧
        Sum.inr p.1 ∉ (verifierQueries a t seed pad ck b f).take m.val := by
  classical
  unfold firstVerifierRead
  cases hq : (verifierQueries a t seed pad ck b f)[m.val]? with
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

/-! ## First reads are local -/

/-- Two databases that agree off a cell give raw tables that agree off its input. -/
theorem databaseBase_eq_of_agree {D : Finset Bytes} {f f' : Database D DigestBits} {p : D}
    (agree : ∀ j, j ≠ p → f j = f' j) {x : Bytes} (hx : x ≠ p.1) :
    databaseBase D f x = databaseBase D f' x := by
  change rawBase D f.lookup x = rawBase D f'.lookup x
  by_cases hD : x ∈ D
  · have hne : (⟨x, hD⟩ : D) ≠ p := fun h => hx (congrArg Subtype.val h)
    have h1 := rawBase_val D f.lookup ⟨x, hD⟩
    have h2 := rawBase_val D f'.lookup ⟨x, hD⟩
    have h3 : f.lookup ⟨x, hD⟩ = f'.lookup ⟨x, hD⟩ := by
      simp only [Database.lookup, agree _ hne]
    exact h1.trans (h3 ▸ h2.symm)
  · rw [rawBase_of_notMem _ _ hD, rawBase_of_notMem _ _ hD]

/-- Two databases that agree off a cell give verifier tables that agree off its input. -/
theorem verifierBase_eq_of_agree (t : suffixes a → HashOutput) (seed key : Digest)
    {f f' : Database (domain a) DigestBits} {p : domain a} (agree : ∀ j, j ≠ p → f j = f' j)
    {x : Bytes} (hx : x ≠ p.1) :
    verifierBase a t seed key f x = verifierBase a t seed key f' x := by
  classical
  simp only [verifierBase, framedPatch]
  split_ifs
  · rfl
  · exact databaseBase_eq_of_agree agree hx

private theorem replayWire_handler_inl (c c' : QueryCache HashSpec) (n : ℕ) :
    OracleHandler.ofFn (replayWire c') (Sum.inl n) =
      OracleHandler.ofFn (replayWire c) (Sum.inl n) := by
  rw [OracleHandler.ofFn_apply, OracleHandler.ofFn_apply, replayWire_apply, replayWire_apply]

private theorem replayWire_handler_inr (c c' : QueryCache HashSpec) (x : Bytes) (h : c' x = c x) :
    OracleHandler.ofFn (replayWire c') (Sum.inr x) =
      OracleHandler.ofFn (replayWire c) (Sum.inr x) := by
  change Bridge.answerEquiv (replay c' x) = Bridge.answerEquiv (replay c x)
  rw [replay_apply, replay_apply, h]

/-- **A first read is local.** A cell that the verifier reads for the first time at an index stays
so when the database changes only at other cells: the queries before the read do not touch the
cell, so the verifier answers them alike and asks the same queries up to the read. -/
theorem firstVerifierRead_eq_some_of_agree (t : suffixes a → HashOutput) (seed : Digest)
    (pad : Padding) (ck : Cells × Digest) (b : List HashOutput × (Σ U, StockLeaf B E U))
    (m : Fin Bridge.verifierCap) (f f' : Database (domain a) DigestBits) (p : domain a)
    (hp : firstVerifierRead a t seed pad ck b m f = some p) (agree : ∀ j, j ≠ p → f j = f' j) :
    firstVerifierRead a t seed pad ck b m f' = some p := by
  rw [firstVerifierRead_eq_some_iff] at hp ⊢
  obtain ⟨hat, hfirst⟩ := hp
  let cache := fun g : Database (domain a) DigestBits =>
    QueryCache.ofFn (some ∘ full (setup seed pad ck.1) (verifierBase a t seed ck.2 g))
  let handler := fun g => OracleHandler.ofFn (replayWire (cache g))
  let verify := FIPS205.scheme.verify (Bridge.pkMap (setup seed pad ck.1).pk) b.2.2.2.1.message
    b.2.2.2.1.signature
  have hqs (g : Database (domain a) DigestBits) :
      verifierQueries a t seed pad ck b g = (transcript (handler g) verify).map Sigma.fst := by
    rw [verifierQueries, wireVerifyLog_eq_transcript]
  have hanswer : ∀ q, q ≠ Sum.inr p.1 → handler f' q = handler f q := by
    intro q hq
    cases q with
    | inl n => exact replayWire_handler_inl _ _ n
    | inr x =>
      have hx : x ≠ p.1 := fun h => hq (h ▸ rfl)
      refine replayWire_handler_inr _ _ x ?_
      change some (full (setup seed pad ck.1) (verifierBase a t seed ck.2 f') x) =
        some (full (setup seed pad ck.1) (verifierBase a t seed ck.2 f) x)
      rw [full, full, verifierBase_eq_of_agree a t seed ck.2 agree hx]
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

/-! ## Classifying accepted forgeries -/

private theorem exists_first_getElem? {α : Type*} :
    ∀ (l : List α) {x : α}, x ∈ l → ∃ m < l.length, l[m]? = some x ∧ x ∉ l.take m
  | [], _, hx => absurd hx List.not_mem_nil
  | y :: l, x, hx => by
    classical
    by_cases hy : y = x
    · exact ⟨0, by simp, by simp [hy], by simp⟩
    · obtain ⟨m, hm, hat, hfirst⟩ := exists_first_getElem? l
        ((List.mem_cons.mp hx).resolve_left (Ne.symm hy))
      refine ⟨m + 1, by simpa using hm, by simpa using hat, ?_⟩
      rw [List.take_succ_cons, List.mem_cons, not_or]
      exact ⟨Ne.symm hy, hfirst⟩

/-- A verifier read of an input gives a first read of it at an index below the verifier cap. -/
theorem exists_firstVerifierRead_eq_some (t : suffixes a → HashOutput) (seed : Digest)
    (pad : Padding) (ck : Cells × Digest) (b : List HashOutput × (Σ U, StockLeaf B E U))
    (f : Database (domain a) DigestBits) (p : domain a)
    (read : Sum.inr p.1 ∈ verifierQueries a t seed pad ck b f) :
    ∃ m, firstVerifierRead a t seed pad ck b m f = some p := by
  classical
  obtain ⟨m, hm, hat, hfirst⟩ := exists_first_getElem? _ read
  have hcap := wire_verify_log_length_le
    (QueryCache.ofFn (some ∘ full (setup seed pad ck.1) (verifierBase a t seed ck.2 f)))
    (setup seed pad ck.1).pk b.2.2.2.1.message b.2.2.2.1.signature
  rw [verifierQueries, List.length_map] at hm
  exact ⟨⟨m, lt_of_lt_of_le hm hcap⟩,
    (firstVerifierRead_eq_some_iff a t seed pad ck b _ f p).mpr ⟨hat, hfirst⟩⟩

/-- **Classification of a stock acceptance.** On a good key, a stock acceptance at a database
whose signing log tracks the database, and whose forged randomizer is not the key, is a verifier
hit, a first read of a projected target cell whose value lies in its target or is blank, or a
fresh covered digest. -/
theorem stockAccept_cases (t : suffixes a → HashOutput) (seed : Digest) (pad : Padding)
    (ck : Cells × Digest) (good : (⟨ck.2, seed, (ck.1, pad)⟩ : Setup).Good)
    (h : List HashOutput) (U : QReg) (w : StockLeaf B E U) (f : Database (domain a) DigestBits)
    (acc : stockAccept (domain a) (tape a t) (setup seed pad ck.1) ck.2 (h, ⟨U, w⟩) f)
    (tracks : SigningLogTracks (setup seed pad ck.1) (databaseBase (domain a) f) (memo a t)
      w.2.2 h)
    (nokey : forgedRandomizer (h, ⟨U, w⟩) ≠ some ck.2) :
    VerifierHit (verifierBase a t seed ck.2 f) (setup seed pad ck.1) h w.2.1 ∨
      TargetRead (projectedTargets (domain a) (setup seed pad ck.1) h)
        (firstVerifierRead a t seed pad ck (h, ⟨U, w⟩)) f ∨
      FreshCoveredDigest (setup seed pad ck.1) (databaseBase (domain a) f) (loggedNonce w.2.2) h
        w.2.1 w.2.2 := by
  classical
  by_cases hit : VerifierHit (verifierBase a t seed ck.2 f) (setup seed pad ck.1) h w.2.1
  · exact Or.inl hit
  obtain ⟨-, win⟩ := (stockAccept_iff _ _ _ _ _ _).mp acc
  rw [mem_fullWireEvent_iff, mem_wireAcceptanceEvent_iff] at win
  change Game.Fresh w.2.2 w.2.1 ∧ wireVerifyResult (QueryCache.ofFn fun raw =>
    some (full (setup seed pad ck.1) (verifierBase a t seed ck.2 f) raw))
      (setup seed pad ck.1).pk w.2.1.message w.2.1.signature = true at win
  obtain ⟨fresh, accept⟩ := win
  have openAccept := (wire_verify_eq_of_not_verifierHit (verifierBase a t seed ck.2 f)
    (setup seed pad ck.1) h w.2.1 hit).symm.trans accept
  rcases cases_of_openVerifierAccept_firstDeviation (setup seed pad ck.1)
      (verifierBase a t seed ck.2 f) h w.2.1 good.2 openAccept with
    hit' | ⟨input, ⟨entry, hentry, hin⟩, htarget, havail⟩ | ⟨frame, sig, framed, parsed, rest⟩
  · exact Or.inl hit'
  · -- A first read of a projected target cell.
    refine Or.inr (Or.inl ?_)
    have hdom : input ∈ domain a := subset_closeRandomizerDomain _
      (canonicalDomain_subset_forgeryFrameDomain a
        (mem_canonicalDomain_of_canonicalTarget_some htarget))
    have hbase : verifierBase a t seed ck.2 f input = databaseBase (domain a) f input := by
      obtain ⟨parent, candidates, hinput, -, -⟩ :=
        CanonicalTarget.canonicalTarget_some_iff.mp htarget
      refine framedPatch_of_not_randomizerInput _ _ _ _ fun ⟨message, hm⟩ => ?_
      exact canonicalInput_ne_randomizerInput seed ck.2 seed candidates parent message good.1
        (hinput.trans hm)
    have hread : Sum.inr (⟨input, hdom⟩ : domain a).1 ∈
        verifierQueries a t seed pad ck (h, ⟨U, w⟩) f := by
      rw [verifierQueries]
      exact List.mem_map.mpr ⟨entry, hentry, hin⟩
    obtain ⟨m, hm⟩ := exists_firstVerifierRead_eq_some a t seed pad ck (h, ⟨U, w⟩) f _ hread
    refine ⟨m, ⟨input, hdom⟩, targetFiber (Hashing.truncate (verifierBase a t seed ck.2 f input)),
      hm, ?_, ?_⟩
    · change (availableParentTarget (setup seed pad ck.1) h input).map targetFiber = _
      rw [havail, Option.map_some]
    · cases hf : f ⟨input, hdom⟩ with
      | none => trivial
      | some y =>
        change y ∈ targetFiber _
        rw [hbase, databaseBase, show input = (⟨input, hdom⟩ : domain a).1 from rfl, rawBase_val,
          Database.lookup, hf, Option.getD_some]
        simp only [targetFiber, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [digestLabel]
  · -- The canonical signature at a fresh covered digest.
    refine Or.inr (Or.inr ?_)
    have hmsg : verifierBase a t seed ck.2 f
          (Hashing.messageInput sig.randomizer (setup seed pad ck.1).pk frame) =
        databaseBase (domain a) f
          (Hashing.messageInput sig.randomizer (setup seed pad ck.1).pk frame) := by
      refine framedPatch_of_not_randomizerInput _ _ _ _ fun ⟨message, hm⟩ => nokey ?_
      have hR := messageInput_eq_randomizerInput_iff _ _ _ _ _ _ hm
      simp only [forgedRandomizer, parsed, Option.map_some, hR]
    obtain ⟨canonical, covered⟩ := rest
    rw [hmsg] at canonical covered
    refine (freshCoveredDigest_loggedNonce_iff tracks w.2.1).mpr ⟨frame, sig, framed, parsed,
      not_loggedDigestAddress_of_canonical tracks fresh framed parsed canonical, covered⟩

end SLHDSA.SHAKE128s.CanonicalOverlay.Serial
