/-
Copyright (c) 2026 Recep Ertuğrul Ekşi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Recep Ertuğrul Ekşi
-/

module
public import VCVio.CryptoFoundations.FujisakiOkamoto.TTransform
import VCVio.OracleComp.Constructions.SampleableType.GuessIndex
import VCVio.OracleComp.QueryTracking.RandomOracle.FreshAnswer
import VCVio.OracleComp.QueryTracking.RandomOracle.Programming
import VCVio.OracleComp.QueryTracking.SubSpec
import VCVio.OracleComp.SimSemantics.StateT.PreservesInv
import Mathlib.Data.List.GetD

/-!
# The OW-CPA reduction for the T transform

This file builds the OW-CPA adversary of HHK17, Theorem 3.1, from an OW-PCVA adversary against
the T transform, and bounds the last hop of that proof.

The simulation `TTransform.simImpl` answers the OW-PCVA oracles without the secret key. It records
every message that the adversary hashes or submits to the plaintext-checking oracle. It answers a
plaintext-checking query by re-encryption, and a validity query by searching the recorded
messages. The reduction `TTransform.owCpaReduction` runs the adversary against this simulation,
answering hash queries with its own lazy random oracle. It then returns the recorded message at a
uniform index of `Fin (qH + qP + 1)`, or the adversary's guess past the end of the list.

## Main definitions

* `TTransform.simImpl`: the key-free simulation of the OW-PCVA oracles.
* `TTransform.simRun`, `TTransform.programmedRun`: the adversary run against `simImpl` in the
  random oracle model, on a challenge with independent coins or with the random-oracle coins of
  the real game.
* `TTransform.owCpaReduction`: the OW-CPA adversary.

## Main statements

* `TTransform.prEvent_programmedRun_le_simRun`: with the challenge coins taken from the random
  oracle, the adversary guesses or records the challenge message no more often than with
  independent coins.
* `TTransform.prEvent_simRun_le_OW_CPA_Advantage`: with independent coins, that probability is at
  most `qH + qP + 1` times the OW-CPA advantage of `owCpaReduction`.
* `TTransform.prEvent_programmedRun_le_OW_CPA_Advantage`: the two combined.

Query budgets are those of `TTransform.OW_PCVA_Adversary.MakesAtMostQueries`, which counts only
the adversary's own queries. The reduction never uses its encryption oracle.

## References

* [HHK17] D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki-Okamoto
  Transformation*, TCC 2017, [ePrint 2017/604](https://eprint.iacr.org/2017/604), November 2, 2021
  revision: Theorem 3.1.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace TTransform

variable {M PK SK R C : Type}

/-- State of the key-free simulation of the OW-PCVA oracles. The first component lists, in order,
the messages of the adversary's hash and plaintext-checking queries. The second logs the validity
queries, each with the messages recorded before it. -/
abbrev SimState (M C : Type) := List M × List (C × List M)

section simulation

variable [DecidableEq C]

/-- Key-free simulation of the OW-PCVA oracles for `TTransform pke`, following HHK17,
Theorem 3.1.

* Uniform and hash queries are forwarded; a hash query on `msg` records `msg`.
* The plaintext-checking oracle on `(c, msg)` records `msg`, reads the coins `G(msg)` and answers
  whether `msg` encrypts to `c` under them.
* The validity oracle refuses the challenge `cStar`. On another `c`, it logs `c` and answers
  whether some recorded message encrypts to `c` under its coins.

No query needs the secret key. -/
@[expose] def simImpl (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK) (cStar : C) :
    QueryImpl (OW_PCVA_oracleSpec (TTransform (m := OracleComp (oracleSpec M R)) pke))
      (StateT (SimState M C) (OracleComp (oracleSpec M R))) :=
  let unifImpl : QueryImpl unifSpec (StateT (SimState M C) (OracleComp (oracleSpec M R))) :=
    ⟨fun n => liftM ((oracleSpec M R).query (.inl n))⟩
  let hashImpl : QueryImpl (M →ₒ R) (StateT (SimState M C) (OracleComp (oracleSpec M R))) :=
    ⟨fun msg => do
      modify fun s => (s.1 ++ [msg], s.2)
      liftM ((oracleSpec M R).query (.inr msg))⟩
  let checkImpl : QueryImpl ((C × M) →ₒ Bool)
      (StateT (SimState M C) (OracleComp (oracleSpec M R))) := ⟨fun (c, msg) => do
    modify fun s => (s.1 ++ [msg], s.2)
    let r ← liftM ((oracleSpec M R).query (.inr msg))
    return decide (pke.encrypt pk msg r = c)⟩
  let validImpl : QueryImpl (C →ₒ Bool)
      (StateT (SimState M C) (OracleComp (oracleSpec M R))) := ⟨fun c =>
    if c = cStar then return false else do
      let s ← get
      set (s.1, s.2 ++ [(c, s.1)])
      liftM (s.1.anyM (m := OracleComp (oracleSpec M R)) fun msg => do
        let r ← (liftM ((oracleSpec M R).query (.inr msg)) : OracleComp (oracleSpec M R) R)
        return decide (pke.encrypt pk msg r = c))⟩
  (unifImpl + hashImpl) + (checkImpl + validImpl)

variable (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK) (cStar : C)
  (s : SimState M C)

/-- The answer of `simImpl` to a validity query on `c` after recording `L`: whether some message in
`L` encrypts to `c` under its coins. -/
@[expose] def validTest (c : C) (L : List M) : OracleComp (oracleSpec M R) Bool :=
  L.anyM fun msg => (fun u => decide (pke.encrypt pk msg u = c)) <$>
    (liftM ((oracleSpec M R).query (.inr msg)) : OracleComp (oracleSpec M R) R)

/-- `simImpl` forwards a uniform query. -/
lemma simImpl_run_unif (n : ℕ) : (simImpl pke pk cStar (.inl (.inl n))).run s =
    (fun u => (u, s)) <$> liftM ((oracleSpec M R).query (.inl n)) := by
  simp [simImpl]

/-- `simImpl` forwards a hash query and records its message. -/
lemma simImpl_run_hash (msg : M) : (simImpl pke pk cStar (.inl (.inr msg))).run s =
    (fun u => (u, (s.1 ++ [msg], s.2))) <$> liftM ((oracleSpec M R).query (.inr msg)) := by
  simp [simImpl]

/-- `simImpl` answers a plaintext-checking query by re-encryption and records its message. -/
lemma simImpl_run_check (c : C) (msg : M) :
    (simImpl pke pk cStar (.inr (.inl (c, msg)))).run s =
      (fun u => (decide (pke.encrypt pk msg u = c), (s.1 ++ [msg], s.2))) <$>
        liftM ((oracleSpec M R).query (.inr msg)) := by
  simp [simImpl]

/-- `simImpl` refuses the challenge; on another ciphertext it logs it and runs `validTest`. -/
lemma simImpl_run_valid (c : C) : (simImpl pke pk cStar (.inr (.inr c))).run s =
    if c = cStar then pure (false, s) else
      (fun b => (b, (s.1, s.2 ++ [(c, s.1)]))) <$> validTest pke pk c s.1 := by
  by_cases hc : c = cStar <;> simp [simImpl, validTest, hc]

/-- The messages that a query appends to the recorded list of `simImpl`. -/
private def simAppended :
    (OW_PCVA_oracleSpec (TTransform (m := OracleComp (oracleSpec M R)) pke)).Domain → List M
  | .inl (.inr msg) => [msg]
  | .inr (.inl (_, msg)) => [msg]
  | _ => []

private lemma simImpl_run_fst (t) (s : SimState M C) :
    ∀ y ∈ support ((simImpl pke pk cStar t).run s), y.2.1 = s.1 ++ simAppended pke t := by
  rcases t with (n | msg) | (⟨c, msg⟩ | c)
  · simp [simImpl, simAppended]
  · simp [simImpl, simAppended]
  · simp [simImpl, simAppended]
  · by_cases hc : c = cStar <;> simp [simImpl, simAppended, hc]

/-- A run of `simImpl` records at most one message per hash or plaintext-checking query. -/
lemma length_le_of_mem_support_simImpl_run {α : Type}
    (oa : OracleComp (OW_PCVA_oracleSpec (TTransform (m := OracleComp (oracleSpec M R)) pke)) α)
    (a b : ℕ) (ha : oa.IsQueryBoundP (· matches .inl (.inr _)) a)
    (hb : oa.IsQueryBoundP (· matches .inr (.inl _)) b) :
    ∀ s : SimState M C, ∀ z ∈ support ((simulateQ (simImpl pke pk cStar) oa).run s),
      z.2.1.length ≤ s.1.length + a + b := by
  intro s z hz
  refine (OracleComp.IsQueryBoundP.cost_le_of_mem_support_run_simulateQ (fun s => s.1.length)
    ?_ ?_ (ha.or hb) s z hz).trans_eq (Nat.add_assoc ..).symm <;>
  · rintro ((n | msg) | (⟨c, msg⟩ | c)) ht s z hz <;>
      simp_all [simImpl_run_fst pke pk cStar _ s z hz, simAppended]

/-- A run of `simImpl` logs at most one entry per validity query. -/
lemma length_snd_le_of_mem_support_simImpl_run {α : Type}
    (oa : OracleComp (OW_PCVA_oracleSpec (TTransform (m := OracleComp (oracleSpec M R)) pke)) α)
    (c : ℕ) (hc : oa.IsQueryBoundP (· matches .inr (.inr _)) c) :
    ∀ s : SimState M C, ∀ z ∈ support ((simulateQ (simImpl pke pk cStar) oa).run s),
      z.2.2.length ≤ s.2.length + c := by
  refine hc.cost_le_of_mem_support_run_simulateQ (fun s : SimState M C => s.2.length) ?_ ?_ <;>
    rintro ((n | m) | (⟨c', m⟩ | c')) ht s
  all_goals try by_cases h : c' = cStar
  all_goals simp_all [simImpl]

end simulation

section reduction

variable [DecidableEq M] [DecidableEq C] [SampleableType R]

/-- The adversary run against `simImpl` in the random oracle model, from an empty cache. It
returns the guess and the final simulation state. -/
@[expose] def simRun (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (pk : PK) (cStar : C) : ProbComp (M × SimState M C) :=
  (simulateQ (M →ₒ R).romImpl ((simulateQ (simImpl pke pk cStar) (adversary pk cStar)).run
    ([], []))).run' ∅

/-- The OW-CPA adversary of HHK17, Theorem 3.1, against the underlying scheme `pke`. It folds the
adversaries C and D of HHK17, Figure 7, into one. It runs the OW-PCVA adversary against `simImpl`,
answering hash queries with its own lazy random oracle. It then draws an index uniformly from
`Fin (qH + qP + 1)`. An index inside the list of recorded messages returns the message at that
index, as D does. An index past the end of the list returns the adversary's guess, as C does.

`qH` and `qP` are the hash and plaintext-checking query budgets of the adversary. Within them the
list has at most `qH + qP` entries, so the reduction returns each entry, and the guess, with
probability at least `1 / (qH + qP + 1)`. It makes no query to its encryption oracle
(`owCpaReduction_isQueryBoundP_encrypt`). -/
@[expose] def owCpaReduction (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (qH qP : ℕ)
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke)) :
    pke.OW_CPA_Adversary := fun pk c =>
  OracleComp.liftComp (do
    let z ← simRun pke adversary pk c
    let i ← $ᵗ Fin (qH + qP + 1)
    return z.2.1.getD i z.1) (unifSpec + (M →ₒ C))

variable (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)

/-- `owCpaReduction` makes no query to its encryption oracle. -/
theorem owCpaReduction_isQueryBoundP_encrypt (qH qP : ℕ)
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (pk : PK) (c : C) :
    (owCpaReduction pke qH qP adversary pk c).IsQueryBoundP (· matches .inr _) 0 :=
  IsQueryBoundP.liftComp_subSpec (superSpec := unifSpec + (M →ₒ C)) (p := fun _ => False)
    (fun t => by simp [SubSpec.onQuery]) (isQueryBoundP_false _ 0)

/-- The OW-CPA advantage of `owCpaReduction` unfolds to a run of `simRun` on an honest challenge
followed by the index draw. -/
theorem OW_CPA_Advantage_owCpaReduction [SampleableType M] (qH qP : ℕ)
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke)) :
    pke.OW_CPA_Advantage (owCpaReduction pke qH qP adversary) =
      Pr{let ks ← pke.keygen
         let msg ← $ᵗ M
         let r ← $ᵗ R
         let z ← simRun pke adversary ks.1 (pke.encrypt ks.1 msg r)
         let i ← $ᵗ Fin (qH + qP + 1)}[z.2.1.getD i z.1 = msg] := by
  have hsim : ∀ pk c, simulateQ (pke.OW_CPA_queryImpl pk)
      (owCpaReduction pke qH qP adversary pk c) = (do
        let z ← simRun pke adversary pk c
        let i ← $ᵗ Fin (qH + qP + 1)
        return z.2.1.getD i z.1) := by
    intro pk c
    rw [owCpaReduction, AsymmEncAlg.ExplicitCoins.OW_CPA_queryImpl]
    refine (QueryImpl.simulateQ_add_liftComp_left _ _ _).trans ?_
    simp
  rw [AsymmEncAlg.ExplicitCoins.OW_CPA_Advantage, ← prEvent_eq_evalDist_singleton]
  unfold AsymmEncAlg.ExplicitCoins.OW_CPA_Experiment
  simp only [hsim, prEvent_norm, decide_eq_true_eq]

/-- **Index guessing.** Run an adversary within the query budgets against `simImpl`, on an honest
challenge with independent coins. It guesses or records the challenge message with probability at
most `qH + qP + 1` times the OW-CPA advantage of `owCpaReduction`. -/
theorem prEvent_simRun_le_OW_CPA_Advantage [SampleableType M] (qH qP qV : ℕ)
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (hq : OW_PCVA_Adversary.MakesAtMostQueries adversary qH qP qV) :
    Pr{let ks ← pke.keygen
       let msg ← $ᵗ M
       let r ← $ᵗ R
       let z ← simRun pke adversary ks.1 (pke.encrypt ks.1 msg r)}[
        z.1 = msg ∨ msg ∈ z.2.1] ≤
      (qH + qP + 1) * pke.OW_CPA_Advantage (owCpaReduction pke qH qP adversary) := by
  have h := prEvent_or_exists_mem_le_mul_prEvent_getD (q := qH + qP) (do
      let ks ← pke.keygen
      let msg ← $ᵗ M
      let r ← $ᵗ R
      let z ← simRun pke adversary ks.1 (pke.encrypt ks.1 msg r)
      return (decide (z.1 = msg), z.2.1.map (decide <| · = msg))) (fun y hy => by
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
    obtain ⟨ks, -, msg, -, r, -, z, hz, rfl⟩ := hy
    obtain ⟨hH, hP, -⟩ := hq ks.1 (pke.encrypt ks.1 msg r)
    simpa using length_le_of_mem_support_simImpl_run pke _ _ _ qH qP hH hP ([], []) z
      (support_simulateQ_run'_subset _ _ _ hz)) (· = true)
  have hget (msg d : M) (l : List M) (i : ℕ) :
      (l.map (decide <| · = msg)).getD i (decide (d = msg)) = decide (l.getD i d = msg) :=
    l.getD_map d (decide <| · = msg)
  rw [OW_CPA_Advantage_owCpaReduction]
  simpa only [prEvent_norm, hget, decide_eq_true_eq, List.mem_map, exists_exists_and_eq_and,
    exists_eq_right, Nat.cast_add, Nat.cast_one] using h

omit [DecidableEq C] in
/-- A query to the random oracle model caches at most its own input. -/
private lemma cache_of_mem_support_query {t : (oracleSpec M R).Domain} {q : QueryCache M R}
    {z : (oracleSpec M R).Range t × QueryCache M R}
    (hz : z ∈ support ((simulateQ (M →ₒ R).romImpl
      (liftM ((oracleSpec M R).query t) : OracleComp (oracleSpec M R) _)).run q))
    (x : M) (hx : z.2 x ≠ none) : q x ≠ none ∨ t = .inr x := by
  have h := roSim.isCached_of_mem_support_run_apply (by simpa using hz) x
  rw [← Option.isSome_iff_ne_none] at hx ⊢
  simpa [QueryCache.isCached, hx] using h.symm

/-- `validTest` caches only messages of its list. -/
private lemma cache_of_mem_support_validTest (pk : PK) (c : C) (x : M) (L : List M) :
    ∀ q : QueryCache M R,
    ∀ z ∈ support ((simulateQ (M →ₒ R).romImpl (validTest pke pk c L)).run q),
      z.2 x ≠ none → q x ≠ none ∨ x ∈ L := by
  induction L with
  | nil => simp +contextual [validTest]
  | cons a L ih =>
    intro q z hz hx
    simp only [validTest, List.anyM_cons, simulateQ_bind, StateT.run_bind, bind_map_left,
      mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have hy' (h : y.2 x ≠ none) : q x ≠ none ∨ x ∈ a :: L :=
      (cache_of_mem_support_query hy x h).imp_right fun h => by simp_all
    split_ifs at hz
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      exact hy' (by rwa [hz] at hx)
    · exact (ih y.2 z hz hx).elim hy' fun h => .inr (.tail _ h)

/-- One step of `simImpl` in the random oracle model caches only recorded messages, apart from
messages satisfying `p` that were cached before. -/
private lemma simImpl_romImpl_inv (pk : PK) (cStar : C) (p : M → Prop) (t) (s : SimState M C)
    (q : QueryCache M R) (h : ∀ x, q x ≠ none → p x ∨ x ∈ s.1) :
    ∀ z ∈ support ((simulateQ (M →ₒ R).romImpl ((simImpl pke pk cStar t).run s)).run q),
      ∀ x, z.2 x ≠ none → p x ∨ x ∈ z.1.2.1 := by
  intro z hz x hx
  rcases t with (n | msg) | (⟨c, msg⟩ | c)
  · rw [simImpl_run_unif, simulateQ_map, StateT.run_map, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact h x ((cache_of_mem_support_query hy x hx).resolve_right (by simp))
  · rw [simImpl_run_hash, simulateQ_map, StateT.run_map, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rcases cache_of_mem_support_query hy x hx with h' | h'
    · exact (h x h').imp_right (List.mem_append_left _)
    · simp_all
  · rw [simImpl_run_check, simulateQ_map, StateT.run_map, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rcases cache_of_mem_support_query hy x hx with h' | h'
    · exact (h x h').imp_right (List.mem_append_left _)
    · simp_all
  · rw [simImpl_run_valid] at hz
    split_ifs at hz with hc
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact h x hx
    · rw [simulateQ_map, StateT.run_map, support_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact (cache_of_mem_support_validTest pke pk c x s.1 q y hy hx).elim (h x) .inr

/-- Run in the random oracle model, `simImpl` caches only messages that it records, apart from
messages satisfying `p` that were cached at the start. In particular `simRun` caches only
recorded messages. -/
private lemma mem_fst_of_mem_support_simImpl_run (pk : PK) (cStar : C) (p : M → Prop) {α : Type}
    (oa : OracleComp (OW_PCVA_oracleSpec (TTransform (m := OracleComp (oracleSpec M R)) pke)) α)
    (s : SimState M C) (q : QueryCache M R) (h : ∀ x, q x ≠ none → p x ∨ x ∈ s.1)
    {z : (α × SimState M C) × QueryCache M R}
    (hz : z ∈ support ((simulateQ (M →ₒ R).romImpl
      ((simulateQ (simImpl pke pk cStar) oa).run s)).run q)) :
    ∀ x, z.2 x ≠ none → p x ∨ x ∈ z.1.2.1 :=
  simulateQ_run_simulateQ_run_preservesInv (M →ₒ R).romImpl (simImpl pke pk cStar)
    (fun s q => ∀ x, q x ≠ none → p x ∨ x ∈ s.1)
    (fun t s q hsq z hz => simImpl_romImpl_inv pke pk cStar p t s q hsq z hz) oa s q h hz

/-- The adversary run against `simImpl` in the random oracle model, on the challenge for `msg`
whose coins are the random-oracle answer `G(msg)`, as in the real game. -/
@[expose] def programmedRun (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (pk : PK) (msg : M) : ProbComp (M × SimState M C) :=
  (simulateQ (M →ₒ R).romImpl (do
    let r ← (liftM ((oracleSpec M R).query (.inr msg)) : OracleComp (oracleSpec M R) R)
    (simulateQ (simImpl pke pk (pke.encrypt pk msg r)) (adversary pk (pke.encrypt pk msg r))).run
      ([], []))).run' ∅

/-- `programmedRun` draws the challenge coins and starts from the cache that holds them. -/
private lemma programmedRun_eq
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (pk : PK) (msg : M) :
    programmedRun pke adversary pk msg = (do
      let r ← $ᵗ R
      (simulateQ (M →ₒ R).romImpl ((simulateQ (simImpl pke pk (pke.encrypt pk msg r))
        (adversary pk (pke.encrypt pk msg r))).run ([], []))).run'
          ((∅ : QueryCache M R).cacheQuery msg r)) := by
  simp [programmedRun]

/-- Programming the challenge coins can only lower the probability that the adversary guesses or
records the challenge message: until it is recorded, the programmed entry is invisible. -/
private lemma prEvent_cacheQuery_le
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (pk : PK) (c : C) (msg : M) (r : R) :
    Pr{let z ← (simulateQ (M →ₒ R).romImpl ((simulateQ (simImpl pke pk c)
        (adversary pk c)).run ([], []))).run' ((∅ : QueryCache M R).cacheQuery msg r)}[
        z.1 = msg ∨ msg ∈ z.2.1] ≤
      Pr{let z ← (simulateQ (M →ₒ R).romImpl ((simulateQ (simImpl pke pk c)
        (adversary pk c)).run ([], []))).run' ∅}[z.1 = msg ∨ msg ∈ z.2.1] := by
  set Y := (simulateQ (simImpl pke pk c) (adversary pk c)).run ([], [])
  have h1 := roSim.prEvent_run_uncached_le_run_cacheQuery Y msg r
    (fun z => ¬(z.1 = msg ∨ msg ∈ z.2.1)) ∅
  have h2 : Pr{let z ← (simulateQ (M →ₒ R).romImpl Y).run ∅}[
        ¬(z.1.1 = msg ∨ msg ∈ z.1.2.1)] =
      Pr{let z ← (simulateQ (M →ₒ R).romImpl Y).run ∅}[
        ¬(z.1.1 = msg ∨ msg ∈ z.1.2.1) ∧
        z.2 msg = none] := by
    refine prEvent_congr_of_support _ _ _ fun z hz => ⟨fun hn => ⟨hn, ?_⟩, And.left⟩
    by_contra hne
    exact hn (Or.inr
      ((mem_fst_of_mem_support_simImpl_run pke pk c (fun _ => False) _ ([], []) ∅ (by simp) hz
        msg hne).resolve_left id))
  have ha := prEvent_add_prEvent_not_eq_prEvent_true
    ((simulateQ (M →ₒ R).romImpl Y).run ((∅ : QueryCache M R).cacheQuery msg r))
    (fun z => z.1.1 = msg ∨ msg ∈ z.1.2.1)
  have hb := prEvent_add_prEvent_not_eq_prEvent_true ((simulateQ (M →ₒ R).romImpl Y).run ∅)
    (fun z => z.1.1 = msg ∨ msg ∈ z.1.2.1)
  rw [OracleComp.prEvent_true_eq_one] at ha hb
  simp only [StateT.run'_eq, prEvent_norm]
  have hne := ne_top_of_le_ne_top one_ne_top (ha.symm ▸ le_add_self)
  refine ENNReal.le_of_add_le_add_right hne ?_
  rw [ha, ← hb]
  exact add_le_add_right (h2 ▸ h1) _

/-- **Independent challenge coins.** The probability that the adversary guesses or records the
challenge message against `simImpl` does not drop when the challenge coins are replaced by
independent ones. -/
theorem prEvent_programmedRun_le_simRun [SampleableType M]
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke)) :
    Pr{let ks ← pke.keygen
       let msg ← $ᵗ M
       let z ← programmedRun pke adversary ks.1 msg}[z.1 = msg ∨ msg ∈ z.2.1] ≤
      Pr{let ks ← pke.keygen
         let msg ← $ᵗ M
         let r ← $ᵗ R
         let z ← simRun pke adversary ks.1 (pke.encrypt ks.1 msg r)}[
          z.1 = msg ∨ msg ∈ z.2.1] := by
  let : MeasurableSpace (PK × SK) := ⊤
  let : MeasurableSpace M := ⊤
  let : MeasurableSpace R := ⊤
  rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete]
  refine lintegral_mono fun ks ↦ ?_
  rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete]
  refine lintegral_mono fun msg ↦ ?_
  rw [programmedRun_eq]
  refine (prEvent_bind_mono_of_forall_le ($ᵗ R) _
    (fun r => simRun pke adversary ks.1 (pke.encrypt ks.1 msg r)) _ _
    fun r => prEvent_cacheQuery_le pke adversary ks.1 _ msg r).trans_eq ?_
  simp only [prEvent_norm]

/-- **The OW-CPA reduction of HHK17, Theorem 3.1.** Run an adversary within the query budgets
against `simImpl`, on the challenge whose coins are the random-oracle answer. It guesses or records
the challenge message with probability at most `qH + qP + 1` times the OW-CPA advantage of
`owCpaReduction`. The validity budget `qV` plays no role here. -/
theorem prEvent_programmedRun_le_OW_CPA_Advantage [SampleableType M] (qH qP qV : ℕ)
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (hq : OW_PCVA_Adversary.MakesAtMostQueries adversary qH qP qV) :
    Pr{let ks ← pke.keygen
       let msg ← $ᵗ M
       let z ← programmedRun pke adversary ks.1 msg}[z.1 = msg ∨ msg ∈ z.2.1] ≤
      (qH + qP + 1) * pke.OW_CPA_Advantage (owCpaReduction pke qH qP adversary) :=
  (prEvent_programmedRun_le_simRun pke adversary).trans
    (prEvent_simRun_le_OW_CPA_Advantage pke qH qP qV adversary hq)

end reduction

end TTransform
