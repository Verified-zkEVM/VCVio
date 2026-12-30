/-
Copyright (c) 2026 Recep Ertuğrul Ekşi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Recep Ertuğrul Ekşi
-/

module
public import VCVio.CryptoFoundations.FujisakiOkamoto.TTransformHop
public import VCVio.OracleComp.QueryTracking.RandomOracle.AnnotatedRead
import VCVio.OracleComp.SimSemantics.StateT.PreservesInv

/-!
# The OW-PCVA bound for the T transform

This file completes the proof of HHK17, Theorem 3.1, for the T transform in the random oracle
model. `TTransform.OW_PCVA_Advantage_le_programmedRun_add_badRun` bounds the OW-PCVA advantage by
the programmed game plus the probability that `TTransform.badRun` returns `true`. This file bounds
that second term.

The proof reruns the program of `badRun` with each random-oracle read annotated by a set of
guesses at its answer (`OracleComp.AnnotatedRead`). A hash or plaintext-checking read at a message
`m` other than the challenge message guesses the coins under which `m` fails to decrypt. It also
guesses the coins that make a logged validity query valid for `m`, when `m` was not recorded
before that query. The final check reads with the second kind of guesses. Unless a first read hits
its guesses, the decryption bad event does not occur. The guesses cost at most `δk` per recorded
message and `γ` per logged validity query. So the bad event has probability at most
`(qH + qP) * δk + qV * γ` for a key pair whose largest decryption error is `δk`. Averaging over key
pairs with `deltaCorrect` gives the headline bound.

## Main statements

* `TTransform.prEvent_badRun_le`: the bound on the decryption bad event for a fixed key pair.
* `TTransform.OW_PCVA_Advantage_le`: HHK17, Theorem 3.1.
* `TTransform.OW_PCVA_PcoAdvantage_le`: the same bound for the plaintext-checking win condition,
  with one more `δ`.

Query budgets are those of `TTransform.OW_PCVA_Adversary.MakesAtMostQueries`, which counts only
the adversary's own queries.

## References

* [HHK17] D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki-Okamoto
  Transformation*, TCC 2017, [ePrint 2017/604](https://eprint.iacr.org/2017/604), November 2, 2021
  revision: Theorem 3.1.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory OracleComp.AnnotatedRead

namespace TTransform

variable {M PK SK R C : Type} (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)

/-! ## The invariants

A state of the annotated run is a cache, a flag and a payment. -/

section states

variable [DecidableEq M]

/-- A logged validity query `e` is pending at `m` when it decrypts to `m` and `m` was not
recorded before it. -/
private def pendAt (sk : SK) (m : M) (e : C × List M) : Bool :=
  decide (pke.decrypt sk e.1 = some m ∧ m ∉ e.2)

/-- A logged validity query is resolved in `cache` when it decrypts to a message that was not
recorded before it and whose coins are cached. -/
private def resolved (sk : SK) (cache : (M →ₒ R).QueryCache) (e : C × List M) : Bool :=
  match pke.decrypt sk e.1 with
  | none => false
  | some x => !decide (x ∈ e.2) && (cache x).isSome

/-- The decryption bad event has not occurred yet for the cached coins. -/
private def Good (pk : PK) (sk : SK) (msg : M) (s : SimState M C) (cache : (M →ₒ R).QueryCache) :
    Prop :=
  (∀ m ∈ s.1, m ≠ msg → ∀ r, cache m = some r → pke.decrypt sk (pke.encrypt pk m r) = some m) ∧
    ∀ e ∈ s.2, ∀ x, pke.decrypt sk e.1 = some x → x ∉ e.2 → ∀ r, cache x = some r →
      pke.encrypt pk x r ≠ e.1

/-- The invariant of the final check, for the final simulation state `s`. The recorded messages are
cached. The payment is covered by `δk` per recorded message and `γ` per resolved validity query.
Unless the flag is set, `Good` holds. -/
private def FinInv (pk : PK) (sk : SK) (msg : M) (δk γ : ℝ≥0∞) (s : SimState M C)
    (q : (M →ₒ R).QueryCache × Bool × ℝ≥0∞) : Prop :=
  (∀ x ∈ s.1, q.1 x ≠ none) ∧
    q.2.2 ≤ δk * s.1.length + γ * s.2.countP (resolved pke sk q.1) ∧
    (q.2.1 = true ∨ Good pke pk sk msg s q.1)

/-- The invariant of the simulation phase: `FinInv`, and the cache holds the challenge coins
`rStar` and the coins of recorded messages and nothing else. -/
private def SimInv (pk : PK) (sk : SK) (msg : M) (rStar : R) (δk γ : ℝ≥0∞) (s : SimState M C)
    (q : (M →ₒ R).QueryCache × Bool × ℝ≥0∞) : Prop :=
  (∀ x, q.1 x ≠ none → x = msg ∨ x ∈ s.1) ∧ q.1 msg = some rStar ∧ FinInv pke pk sk msg δk γ s q

/-- Caching coins at an uncached `m` resolves every validity query pending at `m`. -/
private lemma countP_resolved_cacheQuery (sk : SK) {cache : (M →ₒ R).QueryCache} {m : M}
    (hm : cache m = none) (u : R) (L : List (C × List M)) :
    L.countP (resolved pke sk cache) + L.countP (pendAt pke sk m) ≤
      L.countP (resolved pke sk (cache.cacheQuery m u)) := by
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [List.countP_cons]
    suffices (if resolved pke sk cache e = true then 1 else 0) +
        (if pendAt pke sk m e = true then 1 else 0) ≤
          if resolved pke sk (cache.cacheQuery m u) e = true then 1 else 0 by omega
    unfold resolved pendAt
    rcases pke.decrypt sk e.1 with _ | x
    · simp
    · by_cases hxm : x = m
      · subst hxm
        by_cases hx : x ∈ e.2 <;> simp [hx, hm]
      · by_cases hx : x ∈ e.2 <;> simp [hx, hxm]

variable {pke} {pk : PK} {sk : SK} {msg : M} {rStar : R} {δk γ : ℝ≥0∞} {s : SimState M C}
  {q : (M →ₒ R).QueryCache × Bool × ℝ≥0∞}

/-- Logging a validity query on a ciphertext other than the challenge keeps the invariant. -/
private lemma SimInv.log {c : C} (h : SimInv pke pk sk msg rStar δk γ s q)
    (hc : c ≠ pke.encrypt pk msg rStar) :
    SimInv pke pk sk msg rStar δk γ (s.1, s.2 ++ [(c, s.1)]) q := by
  obtain ⟨ha, hc', hb, hd, he⟩ := h
  refine ⟨ha, hc', hb, hd.trans ?_,
    he.imp_right fun ⟨g₁, g₂⟩ => ⟨g₁, fun e he' x hx hxe r hr => ?_⟩⟩
  · simp only [List.countP_append]
    gcongr
    exact le_self_add
  · rcases List.mem_append.mp he' with he' | he'
    · exact g₂ e he' x hx hxe r hr
    · obtain rfl := List.mem_singleton.mp he'
      obtain rfl := (ha x (by simp [hr])).resolve_right hxe
      obtain rfl : rStar = r := by simpa [hc'] using hr
      exact hc.symm

/-- Recording a message whose coins are cached keeps the invariant. -/
private lemma SimInv.record_of_warm {m : M} (h : SimInv pke pk sk msg rStar δk γ s q)
    (hm : q.1 m ≠ none) : SimInv pke pk sk msg rStar δk γ (s.1 ++ [m], s.2) q := by
  obtain ⟨ha, hc, hb, hd, he⟩ := h
  refine ⟨fun x hx => (ha x hx).imp_right (List.mem_append_left _), hc, fun x hx => ?_,
    hd.trans ?_, he.imp_right fun ⟨g₁, g₂⟩ => ⟨fun x hx hne => ?_, g₂⟩⟩
  · exact (List.mem_append.mp hx).elim (hb x) fun h => List.mem_singleton.mp h ▸ hm
  · gcongr
    simp
  · refine g₁ x ((List.mem_append.mp hx).elim id fun h => ?_) hne
    obtain rfl := List.mem_singleton.mp h
    exact (ha x hm).resolve_left hne

/-! ## The guesses -/

variable (pke pk sk) [DecidableEq C] [Fintype R]

/-- The coins under which `m` encrypts to `c`. -/
private def preSet (m : M) (c : C) : Finset R :=
  Finset.univ.filter fun r => pke.encrypt pk m r = c

/-- The coins under which the encryption of `m` fails to decrypt to `m`. -/
private def badSet (m : M) : Finset R :=
  Finset.univ.filter fun r => pke.decrypt sk (pke.encrypt pk m r) ≠ some m

variable [DecidableEq R]

/-- The coins at `m` that make a logged validity query of `L` pending at `m` valid. -/
private def pendSet (L : List (C × List M)) (m : M) : Finset R :=
  (L.filter (pendAt pke sk m)).toFinset.biUnion fun e => preSet pke pk m e.1

/-- The guesses of a hash or plaintext-checking read at `m` in the state `s`. -/
private def guessSet (msg : M) (s : SimState M C) (m : M) : Finset R :=
  (if m = msg then ∅ else badSet pke pk sk m) ∪ pendSet pke pk sk s.2 m

/-- Coins that make a pending validity query of `L` valid lie in `pendSet`. -/
private lemma mem_pendSet {L : List (C × List M)} {m : M} {e : C × List M} (he : e ∈ L)
    (hd : pke.decrypt sk e.1 = some m) (hm : m ∉ e.2) {r : R} (hr : pke.encrypt pk m r = e.1) :
    r ∈ pendSet pke pk sk L m := by
  rw [pendSet, Finset.mem_biUnion]
  exact ⟨e, by simp [pendAt, he, hd, hm], by simp [preSet, hr]⟩

/-- For a `γ`-spread scheme, `pendSet` holds a fraction of at most `γ` of the coins per pending
validity query. -/
private lemma card_pendSet_div_le {γ : ℝ≥0∞}
    (hγ : ∀ m c, ((preSet pke pk m c).card : ℝ≥0∞) / Nat.card R ≤ γ)
    (L : List (C × List M)) (m : M) :
    ((pendSet pke pk sk L m).card : ℝ≥0∞) / Nat.card R ≤ γ * L.countP (pendAt pke sk m) := by
  calc ((pendSet pke pk sk L m).card : ℝ≥0∞) / Nat.card R
      ≤ ∑ e ∈ (L.filter (pendAt pke sk m)).toFinset,
          ((preSet pke pk m e.1).card : ℝ≥0∞) / Nat.card R := by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        gcongr
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ γ * (L.filter (pendAt pke sk m)).toFinset.card := by
        rw [mul_comm, ← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ fun e _ => hγ m e.1
    _ ≤ γ * L.countP (pendAt pke sk m) := by
        rw [List.countP_eq_length_filter]
        gcongr
        exact List.toFinset_card_le _

variable {pke pk sk}

/-- **A cold read.** Reading fresh coins `u` at an uncached `m` and then recording the messages `K`,
each of them `m`, keeps `FinInv`. The guesses are `pendSet` and a set `B` that holds a fraction of
at most `δk` of the coins per message of `K`. If `u` makes a message of `K` other than `msg`
decrypt wrongly, then `u ∈ B`. -/
private lemma FinInv.cacheQuery {m : M} {K : List M} {B : Finset R}
    (h : FinInv pke pk sk msg δk γ s q) (hm : q.1 m = none) (u : R)
    (hγ : ∀ m c, ((preSet pke pk m c).card : ℝ≥0∞) / Nat.card R ≤ γ)
    (hK : ∀ x ∈ K, x = m) (hcard : (B.card : ℝ≥0∞) / Nat.card R ≤ δk * K.length)
    (hB : ∀ x ∈ K, x ≠ msg → pke.decrypt sk (pke.encrypt pk x u) ≠ some x → u ∈ B) :
    FinInv pke pk sk msg δk γ (s.1 ++ K, s.2)
      (q.1.cacheQuery m u, q.2.1 || decide (u ∈ B ∪ pendSet pke pk sk s.2 m),
        q.2.2 + ((B ∪ pendSet pke pk sk s.2 m).card : ℝ≥0∞) / Nat.card R) := by
  obtain ⟨hb, hd, he⟩ := h
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · have hxm : x ≠ m := fun h => hb x hx (h ▸ hm)
      simpa [hxm] using hb x hx
    · obtain rfl := hK x hx
      simp
  · calc q.2.2 + ((B ∪ pendSet pke pk sk s.2 m).card : ℝ≥0∞) / Nat.card R
        ≤ (δk * s.1.length + γ * s.2.countP (resolved pke sk q.1)) +
            (δk * K.length + γ * s.2.countP (pendAt pke sk m)) := by
          refine add_le_add hd (le_trans ?_ (add_le_add hcard
            (card_pendSet_div_le pke pk sk hγ s.2 m)))
          rw [← ENNReal.add_div]
          gcongr
          exact_mod_cast Finset.card_union_le _ _
      _ = δk * ((s.1 ++ K).length : ℝ≥0∞) + γ * ((s.2.countP (resolved pke sk q.1) +
            s.2.countP (pendAt pke sk m) : ℕ) : ℝ≥0∞) := by
          push_cast [List.length_append]
          ring
      _ ≤ _ := by
          gcongr
          exact countP_resolved_cacheQuery pke sk hm u s.2
  · simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc]
    refine he.imp_right fun ⟨g₁, g₂⟩ => or_iff_not_imp_left.mpr fun hu => ?_
    rw [Finset.mem_union, not_or] at hu
    refine ⟨fun x hx hne r hr => ?_, fun e he x hx hxe r hr henc => ?_⟩ <;>
      by_cases hxm : x = m
    · subst hxm
      obtain rfl : u = r := by simpa using hr
      by_contra hbad
      exact hu.1 (hB x ((List.mem_append.mp hx).resolve_left fun h => hb x h hm) hne hbad)
    · rw [QueryCache.cacheQuery_of_ne _ _ hxm] at hr
      exact g₁ x ((List.mem_append.mp hx).resolve_right fun h => hxm (hK x h)) hne r hr
    · subst hxm
      obtain rfl : u = r := by simpa using hr
      exact hu.2 (mem_pendSet pke pk sk he hx hxe henc)
    · rw [QueryCache.cacheQuery_of_ne _ _ hxm] at hr
      exact g₂ e he x hx hxe r hr henc

/-- Recording a message `m` with fresh coins, read with the guesses `guessSet`, keeps the
invariant. -/
private lemma SimInv.record_of_cold {m : M} (h : SimInv pke pk sk msg rStar δk γ s q)
    (hm : q.1 m = none) (u : R)
    (hδ : ∀ m, ((badSet pke pk sk m).card : ℝ≥0∞) / Nat.card R ≤ δk)
    (hγ : ∀ m c, ((preSet pke pk m c).card : ℝ≥0∞) / Nat.card R ≤ γ) :
    SimInv pke pk sk msg rStar δk γ (s.1 ++ [m], s.2)
      (q.1.cacheQuery m u, q.2.1 || decide (u ∈ guessSet pke pk sk msg s m),
        q.2.2 + ((guessSet pke pk sk msg s m).card : ℝ≥0∞) / Nat.card R) := by
  obtain ⟨ha, hc, h⟩ := h
  have hmsg : msg ≠ m := by
    rintro rfl
    simp [hm] at hc
  refine ⟨fun x hx => ?_, by simpa [hmsg] using hc,
    h.cacheQuery hm u hγ (by simp) (by simpa [hmsg.symm] using hδ m) (by simp +contextual [badSet])⟩
  by_cases hxm : x = m
  · simp [hxm]
  · exact (ha x (by simpa [hxm] using hx)).imp_right (List.mem_append_left _)

end states

/-! ## The programs with annotated reads -/

section programs

/-- Uniform sampling beside annotated reads of the random oracle `M →ₒ R`. -/
private abbrev annOracleSpec (M R : Type) := unifSpec + annSpec (fun _ : M => R)

/-- Read the random oracle at `m` with the guesses `Y`. -/
private def annRead (m : M) (Y : Finset R) : OracleComp (annOracleSpec M R) R :=
  liftM ((annOracleSpec M R).query (.inr ⟨m, Y⟩))

/-- Dropping the annotation of a read gives the plain random-oracle query. -/
private lemma simulateQ_forget_annRead (m : M) (Y : Finset R) :
    simulateQ (forget (fun _ : M => R) unifSpec) (annRead m Y) =
      (liftM ((oracleSpec M R).query (.inr m)) : OracleComp (oracleSpec M R) R) := by
  simp [annRead]

variable [DecidableEq M] [DecidableEq C] [Fintype R] [DecidableEq R]

/-- `simImpl` with annotated reads of the random oracle. A hash or plaintext-checking query on `m`
records `m` and reads its coins with the guesses `guessSet` of the state before the query. A
validity query reads the coins of the recorded messages with no guesses. -/
private def simAnn (pk : PK) (sk : SK) (msg : M) (cStar : C) :
    QueryImpl (OW_PCVA_oracleSpec (TTransform (m := OracleComp (oracleSpec M R)) pke))
      (StateT (SimState M C) (OracleComp (annOracleSpec M R))) :=
  let unifImpl : QueryImpl unifSpec (StateT (SimState M C) (OracleComp (annOracleSpec M R))) :=
    ⟨fun n => liftM ((annOracleSpec M R).query (.inl n))⟩
  let hashImpl : QueryImpl (M →ₒ R) (StateT (SimState M C) (OracleComp (annOracleSpec M R))) :=
    ⟨fun m => do
      let s ← get
      set (s.1 ++ [m], s.2)
      liftM (annRead m (guessSet pke pk sk msg s m))⟩
  let checkImpl : QueryImpl ((C × M) →ₒ Bool)
      (StateT (SimState M C) (OracleComp (annOracleSpec M R))) := ⟨fun (c, m) => do
    let s ← get
    set (s.1 ++ [m], s.2)
    let r ← liftM (annRead m (guessSet pke pk sk msg s m))
    return decide (pke.encrypt pk m r = c)⟩
  let validImpl : QueryImpl (C →ₒ Bool)
      (StateT (SimState M C) (OracleComp (annOracleSpec M R))) := ⟨fun c =>
    if c = cStar then return false else do
      let s ← get
      set (s.1, s.2 ++ [(c, s.1)])
      liftM (s.1.anyM (m := OracleComp (annOracleSpec M R)) fun m =>
        (fun r => decide (pke.encrypt pk m r = c)) <$> annRead m ∅)⟩
  (unifImpl + hashImpl) + (checkImpl + validImpl)

/-- `simAnn` forwards a uniform query. -/
private lemma simAnn_run_unif (pk : PK) (sk : SK) (msg : M) (cStar : C) (s : SimState M C) (n : ℕ) :
    (simAnn pke pk sk msg cStar (.inl (.inl n))).run s =
      (fun u => (u, s)) <$> liftM ((annOracleSpec M R).query (.inl n)) := by
  simp [simAnn]

/-- `simAnn` records the message of a hash query and reads its coins with the guesses `guessSet`. -/
private lemma simAnn_run_hash (pk : PK) (sk : SK) (msg : M) (cStar : C) (s : SimState M C) (m : M) :
    (simAnn pke pk sk msg cStar (.inl (.inr m))).run s =
      (fun u => (u, (s.1 ++ [m], s.2))) <$> annRead m (guessSet pke pk sk msg s m) := by
  simp [simAnn]

/-- `simAnn` records the message of a plaintext-checking query and answers it by re-encryption,
reading the coins with the guesses `guessSet`. -/
private lemma simAnn_run_check (pk : PK) (sk : SK) (msg : M) (cStar : C) (s : SimState M C) (c : C)
    (m : M) :
    (simAnn pke pk sk msg cStar (.inr (.inl (c, m)))).run s =
      (fun u => (decide (pke.encrypt pk m u = c), (s.1 ++ [m], s.2))) <$>
        annRead m (guessSet pke pk sk msg s m) := by
  simp [simAnn]

/-- `simAnn` refuses the challenge; on another ciphertext it logs it and searches the recorded
messages with unannotated reads. -/
private lemma simAnn_run_valid (pk : PK) (sk : SK) (msg : M) (cStar : C) (s : SimState M C)
    (c : C) :
    (simAnn pke pk sk msg cStar (.inr (.inr c))).run s =
      if c = cStar then pure (false, s) else
        (fun b => (b, (s.1, s.2 ++ [(c, s.1)]))) <$>
          s.1.anyM (fun m => (fun r => decide (pke.encrypt pk m r = c)) <$> annRead m ∅) := by
  by_cases hc : c = cStar <;> simp [simAnn, hc]

/-- The first test of `annCheck`: whether the recorded message `m`, other than `msg`, fails to
decrypt under its coins. -/
private def annCheckOne (pk : PK) (sk : SK) (msg : M) (m : M) :
    OracleComp (annOracleSpec M R) Bool :=
  if m = msg then pure false else
    (fun r => decide (pke.decrypt sk (pke.encrypt pk m r) ≠ some m)) <$> annRead m ∅

/-- The second test of `annCheck`: whether the logged validity query `e` is valid for a message
not recorded before it. The read carries the guesses `pendSet` for the log `L`. -/
private def annCheckTwo (pk : PK) (sk : SK) (L : List (C × List M)) (e : C × List M) :
    OracleComp (annOracleSpec M R) Bool :=
  match pke.decrypt sk e.1 with
  | none => pure false
  | some x => if x ∈ e.2 then pure false else
    (fun r => decide (pke.encrypt pk x r = e.1)) <$> annRead x (pendSet pke pk sk L x)

/-- `badCheck` with annotated reads. -/
private def annCheck (pk : PK) (sk : SK) (msg : M) (s : SimState M C) :
    OracleComp (annOracleSpec M R) Bool := do
  let b₁ ← s.1.anyM (annCheckOne pke pk sk msg)
  let b₂ ← s.2.anyM (annCheckTwo pke pk sk s.2)
  return b₁ || b₂

/-- Dropping the annotations of `simAnn` gives `simImpl`. -/
private lemma forget_mapStateTBase_simAnn (pk : PK) (sk : SK) (msg : M) (cStar : C) :
    (forget (fun _ : M => R) unifSpec).mapStateTBase (simAnn pke pk sk msg cStar) =
      simImpl pke pk cStar := by
  ext t s : 2
  change simulateQ _ ((simAnn pke pk sk msg cStar t).run s) = _
  rcases t with (n | m) | (⟨c, m⟩ | c)
  · simp [simAnn, simImpl]
  · simp [simAnn, simImpl, simulateQ_forget_annRead]
  · simp [simAnn, simImpl, simulateQ_forget_annRead]
  · by_cases hc : c = cStar
    · simp [simAnn, simImpl, hc]
    · simp [simAnn, simImpl, hc, simulateQ_list_anyM, simulateQ_forget_annRead]

/-- Dropping the annotations of `annCheck` gives `badCheck`. -/
private lemma simulateQ_forget_annCheck (pk : PK) (sk : SK) (msg : M) (s : SimState M C) :
    simulateQ (forget (fun _ : M => R) unifSpec) (annCheck pke pk sk msg s) =
      badCheck pke pk sk msg s := by
  simp only [annCheck, badCheck, simulateQ_bind, simulateQ_list_anyM, simulateQ_pure]
  congr 1
  · congr 1
    funext m
    unfold annCheckOne
    split_ifs <;> simp [simulateQ_forget_annRead]
  · funext b₁
    congr 1
    · congr 1
      funext e
      unfold annCheckTwo
      rcases pke.decrypt sk e.1 with _ | x
      · simp
      · dsimp only
        split_ifs <;> simp [simulateQ_forget_annRead]

/-- The program of `badRun`, also returning the final simulation state. -/
private def badProg
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (ks : PK × SK) (msg : M) : OracleComp (oracleSpec M R) (Bool × SimState M C) := do
  let r ← (liftM ((oracleSpec M R).query (.inr msg)) : OracleComp (oracleSpec M R) R)
  let z ← (simulateQ (simImpl pke ks.1 (pke.encrypt ks.1 msg r))
    (adversary ks.1 (pke.encrypt ks.1 msg r))).run ([], [])
  let b ← badCheck pke ks.1 ks.2 msg z.2
  return (b, z.2)

/-- `badProg` with annotated reads. -/
private def annProg
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (ks : PK × SK) (msg : M) : OracleComp (annOracleSpec M R) (Bool × SimState M C) := do
  let r ← annRead msg ∅
  let z ← (simulateQ (simAnn pke ks.1 ks.2 msg (pke.encrypt ks.1 msg r))
    (adversary ks.1 (pke.encrypt ks.1 msg r))).run ([], [])
  let b ← annCheck pke ks.1 ks.2 msg z.2
  return (b, z.2)

/-- Dropping the annotations of `annProg` gives `badProg`. -/
private lemma simulateQ_forget_annProg
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (ks : PK × SK) (msg : M) :
    simulateQ (forget (fun _ : M => R) unifSpec) (annProg pke adversary ks msg) =
      badProg pke adversary ks msg := by
  simp only [annProg, badProg, simulateQ_bind, simulateQ_forget_annRead,
    QueryImpl.simulateQ_mapStateTBase_run, forget_mapStateTBase_simAnn,
    simulateQ_forget_annCheck, simulateQ_pure]

end programs

/-! ## Runs against the lazy random oracle -/

section run

variable [DecidableEq M] [DecidableEq R] [SampleableType R]

/-- The handler of annotated reads with uniform sampling beside them. -/
private noncomputable abbrev annH : QueryImpl (annOracleSpec M R)
    (StateT ((M →ₒ R).QueryCache × Bool × ℝ≥0∞) ProbComp) :=
  annImpl (fun _ : M => R) unifSpec (QueryImpl.ofLift unifSpec ProbComp)

/-- A read against `annH` is warm or cold. A warm read returns the cached coins and leaves the
state unchanged. A cold read caches fresh coins, sets the flag if they lie in the guesses and pays
their fraction. -/
private lemma support_run_annRead {m : M} {Y : Finset R} {q : (M →ₒ R).QueryCache × Bool × ℝ≥0∞}
    {z : R × (M →ₒ R).QueryCache × Bool × ℝ≥0∞}
    (hz : z ∈ support ((simulateQ annH (annRead m Y)).run q)) :
    (q.1 m = some z.1 ∧ z.2 = q) ∨
      (q.1 m = none ∧ z.2 = (q.1.cacheQuery m z.1, q.2.1 || decide (z.1 ∈ Y),
        q.2.2 + (Y.card : ℝ≥0∞) / Nat.card R)) := by
  rw [annRead, simulateQ_spec_query] at hz
  exact mem_support_annImpl_inr_run (R := fun _ : M => R) (QueryImpl.ofLift unifSpec ProbComp)
    ⟨m, Y⟩ hz

/-- A mapped read of cached coins returns their image and leaves the state unchanged. -/
private lemma support_run_map_annRead_of_warm {β : Type} {m : M} {Y : Finset R} {g : R → β}
    {q : (M →ₒ R).QueryCache × Bool × ℝ≥0∞} (hm : q.1 m ≠ none)
    {z : β × (M →ₒ R).QueryCache × Bool × ℝ≥0∞}
    (hz : z ∈ support ((simulateQ annH (g <$> annRead m Y)).run q)) :
    ∃ v, q.1 m = some v ∧ z = (g v, q) := by
  rw [simulateQ_map, StateT.run_map, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨h₁, h₂⟩ := (support_run_annRead hw).resolve_right fun h => hm h.1
  exact ⟨w.1, h₁, by rw [← h₂]⟩

/-- **Invariants of `List.anyM`.** A property of the current answer and the state holds at the end
of `L.anyM f` if it holds at the start, for the answer `false`, and each test keeps it. -/
private lemma support_run_anyM {α : Type} {f : α → OracleComp (annOracleSpec M R) Bool}
    {I : Bool → (M →ₒ R).QueryCache × Bool × ℝ≥0∞ → Prop} (L : List α)
    (hf : ∀ a ∈ L, ∀ q, I false q → ∀ y ∈ support ((simulateQ annH (f a)).run q), I y.1 y.2) :
    ∀ q, I false q → ∀ z ∈ support ((simulateQ annH (L.anyM f)).run q), I z.1 z.2 := by
  induction L with
  | nil => simp +contextual
  | cons a L ih =>
    intro q hq z hz
    simp only [List.anyM_cons, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨⟨b, q'⟩, hy, hz⟩ := hz
    have hy := hf a (by simp) q hq _ hy
    cases b
    · exact ih (fun a ha => hf a (by simp [ha])) q' hy z hz
    · obtain rfl : z = (true, q') := by simpa using hz
      exact hy

variable {pke} {pk : PK} {sk : SK} {msg : M} {rStar : R} {δk γ : ℝ≥0∞} {s : SimState M C}
  {q : (M →ₒ R).QueryCache × Bool × ℝ≥0∞}

/-- A first test of the final check leaves the state unchanged, and returns `true` only if the
flag is set. -/
private lemma FinInv.of_annCheckOne (h : FinInv pke pk sk msg δk γ s q) {m : M} (hm : m ∈ s.1)
    {y : Bool × (M →ₒ R).QueryCache × Bool × ℝ≥0∞}
    (hy : y ∈ support ((simulateQ annH (annCheckOne pke pk sk msg m)).run q)) :
    y.2 = q ∧ (y.1 = true → q.2.1 = true) := by
  unfold TTransform.annCheckOne at hy
  split_ifs at hy with hne
  · obtain rfl : y = (false, q) := by simpa using hy
    simp
  · obtain ⟨v, hv, rfl⟩ := support_run_map_annRead_of_warm (h.1 m hm) hy
    exact ⟨rfl, fun hbad => h.2.2.resolve_right fun g => by simp [g.1 m hm hne v hv] at hbad⟩

variable [DecidableEq C] [Fintype R]

/-- Discarding the flag and the payment from the annotated run gives `badProg` in the random oracle
model. -/
private lemma map_run_annProg
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (ks : PK × SK) (msg : M) :
    Prod.map id Prod.fst <$> (simulateQ annH (annProg pke adversary ks msg)).run (∅, false, 0) =
      (simulateQ (M →ₒ R).romImpl (badProg pke adversary ks msg)).run ∅ := by
  rw [map_run_simulateQ_annImpl, lazyImpl_ofLift_unifSpec, simulateQ_forget_annProg]

/-- A read with the guesses `guessSet`, followed by recording its message, keeps the invariant. -/
private lemma SimInv.read (hδ : ∀ m, ((badSet pke pk sk m).card : ℝ≥0∞) / Nat.card R ≤ δk)
    (hγ : ∀ m c, ((preSet pke pk m c).card : ℝ≥0∞) / Nat.card R ≤ γ) {m : M}
    (h : SimInv pke pk sk msg rStar δk γ s q) {z : R × (M →ₒ R).QueryCache × Bool × ℝ≥0∞}
    (hz : z ∈ support ((simulateQ annH (annRead m (guessSet pke pk sk msg s m))).run q)) :
    SimInv pke pk sk msg rStar δk γ (s.1 ++ [m], s.2) z.2 := by
  rcases support_run_annRead hz with ⟨hw, hz⟩ | ⟨hc, hz⟩ <;> rw [hz]
  · exact h.record_of_warm (by simp [hw])
  · exact h.record_of_cold hc z.1 hδ hγ

/-- One step of `simAnn`, run against `annH`, keeps `SimInv`. -/
private lemma SimInv.step (hδ : ∀ m, ((badSet pke pk sk m).card : ℝ≥0∞) / Nat.card R ≤ δk)
    (hγ : ∀ m c, ((preSet pke pk m c).card : ℝ≥0∞) / Nat.card R ≤ γ) (t) (s : SimState M C)
    (q : (M →ₒ R).QueryCache × Bool × ℝ≥0∞) (h : SimInv pke pk sk msg rStar δk γ s q) :
    ∀ z ∈ support ((simulateQ annH
      ((simAnn pke pk sk msg (pke.encrypt pk msg rStar) t).run s)).run q),
      SimInv pke pk sk msg rStar δk γ z.1.2 z.2 := by
  intro z hz
  rcases t with (n | m) | (⟨c, m⟩ | c)
  · rw [simAnn_run_unif, simulateQ_map, StateT.run_map, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨cache, fp⟩ := q
    rw [simulateQ_spec_query, annImpl_inl_run, support_map] at hy
    obtain ⟨u, -, rfl⟩ := hy
    exact h
  · rw [simAnn_run_hash, simulateQ_map, StateT.run_map, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact h.read hδ hγ hy
  · rw [simAnn_run_check, simulateQ_map, StateT.run_map, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact h.read hδ hγ hy
  · rw [simAnn_run_valid] at hz
    split_ifs at hz with hc
    · obtain rfl : z = ((false, s), q) := by simpa using hz
      exact h
    · rw [simulateQ_map, StateT.run_map, support_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      have hy : y.2 = q := support_run_anyM (I := fun _ q' => q' = q) s.1 (fun m hm _ hq w hw => by
        subst hq
        obtain ⟨v, -, rfl⟩ := support_run_map_annRead_of_warm (h.2.2.1 m hm) hw
        rfl) q rfl y hy
      rw [hy]
      exact h.log hc

/-- A second test of the final check keeps `FinInv` and never clears the flag, and sets it when it
returns `true`. -/
private lemma FinInv.of_annCheckTwo
    (hγ : ∀ m c, ((preSet pke pk m c).card : ℝ≥0∞) / Nat.card R ≤ γ)
    (h : FinInv pke pk sk msg δk γ s q) {e : C × List M} (he : e ∈ s.2)
    {y : Bool × (M →ₒ R).QueryCache × Bool × ℝ≥0∞}
    (hy : y ∈ support ((simulateQ annH (annCheckTwo pke pk sk s.2 e)).run q)) :
    FinInv pke pk sk msg δk γ s y.2 ∧ (q.2.1 = true ∨ y.1 = true → y.2.2.1 = true) := by
  unfold TTransform.annCheckTwo at hy
  rcases hdec : pke.decrypt sk e.1 with _ | x <;> simp only [hdec] at hy
  · obtain rfl : y = (false, q) := by simpa using hy
    simpa using h
  split_ifs at hy with hx
  · obtain rfl : y = (false, q) := by simpa using hy
    simpa using h
  rw [simulateQ_map, StateT.run_map, support_map] at hy
  obtain ⟨w, hw, rfl⟩ := hy
  rcases support_run_annRead hw with ⟨hv, hw⟩ | ⟨hc, hw⟩ <;> simp only [hw, decide_eq_true_eq]
  · exact ⟨h, Or.rec id fun hres => h.2.2.resolve_right fun g => g.2 e he x hdec hx w.1 hv hres⟩
  · refine ⟨by simpa using h.cacheQuery (K := []) (B := ∅) hc w.1 hγ, ?_⟩
    rintro (hf | hres)
    · simp [hf]
    · simp [mem_pendSet pke pk sk he hdec hx hres]

/-- The final check: it returns `true` only with the flag set, and the payment is at most `δk`
per recorded message plus `γ` per logged validity query. -/
private lemma FinInv.of_annCheck
    (hγ : ∀ m c, ((preSet pke pk m c).card : ℝ≥0∞) / Nat.card R ≤ γ)
    (h : FinInv pke pk sk msg δk γ s q) {z : Bool × (M →ₒ R).QueryCache × Bool × ℝ≥0∞}
    (hz : z ∈ support ((simulateQ annH (annCheck pke pk sk msg s)).run q)) :
    (z.1 = true → z.2.2.1 = true) ∧ z.2.2.2 ≤ δk * s.1.length + γ * s.2.length := by
  unfold TTransform.annCheck at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
    StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hz
  obtain ⟨hq, h₁⟩ := support_run_anyM (I := fun b q' => q' = q ∧ (b = true → q.2.1 = true)) s.1
    (fun m hm _ hq' y hy => h.of_annCheckOne hm (hq'.1 ▸ hy)) q (by simp) y₁ hy₁
  rw [hq] at hy₂
  obtain ⟨h₂, h₃⟩ := support_run_anyM (I := fun b q' => FinInv pke pk sk msg δk γ s q' ∧
      (y₁.1 = true ∨ b = true → q'.2.1 = true)) s.2 (fun e he q' hq' y hy => by
    obtain ⟨h₃, h₄⟩ := hq'.1.of_annCheckTwo hγ he hy
    exact ⟨h₃, fun hb => h₄ (hb.imp_left fun hb => hq'.2 (.inl hb))⟩)
    q ⟨h, by simpa using h₁⟩ y₂ hy₂
  refine ⟨by simpa using h₃, h₂.2.1.trans ?_⟩
  gcongr
  exact List.countP_le_length

/-- On the support of the annotated run, a `true` result sets the flag, and the payment is at
most `δk` per recorded message plus `γ` per logged validity query. -/
private lemma support_run_annProg
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (ks : PK × SK) (msg : M)
    (hδ : ∀ m, ((badSet pke ks.1 ks.2 m).card : ℝ≥0∞) / Nat.card R ≤ δk)
    (hγ : ∀ m c, ((preSet pke ks.1 m c).card : ℝ≥0∞) / Nat.card R ≤ γ)
    {z : (Bool × SimState M C) × (M →ₒ R).QueryCache × Bool × ℝ≥0∞}
    (hz : z ∈ support ((simulateQ annH (annProg pke adversary ks msg)).run (∅, false, 0))) :
    (z.1.1 = true → z.2.2.1 = true) ∧
      z.2.2.2 ≤ δk * z.1.2.1.length + γ * z.1.2.2.length := by
  unfold annProg at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
    StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨y₀, hy₀, y₁, hy₁, y₂, hy₂, rfl⟩ := hz
  obtain ⟨-, hy₀⟩ := (support_run_annRead hy₀).resolve_left (by simp)
  have hinit : SimInv pke ks.1 ks.2 msg y₀.1 δk γ ([], []) y₀.2 := by
    rw [hy₀]
    refine ⟨fun x hx => .inl ?_, by simp, by simp, by simp, .inr ⟨by simp, by simp⟩⟩
    by_contra hxm
    simp [hxm] at hx
  exact FinInv.of_annCheck hγ (simulateQ_run_simulateQ_run_preservesInv annH
    (simAnn pke ks.1 ks.2 msg (pke.encrypt ks.1 msg y₀.1)) (SimInv pke ks.1 ks.2 msg y₀.1 δk γ)
    (SimInv.step hδ hγ) _ _ _ hinit hy₁).2.2 hy₂

end run

/-! ## The bounds -/

variable [DecidableEq M] [DecidableEq C] [SampleableType R]

/-- `badRun` is the first component of `badProg` in the random oracle model. -/
private lemma badRun_eq
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (ks : PK × SK) (msg : M) :
    badRun pke adversary ks msg =
      Prod.fst <$> (simulateQ (M →ₒ R).romImpl (badProg pke adversary ks msg)).run' ∅ := by
  have h : (do
      let r ← (liftM ((oracleSpec M R).query (.inr msg)) : OracleComp (oracleSpec M R) R)
      let z ← (simulateQ (simImpl pke ks.1 (pke.encrypt ks.1 msg r))
        (adversary ks.1 (pke.encrypt ks.1 msg r))).run ([], [])
      badCheck pke ks.1 ks.2 msg z.2) = Prod.fst <$> badProg pke adversary ks msg := by
    simp only [badProg, map_bind, map_pure, bind_pure]
  rw [badRun, h, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map, StateT.run'_eq,
    Functor.map_map]

/-- **The decryption bad event.** Fix a key pair for which decryption fails on every plaintext with
probability at most `δk` over the coins, and every ciphertext of a plaintext occurs with
probability at most `γ`. Then `badRun` returns `true` with probability at most
`(qH + qP) * δk + qV * γ`. -/
theorem prEvent_badRun_le (qH qP qV : ℕ)
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (hq : OW_PCVA_Adversary.MakesAtMostQueries adversary qH qP qV) {δk γ : ℝ≥0∞}
    (ks : PK × SK) (msg : M)
    (hδ : ∀ m, Pr{let r ← $ᵗ R}[pke.decrypt ks.2 (pke.encrypt ks.1 m r) ≠ some m] ≤ δk)
    (hγ : ∀ m c, Pr{let r ← $ᵗ R}[pke.encrypt ks.1 m r = c] ≤ γ) :
    Pr{let b ← badRun pke adversary ks msg}[b = true] ≤ (qH + qP) * δk + qV * γ := by
  classical
  let := Fintype.ofFinite R
  have hδ' : ∀ m, ((badSet pke ks.1 ks.2 m).card : ℝ≥0∞) / Nat.card R ≤ δk := fun m => by
    refine le_trans (le_of_eq ?_) (hδ m)
    rw [SampleableType.prEvent_uniformSample, Nat.card_eq_fintype_card, badSet]
  have hγ' : ∀ m c, ((preSet pke ks.1 m c).card : ℝ≥0∞) / Nat.card R ≤ γ := fun m c => by
    refine le_trans (le_of_eq ?_) (hγ m c)
    rw [SampleableType.prEvent_uniformSample, Nat.card_eq_fintype_card, preSet]
  set W := (simulateQ annH (annProg pke adversary ks msg)).run (∅, false, 0) with hW
  have hlen : ∀ z ∈ support W, z.1.2.1.length ≤ qH + qP ∧ z.1.2.2.length ≤ qV := by
    intro z hz
    have hz' : z.1 ∈
        support ((simulateQ (M →ₒ R).romImpl (badProg pke adversary ks msg)).run' ∅) := by
      rw [StateT.run'_eq, ← map_run_annProg, Functor.map_map, support_map]
      exact ⟨z, hz, rfl⟩
    have hz'' := support_simulateQ_run'_subset _ _ _ hz'
    simp only [badProg, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz''
    obtain ⟨r, -, y, hy, b, -, hzb⟩ := hz''
    rw [hzb]
    obtain ⟨hH, hP, hV⟩ := hq ks.1 (pke.encrypt ks.1 msg r)
    exact ⟨by simpa using
        length_le_of_mem_support_simImpl_run pke ks.1 _ _ qH qP hH hP ([], []) y hy,
      by simpa using length_snd_le_of_mem_support_simImpl_run pke ks.1 _ _ qV hV ([], []) y hy⟩
  calc Pr{let b ← badRun pke adversary ks msg}[b = true]
      = Pr{let z ← W}[z.1.1 = true] := by
        rw [badRun_eq, StateT.run'_eq, ← map_run_annProg]
        simp only [prEvent_norm, Functor.map_map]
        rfl
    _ ≤ Pr{let z ← W}[z.2.2.1 = true] :=
        prEvent_mono_of_support _ _ _ fun z hz =>
          (support_run_annProg adversary ks msg hδ' hγ' hz).1
    _ ≤ (qH + qP) * δk + qV * γ := prEvent_flag_le_of_paid_le _ _ _ fun z hz => by
        obtain ⟨l₁, l₂⟩ := hlen z hz
        refine (support_run_annProg adversary ks msg hδ' hγ' hz).2.trans ?_
        rw [mul_comm δk, mul_comm γ]
        gcongr
        exact_mod_cast l₁

variable [SampleableType M]

/-- **HHK17, Theorem 3.1.** Let the scheme be `δ`-correct and `γ`-spread, and let the adversary
make at most `qH` hash, `qP` plaintext-checking and `qV` validity queries. Its OW-PCVA advantage
against the T transform in the random oracle model is at most `(qH + qP) * δ + qV * γ` plus
`qH + qP + 1` times the OW-CPA advantage of `owCpaReduction`. -/
theorem OW_PCVA_Advantage_le (qH qP qV : ℕ)
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (hq : OW_PCVA_Adversary.MakesAtMostQueries adversary qH qP qV) {δ γ : ℝ≥0∞}
    (hδ : pke.deltaCorrect δ) (hγ : pke.gammaSpread γ) :
    OW_PCVA_Advantage TTransform.runtime adversary ≤
      (qH + qP) * δ + qV * γ +
        (qH + qP + 1) * pke.OW_CPA_Advantage (owCpaReduction pke qH qP adversary) := by
  refine (OW_PCVA_Advantage_le_programmedRun_add_badRun pke adversary).trans ?_
  rw [add_comm ((qH + qP : ℝ≥0∞) * δ + qV * γ)]
  refine add_le_add (prEvent_programmedRun_le_OW_CPA_Advantage pke qH qP qV adversary hq) ?_
  let : MeasurableSpace (PK × SK) := ⊤
  rw [prEvent_bind_of_discrete]
  calc ∫⁻ ks, Pr{let msg ← $ᵗ M; let b ← badRun pke adversary ks msg}[b = true] ∂𝒟[pke.keygen]
      ≤ ∫⁻ ks, ((qH + qP) * (⨆ m : M, Pr{let r ← $ᵗ R}[
          pke.decrypt ks.2 (pke.encrypt ks.1 m r) ≠ some m]) + qV * γ) ∂𝒟[pke.keygen] := by
        refine lintegral_mono_ae ((evalDist_ae_mem_support pke.keygen).mono fun ks hks => ?_)
        let : MeasurableSpace M := ⊤
        rw [prEvent_bind_of_discrete]
        refine (lintegral_mono fun msg => prEvent_badRun_le pke qH qP qV adversary hq ks msg
          (fun m => le_iSup_of_le m le_rfl) (hγ ks hks)).trans ?_
        rw [lintegral_const]
        exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)
    _ = (qH + qP) * ∫⁻ ks, (⨆ m : M, Pr{let r ← $ᵗ R}[
          pke.decrypt ks.2 (pke.encrypt ks.1 m r) ≠ some m]) ∂𝒟[pke.keygen] +
          qV * γ * 𝒟[pke.keygen] Set.univ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ Measurable.of_discrete,
          lintegral_const]
    _ ≤ (qH + qP) * δ + qV * γ :=
        add_le_add (mul_le_mul_of_nonneg_left hδ zero_le)
          (mul_le_of_le_one_right' (evalDist_apply_univ_le_one _))

/-- **HHK17, Theorem 3.1, with the plaintext-checking win condition.** When the adversary's guess
is checked with the plaintext-checking oracle, as in HHK17, Definition 2.1, the bound of
`OW_PCVA_Advantage_le` gains one more `δ`. -/
theorem OW_PCVA_PcoAdvantage_le (qH qP qV : ℕ)
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (hq : OW_PCVA_Adversary.MakesAtMostQueries adversary qH qP qV) {δ γ : ℝ≥0∞}
    (hδ : pke.deltaCorrect δ) (hγ : pke.gammaSpread γ) :
    OW_PCVA_PcoAdvantage TTransform.runtime adversary ≤
      (qH + qP + 1) * δ + qV * γ +
        (qH + qP + 1) * pke.OW_CPA_Advantage (owCpaReduction pke qH qP adversary) :=
  calc OW_PCVA_PcoAdvantage TTransform.runtime adversary
      ≤ OW_PCVA_Advantage TTransform.runtime adversary + δ :=
        OW_PCVA_PcoAdvantage_le_Advantage_add hδ.perMessage adversary
    _ ≤ (qH + qP) * δ + qV * γ +
          (qH + qP + 1) * pke.OW_CPA_Advantage (owCpaReduction pke qH qP adversary) + δ :=
        add_le_add (OW_PCVA_Advantage_le pke qH qP qV adversary hq hδ hγ) le_rfl
    _ = _ := by ring

end TTransform
