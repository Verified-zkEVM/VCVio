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
before that query. The final check reads with the same guesses. Unless a first read hits its
guesses, the decryption bad event does not occur (`TTransform.SimInv`, `TTransform.FinInv`). The
guesses cost at most `δk` per recorded message and `γ` per logged validity query. So the bad
event has probability at most `(qH + qP) * δk + qV * γ` for a key pair whose largest decryption
error is `δk`. Averaging over key pairs with `deltaCorrect` gives the headline bound.

## Main definitions

* `TTransform.simAnn`, `TTransform.annCheck`, `TTransform.annProg`: `simImpl`, `badCheck` and the
  program of `badRun`, with annotated reads.
* `TTransform.guessSet`, `TTransform.pendSet`: the guesses.
* `TTransform.SimInv`, `TTransform.FinInv`: the invariants of the simulation and of the final
  check.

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

variable {M PK SK R C : Type} [DecidableEq M] [DecidableEq C]
  (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)

/-- Uniform sampling beside annotated reads of the random oracle `M →ₒ R`. -/
abbrev annOracleSpec (M R : Type) := unifSpec + annSpec (fun _ : M => R)

/-- Read the random oracle at `m` with the guesses `Y`. -/
@[expose] def annRead (m : M) (Y : Finset R) : OracleComp (annOracleSpec M R) R :=
  liftM ((annOracleSpec M R).query (.inr ⟨m, Y⟩))

omit [DecidableEq M] [DecidableEq C] in
/-- Dropping the annotation of a read gives the plain random-oracle query. -/
lemma simulateQ_forget_annRead (m : M) (Y : Finset R) :
    simulateQ (forget (fun _ : M => R) unifSpec) (annRead m Y) =
      (liftM ((oracleSpec M R).query (.inr m)) : OracleComp (oracleSpec M R) R) := by
  simp [annRead]

section sets

variable [Fintype R] [DecidableEq R]

/-- The coins under which `m` encrypts to `c`. -/
@[expose] def preSet (pk : PK) (m : M) (c : C) : Finset R :=
  Finset.univ.filter fun r => pke.encrypt pk m r = c

/-- The coins under which the encryption of `m` fails to decrypt to `m`. -/
@[expose] def badSet (pk : PK) (sk : SK) (m : M) : Finset R :=
  Finset.univ.filter fun r => pke.decrypt sk (pke.encrypt pk m r) ≠ some m

/-- A logged validity query `e` is pending at `m` when it decrypts to `m` and `m` was not
recorded before it. -/
@[expose] def pendAt (sk : SK) (m : M) (e : C × List M) : Bool :=
  decide (pke.decrypt sk e.1 = some m ∧ m ∉ e.2)

/-- The coins at `m` that make a logged validity query of `L` pending at `m` valid. -/
@[expose] def pendSet (pk : PK) (sk : SK) (L : List (C × List M)) (m : M) : Finset R :=
  (L.filter (pendAt pke sk m)).foldr (fun e acc => preSet pke pk m e.1 ∪ acc) ∅

/-- The guesses of a hash or plaintext-checking read at `m` in the state `s`. -/
@[expose] def guessSet (pk : PK) (sk : SK) (msg : M) (s : SimState M C) (m : M) : Finset R :=
  (if m = msg then ∅ else badSet pke pk sk m) ∪ pendSet pke pk sk s.2 m

/-- `simImpl` with each read of the random oracle annotated by `guessSet`. -/
@[expose] def simAnn (pk : PK) (sk : SK) (msg : M) (cStar : C) :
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

/-- The first test of `annCheck`: whether the recorded message `m`, other than `msg`, fails to
decrypt under its coins. -/
@[expose] def annCheckOne (pk : PK) (sk : SK) (msg : M) (m : M) :
    OracleComp (annOracleSpec M R) Bool :=
  if m = msg then pure false else
    (fun r => decide (pke.decrypt sk (pke.encrypt pk m r) ≠ some m)) <$> annRead m ∅

/-- The second test of `annCheck`: whether the logged validity query `e` is valid for a message
not recorded before it. The read carries the guesses `pendSet` for the log `L`. -/
@[expose] def annCheckTwo (pk : PK) (sk : SK) (L : List (C × List M)) (e : C × List M) :
    OracleComp (annOracleSpec M R) Bool :=
  match pke.decrypt sk e.1 with
  | none => pure false
  | some x => if x ∈ e.2 then pure false else
    (fun r => decide (pke.encrypt pk x r = e.1)) <$> annRead x (pendSet pke pk sk L x)

/-- `badCheck` with annotated reads. -/
@[expose] def annCheck (pk : PK) (sk : SK) (msg : M) (s : SimState M C) :
    OracleComp (annOracleSpec M R) Bool := do
  let b₁ ← s.1.anyM (annCheckOne pke pk sk msg)
  let b₂ ← s.2.anyM (annCheckTwo pke pk sk s.2)
  return b₁ || b₂

end sets

omit [DecidableEq M] [DecidableEq C] in
/-- Dropping annotations commutes with `List.anyM`. -/
private lemma simulateQ_forget_anyM {α : Type} (L : List α)
    (f : α → OracleComp (annOracleSpec M R) Bool) :
    simulateQ (forget (fun _ : M => R) unifSpec) (L.anyM f) =
      L.anyM fun a => simulateQ (forget (fun _ : M => R) unifSpec) (f a) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.anyM_cons, simulateQ_bind]
    refine congrArg _ (funext fun b => ?_)
    cases b
    · exact ih
    · simp

section annotated

variable [Fintype R] [DecidableEq R]

/-- Dropping the annotations of `simAnn` gives `simImpl`. -/
lemma forget_mapStateTBase_simAnn (pk : PK) (sk : SK) (msg : M) (cStar : C) :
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
    · simp [simAnn, simImpl, hc, simulateQ_forget_anyM, simulateQ_forget_annRead]

/-- Dropping the annotations of `annCheck` gives `badCheck`. -/
lemma simulateQ_forget_annCheck (pk : PK) (sk : SK) (msg : M) (s : SimState M C) :
    simulateQ (forget (fun _ : M => R) unifSpec) (annCheck pke pk sk msg s) =
      badCheck pke pk sk msg s := by
  simp only [annCheck, badCheck, simulateQ_bind, simulateQ_forget_anyM, simulateQ_pure]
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
@[expose] def badProg
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (ks : PK × SK) (msg : M) : OracleComp (oracleSpec M R) (Bool × SimState M C) := do
  let r ← (liftM ((oracleSpec M R).query (.inr msg)) : OracleComp (oracleSpec M R) R)
  let z ← (simulateQ (simImpl pke ks.1 (pke.encrypt ks.1 msg r))
    (adversary ks.1 (pke.encrypt ks.1 msg r))).run ([], [])
  let b ← badCheck pke ks.1 ks.2 msg z.2
  return (b, z.2)

/-- `badProg` with annotated reads. -/
@[expose] def annProg
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (ks : PK × SK) (msg : M) : OracleComp (annOracleSpec M R) (Bool × SimState M C) := do
  let r ← annRead msg ∅
  let z ← (simulateQ (simAnn pke ks.1 ks.2 msg (pke.encrypt ks.1 msg r))
    (adversary ks.1 (pke.encrypt ks.1 msg r))).run ([], [])
  let b ← annCheck pke ks.1 ks.2 msg z.2
  return (b, z.2)

/-- Dropping the annotations of `annProg` gives `badProg`. -/
lemma simulateQ_forget_annProg
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (ks : PK × SK) (msg : M) :
    simulateQ (forget (fun _ : M => R) unifSpec) (annProg pke adversary ks msg) =
      badProg pke adversary ks msg := by
  simp only [annProg, badProg, simulateQ_bind, simulateQ_forget_annRead,
    QueryImpl.simulateQ_mapStateTBase_run, forget_mapStateTBase_simAnn,
    simulateQ_forget_annCheck, simulateQ_pure]

variable [SampleableType R]

omit [Fintype R] [DecidableEq R] in
/-- `badRun` is the first component of `badProg` in the random oracle model. -/
lemma badRun_eq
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

/-- The handler of annotated reads with uniform sampling beside them. -/
noncomputable abbrev annH : QueryImpl (annOracleSpec M R)
    (StateT ((M →ₒ R).QueryCache × Bool × ℝ≥0∞) ProbComp) :=
  annImpl (fun _ : M => R) unifSpec (QueryImpl.ofLift unifSpec ProbComp)

/-- Discarding the flag and the payment from the annotated run gives `badProg` in the random oracle
model. -/
lemma map_run_annProg
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (ks : PK × SK) (msg : M) :
    Prod.map id Prod.fst <$> (simulateQ annH (annProg pke adversary ks msg)).run (∅, false, 0) =
      (simulateQ (M →ₒ R).romImpl (badProg pke adversary ks msg)).run ∅ := by
  rw [map_run_simulateQ_annImpl, lazyImpl_ofLift_unifSpec, simulateQ_forget_annProg]

section invariant

variable (pk : PK) (sk : SK) (msg : M)

/-- A logged validity query is resolved in `cache` when it decrypts to a message that was not
recorded before it and whose coins are cached. -/
@[expose] def resolved (cache : (M →ₒ R).QueryCache) (e : C × List M) : Bool :=
  match pke.decrypt sk e.1 with
  | none => false
  | some x => !decide (x ∈ e.2) && (cache x).isSome

/-- The decryption bad event has not occurred yet for the cached coins. -/
@[expose] def Good (s : SimState M C) (cache : (M →ₒ R).QueryCache) : Prop :=
  (∀ m ∈ s.1, m ≠ msg → ∀ r, cache m = some r → pke.decrypt sk (pke.encrypt pk m r) = some m) ∧
    ∀ e ∈ s.2, ∀ x, pke.decrypt sk e.1 = some x → x ∉ e.2 → ∀ r, cache x = some r →
      pke.encrypt pk x r ≠ e.1

/-- The invariant of the simulation phase. The cache holds the challenge coins `rStar` and the
recorded messages and nothing else. The payment is covered by `δk` per recorded message and `γ`
per resolved validity query. Unless the flag is set, `Good` holds. -/
@[expose] def SimInv (rStar : R) (δk γ : ℝ≥0∞) (s : SimState M C)
    (q : (M →ₒ R).QueryCache × Bool × ℝ≥0∞) : Prop :=
  (∀ x, q.1 x ≠ none → x = msg ∨ x ∈ s.1) ∧ (∀ x ∈ s.1, q.1 x ≠ none) ∧ q.1 msg = some rStar ∧
    q.2.2 ≤ δk * s.1.length + γ * s.2.countP (resolved pke sk q.1) ∧
    (q.2.1 = true ∨ Good pke pk sk msg s q.1)

omit [DecidableEq C] [Fintype R] [DecidableEq R] [SampleableType R] in
/-- Caching coins at an uncached `m` resolves every validity query pending at `m`. -/
private lemma countP_resolved_cacheQuery {cache : (M →ₒ R).QueryCache} {m : M}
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
    · by_cases hx : x ∈ e.2
      · have h : x = m → m ∈ e.2 := fun h => h ▸ hx
        simpa [hx] using h
      · by_cases hxm : x = m
        · subst hxm
          simp [hx, hm]
        · simp [hx, hxm]

omit [DecidableEq M] [DecidableEq R] [SampleableType R] in
/-- Membership in `preSet`. -/
lemma mem_preSet {m : M} {c : C} {r : R} : r ∈ preSet pke pk m c ↔ pke.encrypt pk m r = c := by
  simp [preSet]

omit [DecidableEq C] [DecidableEq R] [SampleableType R] in
/-- Membership in `badSet`. -/
lemma mem_badSet {m : M} {r : R} :
    r ∈ badSet pke pk sk m ↔ pke.decrypt sk (pke.encrypt pk m r) ≠ some m := by
  simp [badSet]

omit [SampleableType R] in
/-- Coins that make a pending validity query of `L` valid lie in `pendSet`. -/
lemma mem_pendSet {L : List (C × List M)} {m : M} {e : C × List M} (he : e ∈ L)
    (hd : pke.decrypt sk e.1 = some m) (hm : m ∉ e.2) {r : R} (hr : pke.encrypt pk m r = e.1) :
    r ∈ pendSet pke pk sk L m := by
  induction L with
  | nil => simp at he
  | cons e' L ih =>
    rcases List.mem_cons.mp he with rfl | he
    · simp [pendSet, pendAt, hd, hm, preSet, hr]
    · have := ih he
      unfold pendSet at this ⊢
      rw [List.filter_cons]
      split_ifs
      · exact Finset.mem_union_right _ this
      · exact this

omit [SampleableType R] in
/-- For a `γ`-spread scheme, `pendSet` holds a fraction of at most `γ` of the coins per pending
validity query. -/
lemma card_pendSet_div_le {γ : ℝ≥0∞}
    (hγ : ∀ m c, ((preSet pke pk m c).card : ℝ≥0∞) / Nat.card R ≤ γ)
    (L : List (C × List M)) (m : M) :
    ((pendSet pke pk sk L m).card : ℝ≥0∞) / Nat.card R ≤ γ * L.countP (pendAt pke sk m) := by
  induction L with
  | nil => simp [pendSet]
  | cons e L ih =>
    unfold pendSet at ih ⊢
    rw [List.filter_cons, List.countP_cons]
    split_ifs with h
    · rw [List.foldr_cons]
      calc ((preSet pke pk m e.1 ∪ _).card : ℝ≥0∞) / Nat.card R
          ≤ (((preSet pke pk m e.1).card + (List.foldr (fun e acc => preSet pke pk m e.1 ∪ acc) ∅
              (List.filter (pendAt pke sk m) L)).card : ℕ) : ℝ≥0∞) / Nat.card R := by
            gcongr
            exact Finset.card_union_le _ _
        _ ≤ γ + γ * L.countP (pendAt pke sk m) := by
            rw [Nat.cast_add, ENNReal.add_div]
            exact add_le_add (hγ _ _) ih
        _ = γ * ↑(L.countP (pendAt pke sk m) + 1) := by
            rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm]
    · simpa using ih

end invariant

section steps

variable {pke} {pk : PK} {sk : SK} {msg : M} {rStar : R} {δk γ : ℝ≥0∞}

omit [DecidableEq C] [Fintype R] [DecidableEq R] [SampleableType R] in
/-- A read of cached coins keeps the invariant. -/
lemma SimInv.record_of_warm {s : SimState M C} {q : (M →ₒ R).QueryCache × Bool × ℝ≥0∞} {m : M}
    (h : SimInv pke pk sk msg rStar δk γ s q) (hm : q.1 m ≠ none) :
    SimInv pke pk sk msg rStar δk γ (s.1 ++ [m], s.2) q := by
  obtain ⟨ha, hb, hc, hd, he⟩ := h
  refine ⟨fun x hx => (ha x hx).imp_right (List.mem_append_left _), fun x hx => ?_, hc, ?_, ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hb x hx
    · rw [List.mem_singleton.mp hx]
      exact hm
  · refine hd.trans ?_
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    gcongr
    exact le_self_add
  · refine he.imp_right fun ⟨g₁, g₂⟩ => ⟨fun m' hm' hne r hr => ?_, g₂⟩
    rcases List.mem_append.mp hm' with hm' | hm'
    · exact g₁ m' hm' hne r hr
    · rw [List.mem_singleton] at hm'
      subst hm'
      exact (ha m' hm).elim (fun h => absurd h hne) fun h => g₁ m' h hne r hr

omit [SampleableType R] in
/-- A fresh read at an uncached `m`, annotated by `guessSet`, keeps the invariant. -/
lemma SimInv.record_of_cold {s : SimState M C} {q : (M →ₒ R).QueryCache × Bool × ℝ≥0∞} {m : M}
    (h : SimInv pke pk sk msg rStar δk γ s q) (hm : q.1 m = none) (u : R)
    (hδ : ∀ m, ((badSet pke pk sk m).card : ℝ≥0∞) / Nat.card R ≤ δk)
    (hγ : ∀ m c, ((preSet pke pk m c).card : ℝ≥0∞) / Nat.card R ≤ γ) :
    SimInv pke pk sk msg rStar δk γ (s.1 ++ [m], s.2)
      (q.1.cacheQuery m u, q.2.1 || decide (u ∈ guessSet pke pk sk msg s m),
        q.2.2 + ((guessSet pke pk sk msg s m).card : ℝ≥0∞) / Nat.card R) := by
  obtain ⟨ha, hb, hc, hd, he⟩ := h
  have hmsg : m ≠ msg := by
    rintro rfl
    rw [hc] at hm
    exact Option.some_ne_none _ hm
  have hms : m ∉ s.1 := fun h => hb m h hm
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, ?_⟩
  · by_cases hxm : x = m
    · exact Or.inr (List.mem_append_right _ (List.mem_singleton.mpr hxm))
    · rw [QueryCache.cacheQuery_of_ne _ _ hxm] at hx
      exact (ha x hx).imp_right (List.mem_append_left _)
  · by_cases hxm : x = m
    · subst hxm
      simp
    · rw [QueryCache.cacheQuery_of_ne _ _ hxm]
      rcases List.mem_append.mp hx with hx | hx
      · exact hb x hx
      · exact absurd (List.mem_singleton.mp hx) hxm
  · rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm hmsg)]
    exact hc
  · have hguess : ((guessSet pke pk sk msg s m).card : ℝ≥0∞) / Nat.card R ≤
        δk + γ * s.2.countP (pendAt pke sk m) := by
      simp only [guessSet, hmsg, ↓reduceIte]
      calc ((badSet pke pk sk m ∪ pendSet pke pk sk s.2 m).card : ℝ≥0∞) / Nat.card R
          ≤ (((badSet pke pk sk m).card + (pendSet pke pk sk s.2 m).card : ℕ) : ℝ≥0∞) /
              Nat.card R := by
            gcongr
            exact Finset.card_union_le _ _
        _ ≤ _ := by
            rw [Nat.cast_add, ENNReal.add_div]
            exact add_le_add (hδ m) (card_pendSet_div_le pke pk sk hγ s.2 m)
    have hres := countP_resolved_cacheQuery pke sk hm u s.2
    calc q.2.2 + ((guessSet pke pk sk msg s m).card : ℝ≥0∞) / Nat.card R
        ≤ (δk * s.1.length + γ * s.2.countP (resolved pke sk q.1)) +
            (δk + γ * s.2.countP (pendAt pke sk m)) := add_le_add hd hguess
      _ = δk * ((s.1.length + 1 : ℕ) : ℝ≥0∞) +
            γ * ((s.2.countP (resolved pke sk q.1) + s.2.countP (pendAt pke sk m) : ℕ) : ℝ≥0∞) := by
          push_cast
          ring
      _ ≤ _ := by
          simp only [List.length_append, List.length_singleton]
          gcongr
  · by_cases hu : u ∈ guessSet pke pk sk msg s m
    · left
      simp [hu]
    rcases he with hf | ⟨g₁, g₂⟩
    · left
      simp [hf]
    right
    refine ⟨fun m' hm' hne r hr => ?_, fun e he' x hx hxe r hr => ?_⟩
    · by_cases hm'm : m' = m
      · subst hm'm
        rw [QueryCache.cacheQuery_self, Option.some_inj] at hr
        subst hr
        by_contra hbad
        refine hu (Finset.mem_union_left _ ?_)
        simp only [hne, ↓reduceIte]
        exact (mem_badSet pke pk sk).mpr hbad
      · rw [QueryCache.cacheQuery_of_ne _ _ hm'm] at hr
        rcases List.mem_append.mp hm' with hm' | hm'
        · exact g₁ m' hm' hne r hr
        · exact absurd (List.mem_singleton.mp hm') hm'm
    · by_cases hxm : x = m
      · subst hxm
        rw [QueryCache.cacheQuery_self, Option.some_inj] at hr
        subst hr
        intro henc
        exact hu (Finset.mem_union_right _ (mem_pendSet pke pk sk he' hx hxe henc))
      · rw [QueryCache.cacheQuery_of_ne _ _ hxm] at hr
        exact g₂ e he' x hx hxe r hr

omit [Fintype R] [DecidableEq R] [SampleableType R] [DecidableEq C] in
/-- Logging a validity query on a ciphertext other than the challenge keeps the invariant. -/
lemma SimInv.log {s : SimState M C} {q : (M →ₒ R).QueryCache × Bool × ℝ≥0∞} {c : C}
    (h : SimInv pke pk sk msg rStar δk γ s q) (hc : c ≠ pke.encrypt pk msg rStar) :
    SimInv pke pk sk msg rStar δk γ (s.1, s.2 ++ [(c, s.1)]) q := by
  obtain ⟨ha, hb, hc', hd, he⟩ := h
  refine ⟨ha, hb, hc', hd.trans ?_, he.imp_right fun ⟨g₁, g₂⟩ => ⟨g₁, ?_⟩⟩
  · simp only [List.countP_append]
    gcongr
    exact le_self_add
  · intro e he' x hx hxe r hr
    rcases List.mem_append.mp he' with he' | he'
    · exact g₂ e he' x hx hxe r hr
    · rw [List.mem_singleton] at he'
      subst he'
      rcases ha x (by simp [hr]) with rfl | hxs
      · rw [hc', Option.some_inj] at hr
        subst hr
        exact Ne.symm hc
      · exact absurd hxs hxe

end steps

section run

omit [DecidableEq C] [Fintype R] in
/-- A read against `annH` is warm or cold. A warm read returns the cached coins and leaves the
state unchanged. A cold read caches fresh coins, sets the flag if they lie in the guesses and pays
their fraction. -/
lemma support_run_annRead {m : M} {Y : Finset R} {q : (M →ₒ R).QueryCache × Bool × ℝ≥0∞}
    {z : R × (M →ₒ R).QueryCache × Bool × ℝ≥0∞}
    (hz : z ∈ support ((simulateQ annH (annRead m Y)).run q)) :
    (q.1 m = some z.1 ∧ z.2 = q) ∨
      (q.1 m = none ∧ z.2 = (q.1.cacheQuery m z.1, q.2.1 || decide (z.1 ∈ Y),
        q.2.2 + (Y.card : ℝ≥0∞) / Nat.card R)) := by
  obtain ⟨cache, fp⟩ := q
  simp only [annRead, simulateQ_spec_query] at hz
  rcases Option.eq_none_or_eq_some (cache m) with hc | ⟨v, hc⟩
  · rw [annImpl_inr_run_of_cold _ ⟨m, Y⟩ hc, support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact Or.inr ⟨hc, rfl⟩
  · rw [annImpl_inr_run_of_warm _ ⟨m, Y⟩ hc, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inl ⟨hc, rfl⟩

omit [DecidableEq C] [Fintype R] in
/-- A read of cached coins returns them and leaves the state unchanged. -/
lemma support_run_annRead_of_warm {m : M} {Y : Finset R} {q : (M →ₒ R).QueryCache × Bool × ℝ≥0∞}
    (hm : q.1 m ≠ none) {z : R × (M →ₒ R).QueryCache × Bool × ℝ≥0∞}
    (hz : z ∈ support ((simulateQ annH (annRead m Y)).run q)) :
    q.1 m = some z.1 ∧ z.2 = q :=
  (support_run_annRead hz).resolve_right fun h => hm h.1

omit [DecidableEq C] [Fintype R] in
/-- A mapped read of cached coins returns their image and leaves the state unchanged. -/
lemma support_run_map_annRead_of_warm {β : Type} {m : M} {Y : Finset R} {g : R → β}
    {q : (M →ₒ R).QueryCache × Bool × ℝ≥0∞} (hm : q.1 m ≠ none)
    {z : β × (M →ₒ R).QueryCache × Bool × ℝ≥0∞}
    (hz : z ∈ support ((simulateQ annH (g <$> annRead m Y)).run q)) :
    ∃ v, q.1 m = some v ∧ z = (g v, q) := by
  rw [simulateQ_map, StateT.run_map, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨h1, h2⟩ := support_run_annRead_of_warm hm hw
  exact ⟨w.1, h1, by rw [← h2]⟩

omit [DecidableEq C] [Fintype R] in
/-- `List.anyM` leaves the state unchanged when each of its tests does. -/
private lemma anyM_run_state {α : Type} (L : List α)
    (f : α → OracleComp (annOracleSpec M R) Bool) (q : (M →ₒ R).QueryCache × Bool × ℝ≥0∞)
    (hf : ∀ a ∈ L, ∀ y ∈ support ((simulateQ annH (f a)).run q), y.2 = q) :
    ∀ z ∈ support ((simulateQ annH (L.anyM f)).run q), z.2 = q := by
  induction L with
  | nil =>
    intro z hz
    simp only [List.anyM_nil, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    rw [hz]
  | cons a L ih =>
    intro z hz
    simp only [List.anyM_cons, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have hy2 := hf a (by simp) y hy
    rw [hy2] at hz
    cases hb : y.1
    · rw [hb] at hz
      exact ih (fun a ha => hf a (by simp [ha])) z hz
    · simp only [hb, ↓reduceIte, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
      rw [hz]

omit [SampleableType R] in
/-- `simAnn` forwards a uniform query. -/
lemma simAnn_run_unif (pk : PK) (sk : SK) (msg : M) (cStar : C) (s : SimState M C) (n : ℕ) :
    (simAnn pke pk sk msg cStar (.inl (.inl n))).run s =
      (fun u => (u, s)) <$> liftM ((annOracleSpec M R).query (.inl n)) := by
  simp [simAnn]

omit [SampleableType R] in
/-- `simAnn` records the message of a hash query and reads its coins with the guesses `guessSet`. -/
lemma simAnn_run_hash (pk : PK) (sk : SK) (msg : M) (cStar : C) (s : SimState M C) (m : M) :
    (simAnn pke pk sk msg cStar (.inl (.inr m))).run s =
      (fun u => (u, (s.1 ++ [m], s.2))) <$> annRead m (guessSet pke pk sk msg s m) := by
  simp [simAnn]

omit [SampleableType R] in
/-- `simAnn` records the message of a plaintext-checking query and answers it by re-encryption,
reading the coins with the guesses `guessSet`. -/
lemma simAnn_run_check (pk : PK) (sk : SK) (msg : M) (cStar : C) (s : SimState M C) (c : C)
    (m : M) :
    (simAnn pke pk sk msg cStar (.inr (.inl (c, m)))).run s =
      (fun u => (decide (pke.encrypt pk m u = c), (s.1 ++ [m], s.2))) <$>
        annRead m (guessSet pke pk sk msg s m) := by
  simp [simAnn]

omit [SampleableType R] in
/-- `simAnn` refuses the challenge; on another ciphertext it logs it and searches the recorded
messages with unannotated reads. -/
lemma simAnn_run_valid (pk : PK) (sk : SK) (msg : M) (cStar : C) (s : SimState M C) (c : C) :
    (simAnn pke pk sk msg cStar (.inr (.inr c))).run s =
      if c = cStar then pure (false, s) else
        (fun b => (b, (s.1, s.2 ++ [(c, s.1)]))) <$>
          s.1.anyM (fun m => (fun r => decide (pke.encrypt pk m r = c)) <$> annRead m ∅) := by
  by_cases hc : c = cStar <;> simp [simAnn, hc]

end run

section phases

variable {pke} {pk : PK} {sk : SK} {msg : M} {rStar : R} {δk γ : ℝ≥0∞}

/-- One step of `simAnn`, run against `annH`, keeps `SimInv`. -/
lemma SimInv.step (hδ : ∀ m, ((badSet pke pk sk m).card : ℝ≥0∞) / Nat.card R ≤ δk)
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
    rcases support_run_annRead hy with ⟨hw, hy2⟩ | ⟨hc, hy2⟩
    · rw [hy2]
      exact h.record_of_warm (by simp [hw])
    · rw [hy2]
      exact h.record_of_cold hc y.1 hδ hγ
  · rw [simAnn_run_check, simulateQ_map, StateT.run_map, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rcases support_run_annRead hy with ⟨hw, hy2⟩ | ⟨hc, hy2⟩
    · rw [hy2]
      exact h.record_of_warm (by simp [hw])
    · rw [hy2]
      exact h.record_of_cold hc y.1 hδ hγ
  · rw [simAnn_run_valid] at hz
    by_cases hc : c = pke.encrypt pk msg rStar
    · simp only [hc, ↓reduceIte, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      exact h
    · simp only [hc, ↓reduceIte, simulateQ_map, StateT.run_map, support_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      have hy2 := anyM_run_state _ _ q (fun m hm w hw =>
        by obtain ⟨v, -, rfl⟩ := support_run_map_annRead_of_warm (h.2.1 m hm) hw; rfl) y hy
      rw [hy2]
      exact h.log hc

end phases

section final

variable {pke} {pk : PK} {sk : SK} {msg : M} {δk γ : ℝ≥0∞}

/-- The invariant of the final check, for the final simulation state `s`. -/
@[expose] def FinInv (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C) (pk : PK) (sk : SK)
    (msg : M) (δk γ : ℝ≥0∞) (s : SimState M C) (q : (M →ₒ R).QueryCache × Bool × ℝ≥0∞) : Prop :=
  (∀ x ∈ s.1, q.1 x ≠ none) ∧
    q.2.2 ≤ δk * s.1.length + γ * s.2.countP (resolved pke sk q.1) ∧
    (q.2.1 = true ∨ Good pke pk sk msg s q.1)

omit [Fintype R] [DecidableEq C] in
/-- The first tests read only cached coins and find a failing recorded message, if any. -/
lemma support_run_anyM_annCheckOne {q : (M →ₒ R).QueryCache × Bool × ℝ≥0∞} :
    ∀ (L : List M), (∀ m ∈ L, q.1 m ≠ none) →
    ∀ z ∈ support ((simulateQ annH (L.anyM (annCheckOne pke pk sk msg))).run q),
      z.2 = q ∧ (z.1 = true → ∃ m ∈ L, m ≠ msg ∧ ∃ r, q.1 m = some r ∧
        pke.decrypt sk (pke.encrypt pk m r) ≠ some m) := by
  intro L
  induction L with
  | nil =>
    intro _ z hz
    simp only [List.anyM_nil, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    simp
  | cons a L ih =>
    intro hL z hz
    simp only [List.anyM_cons, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have hy' : y.2 = q ∧ (y.1 = true → a ≠ msg ∧ ∃ r, q.1 a = some r ∧
        pke.decrypt sk (pke.encrypt pk a r) ≠ some a) := by
      unfold annCheckOne at hy
      by_cases ha : a = msg
      · simp only [ha, ↓reduceIte, simulateQ_pure, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hy
        subst hy
        simp
      · simp only [ha, ↓reduceIte] at hy
        obtain ⟨v, hv, rfl⟩ := support_run_map_annRead_of_warm (hL a (by simp)) hy
        exact ⟨rfl, fun h => ⟨ha, v, hv, by simpa using h⟩⟩
    rw [hy'.1] at hz
    cases hb : y.1
    · rw [hb] at hz
      obtain ⟨h1, h2⟩ := ih (fun m hm => hL m (by simp [hm])) z hz
      exact ⟨h1, fun h => by
        obtain ⟨m, hm, hm'⟩ := h2 h
        exact ⟨m, by simp [hm], hm'⟩⟩
    · simp only [hb, ↓reduceIte, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨rfl, fun _ => ⟨a, by simp, hy'.2 hb⟩⟩

/-- One second test keeps `FinInv`, never clears the flag, and sets it when it returns
`true`. -/
lemma FinInv.of_annCheckTwo
    (hγ : ∀ m c, ((preSet pke pk m c).card : ℝ≥0∞) / Nat.card R ≤ γ) {s : SimState M C}
    {e : C × List M} (he : e ∈ s.2) {q : (M →ₒ R).QueryCache × Bool × ℝ≥0∞}
    (h : FinInv pke pk sk msg δk γ s q) {y : Bool × (M →ₒ R).QueryCache × Bool × ℝ≥0∞}
    (hy : y ∈ support ((simulateQ annH (annCheckTwo pke pk sk s.2 e)).run q)) :
    FinInv pke pk sk msg δk γ s y.2 ∧ (q.2.1 = true → y.2.2.1 = true) ∧
      (y.1 = true → y.2.2.1 = true) := by
  obtain ⟨hb, hd, hg⟩ := h
  unfold TTransform.annCheckTwo at hy
  rcases hdec : pke.decrypt sk e.1 with _ | x
  · simp only [hdec, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨⟨hb, hd, hg⟩, id, by simp⟩
  by_cases hx : x ∈ e.2
  · simp only [hdec, hx, ↓reduceIte, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨⟨hb, hd, hg⟩, id, by simp⟩
  simp only [hdec, hx, ↓reduceIte, simulateQ_map, StateT.run_map, support_map] at hy
  obtain ⟨w, hw, rfl⟩ := hy
  rcases support_run_annRead hw with ⟨hv, hw2⟩ | ⟨hc, hw2⟩
  · refine ⟨by rw [hw2]; exact ⟨hb, hd, hg⟩, fun hf => by rw [hw2]; exact hf, fun hres => ?_⟩
    rw [hw2]
    rcases hg with hf | ⟨-, g₂⟩
    · exact hf
    · exact absurd (by simpa using hres) (g₂ e he x hdec hx w.1 hv)
  · rw [hw2]
    have hxs : x ∉ s.1 := fun h => hb x h hc
    refine ⟨⟨fun x' hx' => ?_, ?_, ?_⟩, fun hf => by simp [hf], fun hres => ?_⟩
    · by_cases hx'x : x' = x
      · subst hx'x
        simp
      · rw [QueryCache.cacheQuery_of_ne _ _ hx'x]
        exact hb x' hx'
    · have hres := countP_resolved_cacheQuery pke sk hc w.1 s.2
      calc q.2.2 + ((pendSet pke pk sk s.2 x).card : ℝ≥0∞) / Nat.card R
          ≤ (δk * s.1.length + γ * s.2.countP (resolved pke sk q.1)) +
              γ * s.2.countP (pendAt pke sk x) :=
            add_le_add hd (card_pendSet_div_le pke pk sk hγ s.2 x)
        _ = δk * s.1.length + γ * ((s.2.countP (resolved pke sk q.1) +
              s.2.countP (pendAt pke sk x) : ℕ) : ℝ≥0∞) := by
            push_cast
            ring
        _ ≤ _ := by gcongr
    · by_cases hu : w.1 ∈ pendSet pke pk sk s.2 x
      · left
        simp [hu]
      rcases hg with hf | ⟨g₁, g₂⟩
      · left
        simp [hf]
      right
      refine ⟨fun m hm hne r hr => ?_, fun e' he' x' hx' hxe r hr => ?_⟩
      · have hmx : m ≠ x := fun h => hxs (h ▸ hm)
        rw [QueryCache.cacheQuery_of_ne _ _ hmx] at hr
        exact g₁ m hm hne r hr
      · by_cases hx'x : x' = x
        · subst hx'x
          rw [QueryCache.cacheQuery_self, Option.some_inj] at hr
          subst hr
          exact fun henc => hu (mem_pendSet pke pk sk he' hx' hxe henc)
        · rw [QueryCache.cacheQuery_of_ne _ _ hx'x] at hr
          exact g₂ e' he' x' hx' hxe r hr
    · have hmem : w.1 ∈ pendSet pke pk sk s.2 x :=
        mem_pendSet pke pk sk he hdec hx (by simpa using hres)
      simp [hmem]

/-- The second tests keep `FinInv`, never clear the flag, and set it when one returns `true`. -/
lemma FinInv.of_anyM_annCheckTwo
    (hγ : ∀ m c, ((preSet pke pk m c).card : ℝ≥0∞) / Nat.card R ≤ γ) {s : SimState M C} :
    ∀ (L : List (C × List M)), (∀ e ∈ L, e ∈ s.2) → ∀ q, FinInv pke pk sk msg δk γ s q →
    ∀ z ∈ support ((simulateQ annH (L.anyM (annCheckTwo pke pk sk s.2))).run q),
      FinInv pke pk sk msg δk γ s z.2 ∧ (q.2.1 = true → z.2.2.1 = true) ∧
        (z.1 = true → z.2.2.1 = true) := by
  intro L
  induction L with
  | nil =>
    intro _ q h z hz
    simp only [List.anyM_nil, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨h, id, by simp⟩
  | cons a L ih =>
    intro hL q h z hz
    simp only [List.anyM_cons, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨hy1, hy2, hy3⟩ := h.of_annCheckTwo hγ (hL a (by simp)) hy
    cases hb : y.1
    · rw [hb] at hz
      obtain ⟨h1, h2, h3⟩ := ih (fun e he => hL e (by simp [he])) y.2 hy1 z hz
      exact ⟨h1, fun hf => h2 (hy2 hf), h3⟩
    · simp only [hb, ↓reduceIte, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨hy1, hy2, fun _ => hy3 hb⟩

/-- The final check: it returns `true` only with the flag set, and the payment is at most `δk`
per recorded message plus `γ` per logged validity query. -/
lemma FinInv.of_annCheck
    (hγ : ∀ m c, ((preSet pke pk m c).card : ℝ≥0∞) / Nat.card R ≤ γ) {s : SimState M C}
    {q : (M →ₒ R).QueryCache × Bool × ℝ≥0∞} (h : FinInv pke pk sk msg δk γ s q)
    {z : Bool × (M →ₒ R).QueryCache × Bool × ℝ≥0∞}
    (hz : z ∈ support ((simulateQ annH (annCheck pke pk sk msg s)).run q)) :
    (z.1 = true → z.2.2.1 = true) ∧ z.2.2.2 ≤ δk * s.1.length + γ * s.2.length := by
  unfold TTransform.annCheck at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
    StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hz
  obtain ⟨h₁, h₁'⟩ := support_run_anyM_annCheckOne s.1 h.1 y₁ hy₁
  rw [h₁] at hy₂
  obtain ⟨⟨-, hpay, -⟩, hmono, hres⟩ :=
    FinInv.of_anyM_annCheckTwo hγ s.2 (fun e he => he) q h y₂ hy₂
  refine ⟨fun hor => ?_, hpay.trans ?_⟩
  · rcases Bool.or_eq_true_iff.mp hor with hor | hor
    · obtain ⟨m, hm, hne, r, hr, hbad⟩ := h₁' hor
      rcases h.2.2 with hf | ⟨g₁, -⟩
      · exact hmono hf
      · exact absurd (g₁ m hm hne r hr) hbad
    · exact hres hor
  · gcongr
    exact List.countP_le_length

end final

omit [DecidableEq M] [Fintype R] [DecidableEq R] [SampleableType R] in
/-- A run of `simImpl` logs at most one entry per validity query. -/
lemma length_snd_le_of_mem_support_simImpl_run {α : Type} (pk : PK) (cStar : C)
    (oa : OracleComp (OW_PCVA_oracleSpec (TTransform (m := OracleComp (oracleSpec M R)) pke)) α)
    (c : ℕ) (hc : oa.IsQueryBoundP (· matches .inr (.inr _)) c) :
    ∀ s : SimState M C, ∀ z ∈ support ((simulateQ (simImpl pke pk cStar) oa).run s),
      z.2.2.length ≤ s.2.length + c := by
  induction oa using OracleComp.inductionOn generalizing c with
  | pure x =>
    intro s z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    dsimp only
    omega
  | query_bind t k ih =>
    intro s z hz
    rw [isQueryBoundP_query_bind_iff] at hc
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, id_map,
      OracleQuery.input_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    rcases t with (n | m) | (⟨c', m⟩ | c')
    · rw [simImpl_run_unif, support_map] at hy
      obtain ⟨u, -, rfl⟩ := hy
      dsimp only at hz
      exact ih u c (hc.2 u) s z hz
    · rw [simImpl_run_hash, support_map] at hy
      obtain ⟨u, -, rfl⟩ := hy
      dsimp only at hz
      exact ih u c (by simpa using hc.2 u) (s.1 ++ [m], s.2) z hz
    · rw [simImpl_run_check, support_map] at hy
      obtain ⟨u, -, rfl⟩ := hy
      dsimp only at hz
      exact ih (decide (pke.encrypt pk m u = c')) c (by simpa using hc.2 _) (s.1 ++ [m], s.2) z hz
    · have hc0 : 0 < c := by simpa using hc.1
      have := ih y.1 (c - 1) (by simpa using hc.2 y.1) y.2 z hz
      rw [simImpl_run_valid] at hy
      split_ifs at hy
      · rw [support_pure, Set.mem_singleton_iff] at hy
        subst hy
        dsimp only at this
        omega
      · rw [support_map] at hy
        obtain ⟨b, -, rfl⟩ := hy
        simp only [List.length_append, List.length_singleton] at this
        omega

/-- On the support of the annotated run, a `true` result sets the flag, and the payment is at
most `δk` per recorded message plus `γ` per logged validity query. -/
lemma support_run_annProg {δk γ : ℝ≥0∞}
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
  rcases support_run_annRead hy₀ with ⟨h0, -⟩ | ⟨-, hy₀2⟩
  · simp at h0
  have hinit : SimInv pke ks.1 ks.2 msg y₀.1 δk γ ([], []) y₀.2 := by
    rw [hy₀2]
    refine ⟨fun x hx => Or.inl ?_, by simp, by simp, by simp, Or.inr ⟨by simp, by simp⟩⟩
    by_contra hxm
    rw [QueryCache.cacheQuery_of_ne _ _ hxm] at hx
    simp at hx
  have h₁ := simulateQ_run_simulateQ_run_preservesInv annH
    (simAnn pke ks.1 ks.2 msg (pke.encrypt ks.1 msg y₀.1)) (SimInv pke ks.1 ks.2 msg y₀.1 δk γ)
    (fun t s q h => SimInv.step hδ hγ t s q h) _ _ _ hinit hy₁
  exact FinInv.of_annCheck hγ ⟨h₁.2.1, h₁.2.2.2.1, h₁.2.2.2.2⟩ hy₂

end annotated

variable [SampleableType R]

/-- **The decryption bad event.** Fix a key pair whose decryption fails on every plaintext with
probability at most `δk` over the coins, and let the scheme be `γ`-spread. Then `badRun` returns
`true` with probability at most `(qH + qP) * δk + qV * γ`. -/
theorem prEvent_badRun_le (qH qP qV : ℕ)
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (hq : OW_PCVA_Adversary.MakesAtMostQueries adversary qH qP qV) {δk γ : ℝ≥0∞}
    (ks : PK × SK) (msg : M)
    (hδ : ∀ m, Pr{let r ← $ᵗ R}[pke.decrypt ks.2 (pke.encrypt ks.1 m r) ≠ some m] ≤ δk)
    (hγ : pke.gammaSpread γ) :
    Pr{let b ← badRun pke adversary ks msg}[b = true] ≤ (qH + qP) * δk + qV * γ := by
  classical
  let := Fintype.ofFinite R
  have hδ' : ∀ m, ((badSet pke ks.1 ks.2 m).card : ℝ≥0∞) / Nat.card R ≤ δk := fun m => by
    refine le_trans (le_of_eq ?_) (hδ m)
    rw [SampleableType.prEvent_uniformSample, Nat.card_eq_fintype_card, badSet]
  have hγ' : ∀ m c, ((preSet pke ks.1 m c).card : ℝ≥0∞) / Nat.card R ≤ γ := fun m c => by
    refine le_trans (le_of_eq ?_) (hγ ks.1 m c)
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
  have hpay : ∀ z ∈ support W, z.2.2.2 ≤ (qH + qP) * δk + qV * γ := by
    intro z hz
    obtain ⟨l₁, l₂⟩ := hlen z hz
    refine (support_run_annProg pke adversary ks msg hδ' hγ' hz).2.trans ?_
    rw [mul_comm (δk), mul_comm γ]
    gcongr
    exact_mod_cast l₁
  calc Pr{let b ← badRun pke adversary ks msg}[b = true]
      = Pr{let z ← W}[z.1.1 = true] := by
        rw [badRun_eq, StateT.run'_eq, ← map_run_annProg]
        simp only [prEvent_norm, Functor.map_map]
        rfl
    _ ≤ Pr{let z ← W}[z.2.2.1 = true] :=
        prEvent_mono_of_support _ _ _ fun z hz =>
          (support_run_annProg pke adversary ks msg hδ' hγ' hz).1
    _ ≤ ∑' z, Pr{let u ← W}[u = z] * z.2.2.2 :=
        prEvent_flag_le_expected_paid (QueryImpl.ofLift unifSpec ProbComp) _ _
    _ ≤ ∑' z, Pr{let u ← W}[u = z] * ((qH + qP) * δk + qV * γ) := by
        refine tsum_le_tsum fun z => ?_
        by_cases hz : z ∈ support W
        · exact mul_le_mul_of_nonneg_left (hpay z hz) zero_le
        · simp [prEvent_eq_zero_of_not_mem_support _ hz]
    _ = (qH + qP) * δk + qV * γ := tsum_prEvent_mul_of_const_on_support W fun _ _ => rfl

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
        refine lintegral_mono fun ks => ?_
        let : MeasurableSpace M := ⊤
        rw [prEvent_bind_of_discrete]
        refine (lintegral_mono fun msg => prEvent_badRun_le pke qH qP qV adversary hq ks msg
          (fun m => le_iSup_of_le m le_rfl) hγ).trans ?_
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
