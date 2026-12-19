/-
Copyright (c) 2026 Recep Ertuğrul Ekşi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Recep Ertuğrul Ekşi
-/

module
public import VCVio.CryptoFoundations.FujisakiOkamoto.TTransformReduction
import VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable
import VCVio.ProgramLogic.Relational.SimulateQ.UntilBadCoupling

/-!
# The game hop to the key-free simulation for the T transform

This file bounds the OW-PCVA advantage against the T transform by two terms of the simulated game
of HHK17, Theorem 3.1. The first is the probability that the adversary, run against the key-free
simulation `TTransform.simImpl`, guesses or records the challenge message. That term is bounded in
`TTransform.prEvent_programmedRun_le_OW_CPA_Advantage`. The second is the probability of a
decryption bad event in the same run.

The proof fixes the random oracle as an eager table. With the table fixed, the real oracles and the
simulation agree until the bad event `TTransform.simBad`. Either the adversary hashed the
challenge message, or a recorded message decrypts wrongly under its coins. Otherwise some valid
ciphertext decrypts to a message that was not recorded when it was queried.

## Main definitions

* `TTransform.realRun`: the real game for a fixed key pair and challenge message.
* `TTransform.badRun`: the simulated game followed by `TTransform.badCheck`. That check reads the
  random oracle to decide the decryption part of the bad event.

## Main statements

* `TTransform.OW_PCVA_Advantage_eq_realRun`: the OW-PCVA advantage as a probability over the key
  pair, the challenge message and `realRun`.
* `TTransform.prEvent_table_real_le`: the coupling of the real oracles with the simulation for a
  fixed table.
* `TTransform.OW_PCVA_Advantage_le_programmedRun_add_badRun`: the game hop.

## References

* [HHK17] D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki-Okamoto
  Transformation*, TCC 2017, [ePrint 2017/604](https://eprint.iacr.org/2017/604), November 2, 2021
  revision: Theorem 3.1.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory OracleComp.ProgramLogic.Relational

namespace TTransform

variable {M PK SK R C : Type} [DecidableEq M] [DecidableEq C] [SampleableType R]
  (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)

/-- The random oracle answered from the eager table `g`, with uniform queries forwarded. -/
@[expose] noncomputable def tableImpl (g : M → R) : QueryImpl (oracleSpec M R) ProbComp :=
  unifFwdAnswerImpl (QueryImpl.ofFn (spec := M →ₒ R) g)

omit [DecidableEq M] [SampleableType R] in
/-- A hash query against `tableImpl g` returns the table entry. -/
lemma simulateQ_tableImpl_hash (g : M → R) (m : M) :
    simulateQ (tableImpl g)
      (liftM ((oracleSpec M R).query (.inr m)) : OracleComp (oracleSpec M R) R) = pure (g m) := by
  simp [tableImpl, unifFwdAnswerImpl]
  rfl

omit [DecidableEq M] [SampleableType R] in
/-- Against `tableImpl g`, `validTest` searches the list with the table coins. -/
lemma simulateQ_tableImpl_validTest (g : M → R) (pk : PK) (c : C) (L : List M) :
    simulateQ (tableImpl g) (validTest pke pk c L) =
      pure (L.any fun m => decide (pke.encrypt pk m (g m) = c)) := by
  induction L with
  | nil => simp [validTest]
  | cons a L ih =>
    rw [validTest, List.anyM_cons, simulateQ_bind, simulateQ_map, simulateQ_tableImpl_hash]
    by_cases h : pke.encrypt pk a (g a) = c
    · simp [h]
    · simp only [map_pure, h, decide_false, pure_bind, Bool.false_eq_true, ite_false]
      simpa [h, validTest] using ih

omit [DecidableEq M] [SampleableType R] in
/-- A random-oracle query against `tableImpl g` returns the table entry. -/
lemma simulateQ_tableImpl_query (g : M → R) (m : M) :
    simulateQ (tableImpl g)
      (liftM ((M →ₒ R).query m) : OracleComp (oracleSpec M R) R) = pure (g m) := by
  simp [tableImpl, unifFwdAnswerImpl]
  rfl

/-- Decryption of the T transform with the random oracle fixed to the table `g`: decrypt, then
accept only if re-encrypting with the table coins gives back the ciphertext. -/
@[expose] def tableDecrypt (pk : PK) (sk : SK) (g : M → R) (c : C) : Option M :=
  match pke.decrypt sk c with
  | none => none
  | some x => if pke.encrypt pk x (g x) = c then some x else none

omit [SampleableType R] in
/-- Against `tableImpl g`, the real plaintext-checking oracle compares with `tableDecrypt`. -/
lemma simulateQ_tableImpl_real_check (g : M → R) (pk : PK) (sk : SK) (cStar c : C) (m : M) :
    simulateQ (tableImpl g) (OW_PCVA_queryImpl (TTransform (m := OracleComp (oracleSpec M R)) pke)
      (pk, sk) cStar (.inr (.inl (c, m)))) =
        pure (decide (tableDecrypt pke pk sk g c = some m)) := by
  simp only [OW_PCVA_queryImpl, TTransform, TTransform.decrypt, QueryImpl.passthrough_add,
    QueryImpl.add_apply_inr]
  unfold tableDecrypt
  split
  · simp_all
  · rename_i x hx
    simp [hx, simulateQ_tableImpl_query]

omit [SampleableType R] in
/-- Against `tableImpl g`, the real validity oracle refuses the challenge and otherwise checks
that `tableDecrypt` succeeds. -/
lemma simulateQ_tableImpl_real_valid (g : M → R) (pk : PK) (sk : SK) (cStar c : C) :
    simulateQ (tableImpl g) (OW_PCVA_queryImpl (TTransform (m := OracleComp (oracleSpec M R)) pke)
      (pk, sk) cStar (.inr (.inr c))) =
        pure (if c = cStar then false else (tableDecrypt pke pk sk g c).isSome) := by
  simp only [OW_PCVA_queryImpl, TTransform, TTransform.decrypt, QueryImpl.passthrough_add,
    QueryImpl.add_apply_inr]
  by_cases hc : c = cStar
  · simp [hc]
  · simp only [hc, ite_false]
    unfold tableDecrypt
    split
    · simp_all
    · rename_i x hx
      simp [hx, simulateQ_tableImpl_query]

omit [SampleableType R] in
/-- Against `tableImpl g`, the real hash oracle returns the table entry. -/
lemma simulateQ_tableImpl_real_hash (g : M → R) (pk : PK) (sk : SK) (cStar : C) (m : M) :
    simulateQ (tableImpl g) (OW_PCVA_queryImpl (TTransform (m := OracleComp (oracleSpec M R)) pke)
      (pk, sk) cStar (.inl (.inr m))) = pure (g m) := by
  simp [OW_PCVA_queryImpl, tableImpl, unifFwdAnswerImpl]
  rfl

/-- The bad event of the hop for the table `g` and challenge message `msg`. Either `msg` is
recorded, or a recorded message other than `msg` decrypts wrongly under its table coins. Otherwise
a logged validity query is a valid ciphertext for a message not recorded before it. -/
@[expose] def simBad (pk : PK) (sk : SK) (msg : M) (g : M → R) (s : SimState M C) : Prop :=
  msg ∈ s.1 ∨ (∃ m ∈ s.1, m ≠ msg ∧ pke.decrypt sk (pke.encrypt pk m (g m)) ≠ some m) ∨
    ∃ e ∈ s.2, ∃ x, pke.decrypt sk e.1 = some x ∧ x ∉ e.2 ∧ pke.encrypt pk x (g x) = e.1

omit [DecidableEq M] [SampleableType R] in
/-- One step of `simTableImpl` runs one step of `simImpl` against the table. -/
private lemma simImpl_table_run (g : M → R) (pk : PK) (cStar : C) (t) (s : SimState M C) :
    ((tableImpl g).mapStateTBase (simImpl pke pk cStar) t).run s =
      simulateQ (tableImpl g) ((simImpl pke pk cStar t).run s) := rfl

omit [DecidableEq M] [DecidableEq C] [SampleableType R] in
/-- One step of a handler composed with `mapStateTBase`. -/
private lemma mapStateTBase_run {ι₀ ι₁ σ : Type} {spec₀ : OracleSpec ι₀} {spec₁ : OracleSpec ι₁}
    (outer : QueryImpl spec₁ ProbComp) (inner : QueryImpl spec₀ (StateT σ (OracleComp spec₁)))
    (t : spec₀.Domain) (s : σ) :
    ((outer.mapStateTBase inner) t).run s = simulateQ outer ((inner t).run s) := rfl

/-- The real OW-PCVA oracles of `TTransform pke` against the table `g`, as a handler with trivial
state. -/
@[expose] noncomputable def realTableImpl (g : M → R) (pk : PK) (sk : SK) (cStar : C) :
    QueryImpl (OW_PCVA_oracleSpec (TTransform (m := OracleComp (oracleSpec M R)) pke))
      (StateT Unit ProbComp) :=
  (tableImpl g).mapStateTBase
    ((OW_PCVA_queryImpl (TTransform (m := OracleComp (oracleSpec M R)) pke) (pk, sk)
      cStar).liftTarget (StateT Unit (OracleComp (oracleSpec M R))))

/-- The key-free simulation `simImpl` against the table `g`. -/
@[expose] noncomputable def simTableImpl (g : M → R) (pk : PK) (cStar : C) :
    QueryImpl (OW_PCVA_oracleSpec (TTransform (m := OracleComp (oracleSpec M R)) pke))
      (StateT (SimState M C) ProbComp) :=
  (tableImpl g).mapStateTBase (simImpl pke pk cStar)

omit [SampleableType R] [DecidableEq M] [DecidableEq C] in
/-- The bad event persists when the recorded messages and the validity log grow. -/
lemma simBad_mono (pk : PK) (sk : SK) (msg : M) (g : M → R) {s s' : SimState M C}
    (hs : simBad pke pk sk msg g s) (h1 : ∀ x ∈ s.1, x ∈ s'.1) (h2 : ∀ e ∈ s.2, e ∈ s'.2) :
    simBad pke pk sk msg g s' := by
  rcases hs with h | ⟨m, hm, hne⟩ | ⟨e, he, hx⟩
  · exact Or.inl (h1 _ h)
  · exact Or.inr (Or.inl ⟨m, h1 _ hm, hne⟩)
  · exact Or.inr (Or.inr ⟨e, h2 _ he, hx⟩)

omit [SampleableType R] in
/-- **Identical until bad.** For a fixed table, the real oracles and the simulation agree until
`simBad`. So the adversary wins the real game no more often than it wins the simulated game or
triggers the bad event. -/
theorem prEvent_table_real_le (g : M → R) (pk : PK) (sk : SK) (msg : M) (cStar : C)
    (oa : OracleComp (OW_PCVA_oracleSpec (TTransform (m := OracleComp (oracleSpec M R)) pke)) M) :
    Pr{let z ← (simulateQ (realTableImpl pke g pk sk cStar) oa).run Unit.unit}[z.1 = msg] ≤
      Pr{let z ← (simulateQ (simTableImpl pke g pk cStar) oa).run ([], [])}[
        z.1 = msg ∨ simBad pke pk sk msg g z.2] := by
  have h := relTriple_simulateQ_run_until_bad
    (simTableImpl pke g pk cStar) (realTableImpl pke g pk sk cStar)
    (fun _ _ => True) (simBad pke pk sk msg g) oa ?_ ?_ ([], []) () (Or.inr trivial)
  · exact prEvent_le_of_relTriple (relTriple_symm h) fun a b hab hp => by
      rcases hab with hb | ⟨he, -⟩
      · exact Or.inr hb
      · exact Or.inl (he.trans hp)
  · intro t s₁ s₂ _ hbad
    rw [simTableImpl, realTableImpl, mapStateTBase_run, mapStateTBase_run,
      QueryImpl.liftTarget_apply_run]
    rcases t with (n | m) | (⟨c, m⟩ | c)
    · have hq : (OW_PCVA_queryImpl (TTransform (m := OracleComp (oracleSpec M R)) pke) (pk, sk)
          cStar) (Sum.inl (Sum.inl n)) = liftM ((oracleSpec M R).query (.inl n)) := by
        simp [OW_PCVA_queryImpl]
      rw [simImpl_run_unif, hq, simulateQ_map, simulateQ_map]
      exact relTriple_map (relTriple_refl_of_mem_support _ fun a _ => Or.inr ⟨rfl, trivial⟩)
    · rw [simImpl_run_hash, simulateQ_map, simulateQ_tableImpl_hash, simulateQ_map,
        simulateQ_tableImpl_real_hash]
      simp only [map_pure]
      exact relTriple_pure_pure (Or.inr ⟨rfl, trivial⟩)
    · rw [simImpl_run_check, simulateQ_map, simulateQ_tableImpl_hash, simulateQ_map,
        simulateQ_tableImpl_real_check]
      simp only [map_pure]
      refine relTriple_pure_pure ?_
      by_cases hb : simBad pke pk sk msg g (s₁.1 ++ [m], s₁.2)
      · exact Or.inl hb
      refine Or.inr ⟨?_, trivial⟩
      have hm : m ≠ msg := fun h => hb (Or.inl (by simp [h]))
      have hdec : pke.decrypt sk (pke.encrypt pk m (g m)) = some m := by
        by_contra hne
        exact hb (Or.inr (Or.inl ⟨m, by simp, hm, hne⟩))
      refine decide_eq_decide.mpr ?_
      unfold tableDecrypt
      constructor
      · rintro rfl
        simp [hdec]
      · intro h
        split at h
        · simp at h
        · rename_i x hx
          split_ifs at h with he
          cases h
          exact he
    · rw [simImpl_run_valid]
      by_cases hc : c = cStar
      · simp only [hc, ite_true, simulateQ_pure, simulateQ_map, simulateQ_tableImpl_real_valid,
          map_pure]
        exact relTriple_pure_pure (Or.inr ⟨rfl, trivial⟩)
      simp only [hc, ite_false, simulateQ_map, simulateQ_tableImpl_real_valid,
        simulateQ_tableImpl_validTest, map_pure]
      refine relTriple_pure_pure ?_
      by_cases hb : simBad pke pk sk msg g (s₁.1, s₁.2 ++ [(c, s₁.1)])
      · exact Or.inl hb
      refine Or.inr ⟨?_, trivial⟩
      have hQ : msg ∉ s₁.1 := fun h => hb (Or.inl h)
      have h1 : ∀ m ∈ s₁.1, pke.decrypt sk (pke.encrypt pk m (g m)) = some m := by
        intro m hm
        by_contra hne
        exact hb (Or.inr (Or.inl ⟨m, hm, fun h => hQ (h ▸ hm), hne⟩))
      have h2 : ∀ x, pke.decrypt sk c = some x → x ∉ s₁.1 → pke.encrypt pk x (g x) ≠ c := by
        intro x hx hxQ he
        exact hb (Or.inr (Or.inr ⟨(c, s₁.1), by simp, x, hx, hxQ, he⟩))
      unfold tableDecrypt
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨m, hm, he⟩
        rw [← he, h1 m hm]
        simp
      · intro h
        split at h
        · simp at h
        · rename_i x hx
          split_ifs at h with he
          · by_cases hxQ : x ∈ s₁.1
            · exact ⟨x, hxQ, he⟩
            · exact absurd he (h2 x hx hxQ)
          · simp at h
  · intro t s hb z hz
    rw [simTableImpl, mapStateTBase_run] at hz
    rcases t with (n | m) | (⟨c, m⟩ | c)
    · rw [simImpl_run_unif, simulateQ_map, support_map] at hz
      obtain ⟨u, -, rfl⟩ := hz
      exact hb
    · rw [simImpl_run_hash, simulateQ_map, simulateQ_tableImpl_hash, map_pure, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      exact simBad_mono pke pk sk msg g hb (fun x hx => List.mem_append_left _ hx) fun e he => he
    · rw [simImpl_run_check, simulateQ_map, simulateQ_tableImpl_hash, map_pure, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      exact simBad_mono pke pk sk msg g hb (fun x hx => List.mem_append_left _ hx) fun e he => he
    · rw [simImpl_run_valid] at hz
      split_ifs at hz
      · rw [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact hb
      · rw [simulateQ_map, simulateQ_tableImpl_validTest, map_pure, support_pure,
          Set.mem_singleton_iff] at hz
        subst hz
        exact simBad_mono pke pk sk msg g hb (fun x hx => hx) fun e he => List.mem_append_left _ he

omit [DecidableEq M] [DecidableEq C] [SampleableType R] in
/-- A handler lifted to `StateT Unit` runs as the handler itself. -/
private lemma run_simulateQ_liftTarget_unit {ι ι' α : Type} {spec : OracleSpec ι}
    {spec' : OracleSpec ι'}
    (impl : QueryImpl spec (OracleComp spec')) (oa : OracleComp spec α) :
    (simulateQ (impl.liftTarget (StateT Unit (OracleComp spec'))) oa).run () =
      (fun a => (a, ())) <$> simulateQ impl oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, id_map,
      OracleQuery.input_query, StateT.run_bind, QueryImpl.liftTarget_apply_run, bind_map_left,
      map_bind]
    exact congrArg _ (funext fun u => ih u)

variable [SampleableType M]

omit [SampleableType M] in
/-- A hash query against the empty lazy cache samples a fresh answer and caches it. -/
private lemma romImpl_query_run_empty (msg : M) :
    (simulateQ (M →ₒ R).romImpl (liftM ((oracleSpec M R).query (.inr msg)) :
      OracleComp (oracleSpec M R) R)).run ∅ =
        (fun r => (r, (∅ : QueryCache M R).cacheQuery msg r)) <$> ($ᵗ R) := by
  simp

/-- The real OW-PCVA game for the key pair `ks` and challenge message `msg`, in the lazy random
oracle model. It reads the challenge coins `G(msg)`, then runs the adversary on the challenge
against the real oracles, and returns the adversary's guess. -/
@[expose] noncomputable def realRun
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (ks : PK × SK) (msg : M) : ProbComp M :=
  (simulateQ (M →ₒ R).romImpl (do
    let r ← (liftM ((oracleSpec M R).query (.inr msg)) : OracleComp (oracleSpec M R) R)
    simulateQ (OW_PCVA_queryImpl (TTransform (m := OracleComp (oracleSpec M R)) pke) ks
      (pke.encrypt ks.1 msg r)) (adversary ks.1 (pke.encrypt ks.1 msg r)))).run' ∅

/-- The OW-PCVA advantage is the probability that `realRun` returns the challenge message, over
the key pair and a uniform challenge message. -/
lemma OW_PCVA_Advantage_eq_realRun
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke)) :
    OW_PCVA_Advantage TTransform.runtime adversary =
      Pr{let ks ← pke.keygen; let msg ← $ᵗ M; let z ← realRun pke adversary ks msg}[z = msg] := by
  have hlift : ∀ {α : Type} (x : ProbComp α),
      (ProbCompRuntime.rom (M →ₒ R)).liftProbComp.toFun α x =
        (liftM x : OracleComp (TTransform.oracleSpec M R) α) := fun _ => rfl
  rw [OW_PCVA_Advantage, TTransform.runtime, ProbCompRuntime.rom_evalDist,
    ← prEvent_eq_evalDist_singleton]
  simp only [OW_PCVA_Experiment, TTransform, simulateQ_bind, StateT.run'_eq, StateT.run_bind,
    hlift, show (monadLift pke.keygen : OracleComp (TTransform.oracleSpec M R) _) = liftM pke.keygen
      from rfl, simulateQ_romImpl_liftM_run, realRun, simulateQ_pure, StateT.run_pure,
    roSim.simulateQ_HasQuery_query, QueryImpl.withCaching_apply]
  simp only [prEvent_norm, decide_eq_true_eq, StateT.run_get, QueryCache.empty_apply,
    uniformSampleImpl_apply,
    StateT.run_bind, StateT.run_monadLift, StateT.run_modifyGet, romImpl_query_run_empty,
    bind_map_left, monadLift_self]

omit [SampleableType M] [SampleableType R] in
/-- Running against `realTableImpl` is running the real oracles against the table. -/
lemma run_simulateQ_realTableImpl (g : M → R) (pk : PK) (sk : SK) (cStar : C)
    (oa : OracleComp (OW_PCVA_oracleSpec (TTransform (m := OracleComp (oracleSpec M R)) pke)) M) :
    (simulateQ (realTableImpl pke g pk sk cStar) oa).run () =
      (fun a => (a, ())) <$> simulateQ (tableImpl g)
        (simulateQ (OW_PCVA_queryImpl (TTransform (m := OracleComp (oracleSpec M R)) pke) (pk, sk)
          cStar) oa) := by
  rw [realTableImpl, ← QueryImpl.simulateQ_mapStateTBase_run, run_simulateQ_liftTarget_unit,
    simulateQ_map]

/-- The real game against the table `g`, on the challenge whose coins are `g msg`. -/
@[expose] noncomputable def realTableRun
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (g : M → R) (ks : PK × SK) (msg : M) : ProbComp (M × Unit) :=
  (simulateQ (realTableImpl pke g ks.1 ks.2 (pke.encrypt ks.1 msg (g msg)))
    (adversary ks.1 (pke.encrypt ks.1 msg (g msg)))).run ()

/-- The simulated game against the table `g`, on the challenge whose coins are `g msg`. -/
@[expose] noncomputable def simTableRun
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (g : M → R) (pk : PK) (msg : M) : ProbComp (M × SimState M C) :=
  (simulateQ (simTableImpl pke g pk (pke.encrypt pk msg (g msg)))
    (adversary pk (pke.encrypt pk msg (g msg)))).run ([], [])

omit [SampleableType M] in
/-- `realRun` with the lazy random oracle replaced by a uniform eager table. -/
theorem prEvent_realRun_eq_table [Fintype M]
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (ks : PK × SK) (msg : M) :
    Pr{let z ← realRun pke adversary ks msg}[z = msg] =
      Pr{let g ← $ᵗ (M → R); let z ← realTableRun pke adversary g ks msg}[z.1 = msg] := by
  unfold realTableRun
  let : MeasurableSpace M := ⊤
  have h := evalDist_simulateQ_romImpl_run'_eq_completeTable (spec := M →ₒ R) (do
    let r ← (liftM ((oracleSpec M R).query (.inr msg)) : OracleComp (oracleSpec M R) R)
    simulateQ (OW_PCVA_queryImpl (TTransform (m := OracleComp (oracleSpec M R)) pke) ks
      (pke.encrypt ks.1 msg r)) (adversary ks.1 (pke.encrypt ks.1 msg r))) ∅
  simp only [completeTable_empty] at h
  rw [realRun, (EvalDistEq.of_evalDist_eq h).prEvent_eq]
  simp only [prEvent_norm]
  congr 1
  refine bind_congr fun g => ?_
  rw [run_simulateQ_realTableImpl, Functor.map_map]
  change _ <$> simulateQ (tableImpl g) _ = _
  rw [simulateQ_bind, simulateQ_tableImpl_hash, pure_bind]

omit [SampleableType M] in
/-- `programmedRun` with the lazy random oracle replaced by a uniform eager table. -/
theorem prEvent_programmedRun_eq_table [Fintype M] (p : M × SimState M C → Prop)
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (pk : PK) (msg : M) :
    Pr{let z ← programmedRun pke adversary pk msg}[p z] =
      Pr{let g ← $ᵗ (M → R); let z ← simTableRun pke adversary g pk msg}[p z] := by
  unfold simTableRun
  let : MeasurableSpace (M × SimState M C) := ⊤
  have h := evalDist_simulateQ_romImpl_run'_eq_completeTable (spec := M →ₒ R) (do
    let r ← (liftM ((oracleSpec M R).query (.inr msg)) : OracleComp (oracleSpec M R) R)
    (simulateQ (simImpl pke pk (pke.encrypt pk msg r)) (adversary pk (pke.encrypt pk msg r))).run
      ([], [])) ∅
  simp only [completeTable_empty] at h
  rw [programmedRun, (EvalDistEq.of_evalDist_eq h).prEvent_eq]
  simp only [prEvent_norm]
  congr 1
  refine bind_congr fun g => ?_
  change _ <$> simulateQ (tableImpl g) _ = _
  rw [simulateQ_bind, simulateQ_tableImpl_hash, pure_bind, simTableImpl,
    QueryImpl.simulateQ_mapStateTBase_run]

/-- The decryption part of `simBad`, without the event that the challenge message is recorded. -/
@[expose] def decBad (pk : PK) (sk : SK) (msg : M) (g : M → R) (s : SimState M C) : Prop :=
  (∃ m ∈ s.1, m ≠ msg ∧ pke.decrypt sk (pke.encrypt pk m (g m)) ≠ some m) ∨
    ∃ e ∈ s.2, ∃ x, pke.decrypt sk e.1 = some x ∧ x ∉ e.2 ∧ pke.encrypt pk x (g x) = e.1

omit [SampleableType M] [DecidableEq M] [DecidableEq C] [SampleableType R] in
/-- `simBad` splits into the recorded challenge message and `decBad`. -/
lemma simBad_iff (pk : PK) (sk : SK) (msg : M) (g : M → R) (s : SimState M C) :
    simBad pke pk sk msg g s ↔ msg ∈ s.1 ∨ decBad pke pk sk msg g s := Iff.rfl

/-- Decide `decBad` for the final simulation state by reading the random oracle. It reads at each
recorded message other than `msg`, and at the decryption of each logged validity query that was
not recorded before it. -/
@[expose] def badCheck (pk : PK) (sk : SK) (msg : M) (s : SimState M C) :
    OracleComp (oracleSpec M R) Bool := do
  let b₁ ← s.1.anyM fun m =>
    if m = msg then pure false else
      (fun r => decide (pke.decrypt sk (pke.encrypt pk m r) ≠ some m)) <$>
        (liftM ((oracleSpec M R).query (.inr m)) : OracleComp (oracleSpec M R) R)
  let b₂ ← s.2.anyM fun e =>
    match pke.decrypt sk e.1 with
    | none => pure false
    | some x => if x ∈ e.2 then pure false else
      (fun r => decide (pke.encrypt pk x r = e.1)) <$>
        (liftM ((oracleSpec M R).query (.inr x)) : OracleComp (oracleSpec M R) R)
  return b₁ || b₂

omit [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] in
/-- `List.anyM` against `tableImpl g` when every test returns a fixed value. -/
private lemma simulateQ_tableImpl_anyM {α : Type} (g : M → R) (L : List α)
    (f : α → OracleComp (oracleSpec M R) Bool) (b : α → Bool)
    (hf : ∀ a, simulateQ (tableImpl g) (f a) = pure (b a)) :
    simulateQ (tableImpl g) (L.anyM f) = pure (L.any b) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.anyM_cons, simulateQ_bind, hf, pure_bind, List.any_cons]
    cases b a
    · simpa using ih
    · simp

/-- Boolean form of `decBad`. -/
@[expose] def decBadB (pk : PK) (sk : SK) (msg : M) (g : M → R) (s : SimState M C) : Bool :=
  (s.1.any fun m => decide (m ≠ msg ∧ pke.decrypt sk (pke.encrypt pk m (g m)) ≠ some m)) ||
    s.2.any fun e => match pke.decrypt sk e.1 with
      | none => false
      | some x => decide (x ∉ e.2 ∧ pke.encrypt pk x (g x) = e.1)

omit [SampleableType M] [SampleableType R] in
/-- `decBadB` decides `decBad`. -/
lemma decBadB_eq_true_iff (pk : PK) (sk : SK) (msg : M) (g : M → R) (s : SimState M C) :
    decBadB pke pk sk msg g s = true ↔ decBad pke pk sk msg g s := by
  simp only [decBadB, decBad, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
  refine or_congr Iff.rfl (exists_congr fun e => and_congr_right fun _ => ?_)
  rcases pke.decrypt sk e.1 with _ | x
  · simp
  · simp

omit [SampleableType M] [SampleableType R] in
/-- Against `tableImpl g`, `badCheck` returns `decBadB` for the table `g`. -/
lemma simulateQ_tableImpl_badCheck (g : M → R) (pk : PK) (sk : SK) (msg : M)
    (s : SimState M C) :
    simulateQ (tableImpl g) (badCheck pke pk sk msg s) = pure (decBadB pke pk sk msg g s) := by
  rw [badCheck, simulateQ_bind,
    simulateQ_tableImpl_anyM g _ _
      (fun m => decide (m ≠ msg ∧ pke.decrypt sk (pke.encrypt pk m (g m)) ≠ some m)) ?_,
    pure_bind, simulateQ_bind,
    simulateQ_tableImpl_anyM g _ _
      (fun e => match pke.decrypt sk e.1 with
        | none => false
        | some x => decide (x ∉ e.2 ∧ pke.encrypt pk x (g x) = e.1)) ?_,
    pure_bind, simulateQ_pure, decBadB]
  · intro e
    rcases pke.decrypt sk e.1 with _ | x
    · simp
    · by_cases hx : x ∈ e.2
      · simp [hx]
      · simp only [hx, ite_false]
        rw [simulateQ_map, simulateQ_tableImpl_hash]
        simp
  · intro m
    by_cases hm : m = msg
    · simp [hm]
    · simp only [hm, ite_false]
      rw [simulateQ_map, simulateQ_tableImpl_hash]
      simp [hm]

/-- The game of `programmedRun` followed by `badCheck` on its final state, for the key pair `ks`
and challenge message `msg`. -/
@[expose] noncomputable def badRun
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (ks : PK × SK) (msg : M) : ProbComp Bool :=
  (simulateQ (M →ₒ R).romImpl (do
    let r ← (liftM ((oracleSpec M R).query (.inr msg)) : OracleComp (oracleSpec M R) R)
    let z ← (simulateQ (simImpl pke ks.1 (pke.encrypt ks.1 msg r))
      (adversary ks.1 (pke.encrypt ks.1 msg r))).run ([], [])
    badCheck pke ks.1 ks.2 msg z.2)).run' ∅

omit [SampleableType M] in
/-- `badRun` with the lazy random oracle replaced by a uniform eager table. -/
theorem prEvent_badRun_eq_table [Fintype M]
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (ks : PK × SK) (msg : M) :
    Pr{let b ← badRun pke adversary ks msg}[b = true] =
      Pr{let g ← $ᵗ (M → R)
         let z ← simTableRun pke adversary g ks.1 msg}[decBadB pke ks.1 ks.2 msg g z.2 = true] := by
  unfold simTableRun
  let : MeasurableSpace Bool := ⊤
  have h := evalDist_simulateQ_romImpl_run'_eq_completeTable (spec := M →ₒ R) (do
    let r ← (liftM ((oracleSpec M R).query (.inr msg)) : OracleComp (oracleSpec M R) R)
    let z ← (simulateQ (simImpl pke ks.1 (pke.encrypt ks.1 msg r))
      (adversary ks.1 (pke.encrypt ks.1 msg r))).run ([], [])
    badCheck pke ks.1 ks.2 msg z.2) ∅
  simp only [completeTable_empty] at h
  rw [badRun, (EvalDistEq.of_evalDist_eq h).prEvent_eq]
  simp only [prEvent_norm]
  congr 1
  refine bind_congr fun g => ?_
  change _ <$> simulateQ (tableImpl g) _ = _
  rw [simulateQ_bind, simulateQ_tableImpl_hash, pure_bind, simulateQ_bind, simTableImpl,
    QueryImpl.simulateQ_mapStateTBase_run]
  simp only [simulateQ_tableImpl_badCheck, map_bind, map_pure]
  rw [map_eq_bind_pure_comp]
  rfl

/-- The game hop for a fixed key pair and challenge message. -/
theorem prEvent_realRun_le_add
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (ks : PK × SK) (msg : M) :
    Pr{let z ← realRun pke adversary ks msg}[z = msg] ≤
      Pr{let z ← programmedRun pke adversary ks.1 msg}[z.1 = msg ∨ msg ∈ z.2.1] +
        Pr{let b ← badRun pke adversary ks msg}[b = true] := by
  let := Fintype.ofFinite M
  rw [prEvent_realRun_eq_table, prEvent_programmedRun_eq_table, prEvent_badRun_eq_table]
  let : MeasurableSpace (M → R) := ⊤
  rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete, prEvent_bind_of_discrete,
    ← lintegral_add_left Measurable.of_discrete]
  refine lintegral_mono fun g => ?_
  refine (prEvent_table_real_le pke g ks.1 ks.2 msg _ _).trans ?_
  refine (prEvent_mono_of_support _ _
    (fun z => (z.1 = msg ∨ msg ∈ z.2.1) ∨ decBad pke ks.1 ks.2 msg g z.2)
    fun z _ hz => ?_).trans ((prEvent_or_le _ _ _).trans ?_)
  · rcases hz with hz | hz | hz
    exacts [Or.inl (Or.inl hz), Or.inl (Or.inr hz), Or.inr hz]
  · simp only [prEvent_norm, decBadB_eq_true_iff]
    rfl

/-- **The game hop of HHK17, Theorem 3.1.** The OW-PCVA advantage against the T transform is at
most a sum of two terms. The first is the probability that the adversary, run against the key-free
simulation, guesses or records the challenge message. The second is the probability of the
decryption bad event in that run. -/
theorem OW_PCVA_Advantage_le_programmedRun_add_badRun
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke)) :
    OW_PCVA_Advantage TTransform.runtime adversary ≤
      Pr{let ks ← pke.keygen
         let msg ← $ᵗ M
         let z ← programmedRun pke adversary ks.1 msg}[z.1 = msg ∨ msg ∈ z.2.1] +
        Pr{let ks ← pke.keygen; let msg ← $ᵗ M; let b ← badRun pke adversary ks msg}[b = true] := by
  let : MeasurableSpace (PK × SK) := ⊤
  let : MeasurableSpace M := ⊤
  rw [OW_PCVA_Advantage_eq_realRun, prEvent_bind_of_discrete, prEvent_bind_of_discrete,
    prEvent_bind_of_discrete, ← lintegral_add_left Measurable.of_discrete]
  refine lintegral_mono fun ks => ?_
  rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete, prEvent_bind_of_discrete,
    ← lintegral_add_left Measurable.of_discrete]
  exact lintegral_mono fun msg => prEvent_realRun_le_add pke adversary ks msg

end TTransform
