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
simulation agree until a bad event, which is one of three. The adversary hashed the challenge
message or submitted it to the plaintext-checking oracle. A recorded message other than the
challenge message decrypts wrongly under its coins. A validity query is a valid ciphertext whose
plaintext was not recorded before the query.

## Main definitions

* `TTransform.tableImpl`: the random oracle answered from an eager table `g`.
* `TTransform.tableDecrypt`: decryption of the T transform with the random oracle fixed to the
  table `g`.
* `TTransform.realRun`: the real game for a fixed key pair and challenge message.
* `TTransform.badRun`: the simulated game followed by `TTransform.badCheck`. That check reads the
  random oracle to decide the last two of the three events.

## Main statements

* `TTransform.prEvent_run'_romImpl_hash_bind_eq_table`: a program that first reads `G(msg)` has
  the same output law in the lazy random oracle model as against a uniform table.
* `TTransform.OW_PCVA_Advantage_eq_realRun`: the OW-PCVA advantage as a probability over the key
  pair, the challenge message and `realRun`.
* `TTransform.OW_PCVA_Advantage_le_programmedRun_add_badRun`: the game hop.

## References

* [HHK17] D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki-Okamoto
  Transformation*, TCC 2017, [ePrint 2017/604](https://eprint.iacr.org/2017/604), November 2, 2021
  revision: Theorem 3.1.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory OracleComp.ProgramLogic.Relational

namespace TTransform

variable {M PK SK R C : Type} (pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C)

/-! ## The oracles against a fixed table -/

section table

/-- The random oracle answered from the eager table `g`, with uniform queries forwarded. -/
@[expose] def tableImpl (g : M → R) : QueryImpl (oracleSpec M R) ProbComp :=
  unifFwdAnswerImpl (QueryImpl.ofFn (spec := M →ₒ R) g)

/-- A hash query against `tableImpl g` returns the table entry. -/
lemma simulateQ_tableImpl_hash (g : M → R) (m : M) :
    simulateQ (tableImpl g)
      (liftM ((oracleSpec M R).query (.inr m)) : OracleComp (oracleSpec M R) R) = pure (g m) := by
  simp [tableImpl, unifFwdAnswerImpl]
  rfl

/-- A random-oracle query against `tableImpl g` returns the table entry. -/
private lemma simulateQ_tableImpl_query (g : M → R) (m : M) :
    simulateQ (tableImpl g)
      (liftM ((M →ₒ R).query m) : OracleComp (oracleSpec M R) R) = pure (g m) :=
  simulateQ_tableImpl_hash g m

/-- The part of `simBad` that depends on the secret key: the last two events. -/
private def decBad (pk : PK) (sk : SK) (msg : M) (g : M → R) (s : SimState M C) : Prop :=
  (∃ m ∈ s.1, m ≠ msg ∧ pke.decrypt sk (pke.encrypt pk m (g m)) ≠ some m) ∨
    ∃ e ∈ s.2, ∃ x, pke.decrypt sk e.1 = some x ∧ x ∉ e.2 ∧ pke.encrypt pk x (g x) = e.1

/-- The bad event of the hop for the table `g` and challenge message `msg`. It is the disjunction
of three events, one for each hop of HHK17, Figure 6:

* `msg` is recorded. This is the flag `QUERY` of game G₃.
* A recorded message other than `msg` decrypts wrongly under its table coins. This is a
  problematic query in the hop from G₁ to G₂.
* A logged validity query is a valid ciphertext whose plaintext was not recorded before it. This
  is the case in which G₀ and G₁ answer differently. -/
private def simBad (pk : PK) (sk : SK) (msg : M) (g : M → R) (s : SimState M C) : Prop :=
  msg ∈ s.1 ∨ decBad pke pk sk msg g s

/-- The bad event persists when the recorded messages and the validity log grow. -/
private lemma simBad_mono (pk : PK) (sk : SK) (msg : M) (g : M → R) {s s' : SimState M C}
    (hs : simBad pke pk sk msg g s) (h1 : s.1 ⊆ s'.1) (h2 : s.2 ⊆ s'.2) :
    simBad pke pk sk msg g s' :=
  hs.imp (@h1 _) (.imp (fun ⟨m, hm, h⟩ => ⟨m, h1 hm, h⟩) fun ⟨e, he, h⟩ => ⟨e, h2 he, h⟩)

variable [DecidableEq C]

/-- Against `tableImpl g`, `validTest` searches the list with the table coins. -/
private lemma simulateQ_tableImpl_validTest (g : M → R) (pk : PK) (c : C) (L : List M) :
    simulateQ (tableImpl g) (validTest pke pk c L) =
      pure (L.any fun m => decide (pke.encrypt pk m (g m) = c)) := by
  simp only [validTest, simulateQ_list_anyM, simulateQ_map, simulateQ_tableImpl_hash, map_pure,
    List.anyM_pure]

/-- Decryption of the T transform with the random oracle fixed to the table `g`: decrypt, then
accept only if re-encrypting with the table coins gives back the ciphertext. -/
def tableDecrypt (pk : PK) (sk : SK) (g : M → R) (c : C) : Option M :=
  (pke.decrypt sk c).filter fun m => pke.encrypt pk m (g m) = c

/-- `tableDecrypt` returns `m` exactly when `m` is the decryption of `c` and re-encrypting `m` with
the table coins `g m` gives back `c`. -/
lemma tableDecrypt_eq_some_iff {pk : PK} {sk : SK} {g : M → R} {c : C} {m : M} :
    tableDecrypt pke pk sk g c = some m ↔
      pke.decrypt sk c = some m ∧ pke.encrypt pk m (g m) = c := by
  simp [tableDecrypt]

private lemma tableDecrypt_isSome_iff {pk : PK} {sk : SK} {g : M → R} {c : C} :
    (tableDecrypt pke pk sk g c).isSome ↔
      ∃ m, pke.decrypt sk c = some m ∧ pke.encrypt pk m (g m) = c := by
  simp [Option.isSome_iff_exists, tableDecrypt_eq_some_iff]

variable [DecidableEq M]

/-- Against `tableImpl g`, the real plaintext-checking oracle compares with `tableDecrypt`. -/
lemma simulateQ_tableImpl_real_check (g : M → R) (pk : PK) (sk : SK) (cStar c : C) (m : M) :
    simulateQ (tableImpl g) (OW_PCVA_queryImpl (TTransform (m := OracleComp (oracleSpec M R)) pke)
      (pk, sk) cStar (.inr (.inl (c, m)))) =
        pure (decide (tableDecrypt pke pk sk g c = some m)) := by
  cases h : pke.decrypt sk c <;>
    simp [OW_PCVA_queryImpl, TTransform, TTransform.decrypt, tableDecrypt, h, Option.filter,
      simulateQ_tableImpl_query]

/-- Against `tableImpl g`, the real validity oracle refuses the challenge and otherwise checks
that `tableDecrypt` succeeds. -/
private lemma simulateQ_tableImpl_real_valid (g : M → R) (pk : PK) (sk : SK) (cStar c : C) :
    simulateQ (tableImpl g) (OW_PCVA_queryImpl (TTransform (m := OracleComp (oracleSpec M R)) pke)
      (pk, sk) cStar (.inr (.inr c))) =
        pure (if c = cStar then false else (tableDecrypt pke pk sk g c).isSome) := by
  by_cases hc : c = cStar <;> cases h : pke.decrypt sk c <;>
    simp [OW_PCVA_queryImpl, TTransform, TTransform.decrypt, tableDecrypt, h, hc, Option.filter,
      simulateQ_tableImpl_query]

/-- Against `tableImpl g`, the real hash oracle returns the table entry. -/
private lemma simulateQ_tableImpl_real_hash (g : M → R) (pk : PK) (sk : SK) (cStar : C) (m : M) :
    simulateQ (tableImpl g) (OW_PCVA_queryImpl (TTransform (m := OracleComp (oracleSpec M R)) pke)
      (pk, sk) cStar (.inl (.inr m))) = pure (g m) := by
  simp [OW_PCVA_queryImpl, tableImpl, unifFwdAnswerImpl]
  rfl

/-- **Identical until bad.** For a fixed table, the real oracles and the simulation agree until
`simBad`. So the adversary wins the real game no more often than it wins the simulated game or
triggers the bad event. -/
private theorem prEvent_tableImpl_real_le_simImpl (g : M → R) (pk : PK) (sk : SK) (msg : M)
    (cStar : C)
    (oa : OracleComp (OW_PCVA_oracleSpec (TTransform (m := OracleComp (oracleSpec M R)) pke)) M) :
    Pr{let z ← simulateQ (tableImpl g) (simulateQ (OW_PCVA_queryImpl
        (TTransform (m := OracleComp (oracleSpec M R)) pke) (pk, sk) cStar) oa)}[z = msg] ≤
      Pr{let z ← simulateQ (tableImpl g)
          ((simulateQ (simImpl pke pk cStar) oa).run ([], []))}[
        z.1 = msg ∨ simBad pke pk sk msg g z.2] := by
  have h := relTriple_simulateQ_run_until_bad
    ((tableImpl g).mapStateTBase (simImpl pke pk cStar))
    ((tableImpl g ∘ₛ OW_PCVA_queryImpl (TTransform (m := OracleComp (oracleSpec M R)) pke)
      (pk, sk) cStar).liftTarget (StateT Unit ProbComp))
    (fun _ _ => True) (simBad pke pk sk msg g) oa ?_ ?_ ([], []) () (.inr trivial)
  · have h' := prEvent_le_of_relTriple (p := fun z => z.1 = msg)
      (q := fun z => z.1 = msg ∨ simBad pke pk sk msg g z.2) (relTriple_symm h)
      fun a b hab hp => hab.elim .inr fun he => .inl (he.1.trans hp)
    simpa [prEvent_norm, simulateQ_liftTarget, QueryImpl.simulateQ_compose,
      QueryImpl.simulateQ_mapStateTBase_run] using h'
  · intro t s₁ s₂ _ hbad
    simp only [QueryImpl.mapStateTBase_apply, StateT.run_mk, QueryImpl.liftTarget_apply_run,
      QueryImpl.compose_apply]
    rcases t with (n | m) | (⟨c, m⟩ | c)
    · have hq : (OW_PCVA_queryImpl (TTransform (m := OracleComp (oracleSpec M R)) pke) (pk, sk)
          cStar) (Sum.inl (Sum.inl n)) = liftM ((oracleSpec M R).query (.inl n)) := by
        simp [OW_PCVA_queryImpl]
      rw [simImpl_run_unif, hq, simulateQ_map]
      exact relTriple_map (relTriple_refl_of_mem_support _ fun a _ => Or.inr ⟨rfl, trivial⟩)
    · rw [simImpl_run_hash, simulateQ_map, simulateQ_tableImpl_hash,
        simulateQ_tableImpl_real_hash]
      simp only [map_pure]
      exact relTriple_pure_pure (Or.inr ⟨rfl, trivial⟩)
    · rw [simImpl_run_check, simulateQ_map, simulateQ_tableImpl_hash,
        simulateQ_tableImpl_real_check]
      simp only [map_pure]
      refine relTriple_pure_pure (or_iff_not_imp_left.mpr fun hb => ⟨?_, trivial⟩)
      have hm : m ≠ msg := fun h => hb (.inl (by simp [h]))
      have hdec : pke.decrypt sk (pke.encrypt pk m (g m)) = some m := by
        by_contra hne
        exact hb (.inr (.inl ⟨m, by simp, hm, hne⟩))
      rw [decide_eq_decide, tableDecrypt_eq_some_iff]
      exact ⟨fun h => ⟨h ▸ hdec, h⟩, And.right⟩
    · rw [simImpl_run_valid]
      by_cases hc : c = cStar
      · simp only [hc, ite_true, simulateQ_pure, simulateQ_tableImpl_real_valid, map_pure]
        exact relTriple_pure_pure (.inr ⟨rfl, trivial⟩)
      simp only [hc, ite_false, simulateQ_map, simulateQ_tableImpl_real_valid,
        simulateQ_tableImpl_validTest, map_pure]
      refine relTriple_pure_pure (or_iff_not_imp_left.mpr fun hb => ⟨?_, trivial⟩)
      have h1 (m : M) (hm : m ∈ s₁.1) : pke.decrypt sk (pke.encrypt pk m (g m)) = some m := by
        by_contra hne
        exact hb (.inr (.inl ⟨m, hm, fun h => hb (.inl (h ▸ hm)), hne⟩))
      rw [Bool.eq_iff_iff, tableDecrypt_isSome_iff]
      simp only [List.any_eq_true, decide_eq_true_eq]
      refine ⟨fun ⟨m, hm, he⟩ => ⟨m, he ▸ h1 m hm, he⟩, fun ⟨x, hx, he⟩ => ⟨x, ?_, he⟩⟩
      by_contra hxs
      exact hb (.inr (.inr ⟨(c, s₁.1), by simp, x, hx, hxs, he⟩))
  · intro t s hb z hz
    simp only [QueryImpl.mapStateTBase_apply, StateT.run_mk] at hz
    refine simBad_mono pke pk sk msg g hb ?_ ?_ <;>
    · rcases t with (n | m) | (⟨c, m⟩ | c)
      on_goal 4 => by_cases hc : c = cStar
      all_goals
        simp only [simImpl_run_unif, simImpl_run_hash, simImpl_run_check, simImpl_run_valid,
          simulateQ_map, simulateQ_tableImpl_hash, simulateQ_tableImpl_validTest, map_pure,
          support_map, support_pure, Set.mem_singleton_iff, Set.mem_image, *, ite_true, ite_false,
          simulateQ_pure] at hz
        obtain ⟨u, -, rfl⟩ := hz
        simp

end table

/-! ## The games -/

section games

variable [DecidableEq M] [DecidableEq C]

/-- Decide the decryption bad event for the final simulation state by reading the random oracle:
whether a recorded message other than `msg` decrypts wrongly under its coins, or a logged validity
query is a valid ciphertext whose plaintext was not recorded before it. -/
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

/-- Against `tableImpl g`, `badCheck` decides `decBad`. -/
private lemma simulateQ_tableImpl_badCheck (g : M → R) (pk : PK) (sk : SK) (msg : M)
    (s : SimState M C) [Decidable (decBad pke pk sk msg g s)] :
    simulateQ (tableImpl g) (badCheck pke pk sk msg s) =
      pure (decide (decBad pke pk sk msg g s)) := by
  have h₁ (m : M) : simulateQ (tableImpl g) (if m = msg then pure false else
      (fun r => decide (pke.decrypt sk (pke.encrypt pk m r) ≠ some m)) <$>
        (liftM ((oracleSpec M R).query (.inr m)) : OracleComp (oracleSpec M R) R)) =
      pure (decide (m ≠ msg ∧ pke.decrypt sk (pke.encrypt pk m (g m)) ≠ some m)) := by
    split_ifs with h
    · simp [h]
    · rw [simulateQ_map, simulateQ_tableImpl_hash, map_pure]
      simp [h]
  have h₂ (e : C × List M) : simulateQ (tableImpl g) (match pke.decrypt sk e.1 with
      | none => pure false
      | some x => if x ∈ e.2 then pure false else
        (fun r => decide (pke.encrypt pk x r = e.1)) <$>
          (liftM ((oracleSpec M R).query (.inr x)) : OracleComp (oracleSpec M R) R)) =
      pure (decide (∃ x, pke.decrypt sk e.1 = some x ∧ x ∉ e.2 ∧
        pke.encrypt pk x (g x) = e.1)) := by
    rcases pke.decrypt sk e.1 with _ | x
    · simp
    · dsimp only
      split_ifs with h
      · simp [h]
      · rw [simulateQ_map, simulateQ_tableImpl_hash, map_pure]
        simp [h]
  simp only [badCheck, simulateQ_bind, simulateQ_list_anyM, h₁, h₂, List.anyM_pure, pure_bind,
    simulateQ_pure]
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, decBad]

variable [SampleableType R]

/-- A hash query against the empty lazy cache samples a fresh answer and caches it. -/
private lemma romImpl_query_run_empty (msg : M) :
    (simulateQ (M →ₒ R).romImpl (liftM ((oracleSpec M R).query (.inr msg)) :
      OracleComp (oracleSpec M R) R)).run ∅ =
        (fun r => (r, (∅ : QueryCache M R).cacheQuery msg r)) <$> ($ᵗ R) := by
  simp

/-- The real OW-PCVA game for the key pair `ks` and challenge message `msg`, in the lazy random
oracle model. It reads the challenge coins `G(msg)`, then runs the adversary on the challenge
against the real oracles, and returns the adversary's guess. -/
@[expose] def realRun
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (ks : PK × SK) (msg : M) : ProbComp M :=
  (simulateQ (M →ₒ R).romImpl (do
    let r ← (liftM ((oracleSpec M R).query (.inr msg)) : OracleComp (oracleSpec M R) R)
    simulateQ (OW_PCVA_queryImpl (TTransform (m := OracleComp (oracleSpec M R)) pke) ks
      (pke.encrypt ks.1 msg r)) (adversary ks.1 (pke.encrypt ks.1 msg r)))).run' ∅

/-- The OW-PCVA advantage is the probability that `realRun` returns the challenge message, over
the key pair and a uniform challenge message. -/
lemma OW_PCVA_Advantage_eq_realRun [SampleableType M]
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

/-- The game of `programmedRun` followed by `badCheck` on its final state, for the key pair `ks`
and challenge message `msg`. -/
@[expose] def badRun
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (ks : PK × SK) (msg : M) : ProbComp Bool :=
  (simulateQ (M →ₒ R).romImpl (do
    let r ← (liftM ((oracleSpec M R).query (.inr msg)) : OracleComp (oracleSpec M R) R)
    let z ← (simulateQ (simImpl pke ks.1 (pke.encrypt ks.1 msg r))
      (adversary ks.1 (pke.encrypt ks.1 msg r))).run ([], [])
    badCheck pke ks.1 ks.2 msg z.2)).run' ∅

/-- A program that first reads `G(msg)`, in the random oracle model from the empty cache, has the
output law of the same program against a uniform table. -/
lemma prEvent_run'_romImpl_hash_bind_eq_table [Fintype M] {α : Type} (msg : M)
    (k : R → OracleComp (oracleSpec M R) α) (p : α → Prop) :
    Pr{let z ← (simulateQ (M →ₒ R).romImpl (do
        let r ← (liftM ((oracleSpec M R).query (.inr msg)) : OracleComp (oracleSpec M R) R)
        k r)).run' ∅}[p z] =
      Pr{let g ← $ᵗ (M → R); let z ← simulateQ (tableImpl g) (k (g msg))}[p z] := by
  let : MeasurableSpace α := ⊤
  rw [(EvalDistEq.of_evalDist_eq
    (evalDist_simulateQ_romImpl_run'_eq_completeTable (spec := M →ₒ R) _ ∅)).prEvent_eq]
  simp only [completeTable_empty, prEvent_norm, simulateQ_bind]
  rfl

/-- The game hop for a fixed key pair and challenge message. -/
private theorem prEvent_realRun_le_programmedRun_add_badRun [Finite M]
    (adversary : OW_PCVA_Adversary (TTransform (m := OracleComp (oracleSpec M R)) pke))
    (ks : PK × SK) (msg : M) :
    Pr{let z ← realRun pke adversary ks msg}[z = msg] ≤
      Pr{let z ← programmedRun pke adversary ks.1 msg}[z.1 = msg ∨ msg ∈ z.2.1] +
        Pr{let b ← badRun pke adversary ks msg}[b = true] := by
  classical
  let := Fintype.ofFinite M
  let : MeasurableSpace (M → R) := ⊤
  rw [realRun, programmedRun, badRun, prEvent_run'_romImpl_hash_bind_eq_table,
    prEvent_run'_romImpl_hash_bind_eq_table, prEvent_run'_romImpl_hash_bind_eq_table,
    prEvent_bind_of_discrete, prEvent_bind_of_discrete, prEvent_bind_of_discrete,
    ← lintegral_add_left Measurable.of_discrete]
  refine lintegral_mono fun g => ?_
  refine (prEvent_tableImpl_real_le_simImpl pke g ks.1 ks.2 msg _ _).trans ?_
  refine (prEvent_mono_of_support _ _
    (fun z : M × SimState M C => (z.1 = msg ∨ msg ∈ z.2.1) ∨ decBad pke ks.1 ks.2 msg g z.2)
    fun _ _ hz => or_assoc.mpr hz).trans ((prEvent_or_le _ _ _).trans (le_of_eq ?_))
  simp only [simulateQ_bind, simulateQ_tableImpl_badCheck, prEvent_norm, decide_eq_true_eq]

/-- **The game hop of HHK17, Theorem 3.1.** The OW-PCVA advantage against the T transform is at
most a sum of two terms. The first is the probability that the adversary, run against the key-free
simulation, guesses or records the challenge message. The second is the probability of the
decryption bad event in that run. -/
theorem OW_PCVA_Advantage_le_programmedRun_add_badRun [SampleableType M]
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
  exact lintegral_mono fun msg => prEvent_realRun_le_programmedRun_add_badRun pke adversary ks msg

end games

end TTransform
