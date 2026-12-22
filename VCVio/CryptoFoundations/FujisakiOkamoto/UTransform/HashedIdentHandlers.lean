/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module

public import VCVio.CryptoFoundations.FujisakiOkamoto.TTransformHop
public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.Reductions
public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.HopSimulation

/-!
# Handlers of the G2 game

The lifting and logging handlers shared by the G2 game `hashedG2Trace` and its identification with
`owPcaReduction`.

* `g2Lazy`: lifts a lazily sampled table action on ciphertexts into the logged G2 state.
* `g2Log`: records a hash-queried message in the logged G2 state.

The handler step: the G2 run of `ccaExp` over `ProbComp` is the image of the `owPcaReduction` run
under the morphism `owHom`, which answers the OW-PCVA oracle by the table `g`. The final
`findM?` of `owPcaReduction` becomes the `find?` of `g2Guess`.
-/

public section

open OracleComp OracleSpec ENNReal
open KEMScheme PRFScheme

namespace FujisakiOkamoto.UTransformSecurity

section Handlers

variable {M C K : Type} [DecidableEq M]

/-- Lifts a lazily sampled table action on ciphertexts into the logged G2 state. -/
@[expose]
noncomputable def g2Lazy (x : StateT (C →ₒ K).QueryCache ProbComp K) :
    StateT (OwState M C K) ProbComp K :=
  fun s => (fun r => (r.1, (r.2, s.2))) <$> x.run s.1

/-- Records a hash-queried message in the logged G2 state. -/
@[expose]
noncomputable def g2Log (msg : M) : StateT (OwState M C K) ProbComp Unit :=
  modify fun s => (s.1, s.2 ++ [msg])

end Handlers

section Naturality

variable {M PK SK R C K KPRF : Type} [DecidableEq M] [DecidableEq C] [SampleableType M]
  [SampleableType R] [SampleableType K]
  {pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C} {prf : PRFScheme KPRF C K}

/-- The G2 run of `ccaExp` with the handlers of `hashedG2Trace`, over `ProbComp`. -/
@[expose]
noncomputable def g2Exp (adv : IND_CCA_Adversary (uKEM pke prf)) (pk : PK) (g : M → R)
    (cStar : C) : StateT (OwState M C K) ProbComp Bool :=
  ccaExp (m := StateT (OwState M C K) ProbComp) pk
    (fun msg => do
      g2Log msg
      pure (g msg))
    (fun msg => do
      g2Log msg
      g2Lazy ((C →ₒ K).randomOracle (pke.encrypt pk msg (g msg))))
    (fun c => some <$> g2Lazy ((C →ₒ K).randomOracle c))
    (do
      let k ← g2Lazy ((C →ₒ K).randomOracle cStar)
      return (cStar, k)) adv

/-- The G2 guess: the first logged message that the decryption table accepts against `cStar`. -/
@[expose]
noncomputable def g2Guess (adv : IND_CCA_Adversary (uKEM pke prf)) (pk : PK) (sk : SK)
    (g : M → R) (cStar : C) : ProbComp (Option M) := do
  let p ← (g2Exp adv pk g cStar).run ((∅ : (C →ₒ K).QueryCache), ([] : List M))
  pure (p.2.2.find? fun msg => decide (TTransform.tableDecrypt pke pk sk g cStar = some msg))

/-- The OW-PCVA oracle answered by the table `g` and the secret key, as a `ProbComp` run. -/
@[expose, simps -isSimp]
noncomputable def owImpl (g : M → R) (pk : PK) (sk : SK) (cStar : C) :
    QueryImpl (OwSpec pke) ProbComp :=
  QueryImpl.mk fun t => simulateQ (TTransform.tableImpl g)
    (OW_PCVA_queryImpl (TTransform (m := OracleComp (TTransform.oracleSpec M R)) pke) (pk, sk)
      cStar t)

/-- The logged `owPcaReduction` state, mapped to `ProbComp` by the table `g`. -/
@[expose]
noncomputable def owHom (g : M → R) (pk : PK) (sk : SK) (cStar : C) :
    StateT (OwState M C K) (OracleComp (OwSpec pke)) →ᵐ StateT (OwState M C K) ProbComp :=
  StateT.mapHom (simulateQ' (owImpl (pke := pke) g pk sk cStar))

omit [SampleableType M] [SampleableType R] in
lemma simulateQ_owImpl_liftComp_oracle (g : M → R) (pk : PK) (sk : SK) (cStar : C) {α : Type}
    (oa : OracleComp (TTransform.oracleSpec M R) α) :
    simulateQ (owImpl (pke := pke) g pk sk cStar) (OracleComp.liftComp oa (OwSpec pke)) =
      simulateQ (TTransform.tableImpl g) oa := by
  have hinl : ∀ t, owImpl (pke := pke) g pk sk cStar (.inl t) =
      TTransform.tableImpl g t := by
    intro t
    simp [owImpl, OW_PCVA_queryImpl]
  exact QueryImpl.simulateQ_liftComp_left_eq_of_apply _ _ hinl oa

omit [SampleableType M] [SampleableType R] in
lemma simulateQ_owImpl_liftM_oracle (g : M → R) (pk : PK) (sk : SK) (cStar : C) {α : Type}
    (oa : OracleComp (TTransform.oracleSpec M R) α) :
    simulateQ (owImpl (pke := pke) g pk sk cStar) (liftM oa : OracleComp (OwSpec pke) α) =
      simulateQ (TTransform.tableImpl g) oa :=
  simulateQ_owImpl_liftComp_oracle g pk sk cStar oa

omit [SampleableType M] [SampleableType R] in
lemma simulateQ_owImpl_liftM (g : M → R) (pk : PK) (sk : SK) (cStar : C) {α : Type}
    (x : ProbComp α) :
    simulateQ (owImpl (pke := pke) g pk sk cStar) (liftM x : OracleComp (OwSpec pke) α) = x := by
  have e : (liftM x : OracleComp (OwSpec pke) α) =
      OracleComp.liftComp (liftM x : OracleComp (TTransform.oracleSpec M R) α) (OwSpec pke) := by
    rfl
  rw [e, simulateQ_owImpl_liftComp_oracle]
  exact simulateQ_unifFwdAnswerImpl_liftM (QueryImpl.ofFn (spec := M →ₒ R) g) x

omit [SampleableType M] [SampleableType R] in
lemma simulateQ_owImpl_check (g : M → R) (pk : PK) (sk : SK) (cStar : C) (msg : M) :
    simulateQ (owImpl (pke := pke) g pk sk cStar)
      ((OwSpec pke).query (.inr (.inl (cStar, msg)))) =
        pure (decide (TTransform.tableDecrypt pke pk sk g cStar = some msg)) := by
  rw [simulateQ_spec_query]
  exact TTransform.simulateQ_tableImpl_real_check pke g pk sk cStar cStar msg

lemma findM?_cons_eq {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (p : α → m Bool) (a : α) (L : List α) :
    List.findM? p (a :: L) = (p a >>= fun b => match b with
      | true => pure (some a)
      | false => List.findM? p L) := by
  rw [List.findM?_eq_findSomeM? (as := a :: L), List.findSomeM?_cons,
    List.findM?_eq_findSomeM? (as := L)]
  simp only [bind_assoc, pure_bind]
  congr 1
  funext b
  cases b <;> simp

omit [SampleableType M] [SampleableType R] in
lemma simulateQ_findM_check (g : M → R) (pk : PK) (sk : SK) (cStar : C) (L : List M) :
    simulateQ (owImpl (pke := pke) g pk sk cStar)
      (L.findM? fun msg => (OwSpec pke).query (.inr (.inl (cStar, msg)))) =
        pure (L.find? fun msg =>
          decide (TTransform.tableDecrypt pke pk sk g cStar = some msg)) := by
  induction L with
  | nil => rw [List.findM?_eq_findSomeM?, List.findSomeM?_nil, simulateQ_pure, List.find?_nil]
  | cons a L ih =>
    rw [findM?_cons_eq, simulateQ_bind, simulateQ_owImpl_check, pure_bind]
    by_cases h : TTransform.tableDecrypt pke pk sk g cStar = some a
    · simp [h, List.find?]
    · simp only [h, decide_false, List.find?]
      simpa using ih

omit [DecidableEq M] [SampleableType M] [SampleableType R] in
lemma run_liftM_liftM_stateT {σ α : Type} (x : ProbComp α) (s : σ) :
    (liftM (liftM x : StateT σ (OracleComp unifSpec) α) :
      StateT σ (OracleComp (OwSpec pke)) α).run s =
      liftM ((liftM x : StateT σ (OracleComp unifSpec) α).run s) := rfl

omit [SampleableType M] [SampleableType R] [SampleableType K] in
lemma owHom_liftM (g : M → R) (pk : PK) (sk : SK) (cStar : C) {α : Type} (x : ProbComp α) :
    owHom (pke := pke) g pk sk cStar
      (liftM x : StateT (OwState M C K) (OracleComp (OwSpec pke)) α) = liftM x := by
  apply StateT.ext
  intro s
  simp only [owHom, StateT.run_mapHom]
  change simulateQ (owImpl (pke := pke) g pk sk cStar)
    ((liftM (liftM x : StateT (OwState M C K) (OracleComp unifSpec) α) :
      StateT (OwState M C K) (OracleComp (OwSpec pke)) α).run s) = _
  rw [run_liftM_liftM_stateT]
  simp [simulateQ_owImpl_liftM]

omit [SampleableType M] [SampleableType R] [SampleableType K] in
lemma owHom_logMsg (g : M → R) (pk : PK) (sk : SK) (cStar : C) (msg : M) :
    owHom (pke := pke) (K := K) g pk sk cStar (logMsg (K := K) pke msg) = g2Log (K := K) msg := by
  apply StateT.ext
  intro s
  simp [owHom, logMsg, g2Log]

omit [SampleableType M] [SampleableType R] [SampleableType K] in
lemma owHom_coinQuery (g : M → R) (pk : PK) (sk : SK) (cStar : C) (msg : M) :
    owHom (pke := pke) g pk sk cStar
      (liftM (coinQuery pke msg) : StateT (OwState M C K) (OracleComp (OwSpec pke)) R) =
        pure (g msg) := by
  apply StateT.ext
  intro s
  have hcoin : simulateQ (owImpl (pke := pke) g pk sk cStar) (coinQuery pke msg) =
      pure (g msg) :=
    (simulateQ_owImpl_liftM_oracle (pke := pke) g pk sk cStar
      (liftM ((TTransform.oracleSpec M R).query (.inr msg)) :
        OracleComp (TTransform.oracleSpec M R) R)).trans
      (TTransform.simulateQ_tableImpl_hash g msg)
  simp [owHom, simulateQ_map, hcoin]

omit [SampleableType M] [SampleableType R] [SampleableType K] in
lemma owHom_lazyLog (g : M → R) (pk : PK) (sk : SK) (cStar : C)
    (x : StateT (C →ₒ K).QueryCache ProbComp K) :
    owHom (pke := pke) g pk sk cStar (lazyLog pke x) = g2Lazy x := by
  apply StateT.ext
  intro s
  change simulateQ (owImpl (pke := pke) g pk sk cStar)
      ((fun r => (r.1, (r.2, s.2))) <$>
        (liftM (x.run s.1) : OracleComp (OwSpec pke) (K × (C →ₒ K).QueryCache))) =
      (fun r => (r.1, (r.2, s.2))) <$> x.run s.1
  rw [simulateQ_map, simulateQ_owImpl_liftM]

/-- The `ccaExp` run of `owPcaReduction`, mapped to `ProbComp`, is the G2 run. -/
lemma owHom_ccaExp (g : M → R) (pk : PK) (sk : SK) (cStar : C)
    (adv : IND_CCA_Adversary (uKEM pke prf)) :
    owHom (pke := pke) g pk sk cStar
      (ccaExp (m := StateT (OwState M C K) (OracleComp (OwSpec pke))) pk
        (fun msg => do
          logMsg pke msg
          liftM (coinQuery pke msg))
        (fun msg => do
          logMsg pke msg
          let r ← liftM (coinQuery pke msg)
          lazyLog pke ((C →ₒ K).randomOracle (pke.encrypt pk msg r)))
        (fun c => some <$> lazyLog pke ((C →ₒ K).randomOracle c))
        (do
          let k ← lazyLog pke ((C →ₒ K).randomOracle cStar)
          return (cStar, k)) adv) =
      g2Exp adv pk g cStar := by
  rw [mmap_ccaExp (pke := pke) (prf := prf) (owHom g pk sk cStar)
    (fun x => owHom_liftM g pk sk cStar x)]
  unfold g2Exp
  simp only [MonadHom.mmap_bind, MonadHom.mmap_pure, owHom_logMsg, owHom_coinQuery,
    owHom_lazyLog, MonadHom.mmap_map, pure_bind]

/-- Simulating the body of `owPcaReduction` gives the G2 run followed by the `find?` outcome. -/
lemma simulateQ_owPca (g : M → R) (pk : PK) (sk : SK) (cStar : C)
    (adv : IND_CCA_Adversary (uKEM pke prf)) :
    simulateQ (owImpl (pke := pke) g pk sk cStar) (owPcaReduction adv pk cStar) =
      (g2Exp adv pk g cStar).run ((∅ : (C →ₒ K).QueryCache), ([] : List M)) >>= fun p =>
        match p.2.2.find? fun msg => decide (TTransform.tableDecrypt pke pk sk g cStar = some msg)
        with
        | some msg => pure msg
        | none => liftM ($ᵗ M : ProbComp M) := by
  have hX := congrArg (fun k => StateT.run k ((∅ : (C →ₒ K).QueryCache), ([] : List M)))
    (owHom_ccaExp (pke := pke) (prf := prf) g pk sk cStar adv)
  simp only [owHom, StateT.run_mapHom] at hX
  unfold owPcaReduction
  simp only [simulateQ_bind, hX, simulateQ_findM_check, pure_bind]
  congr 1
  funext x
  generalize List.find? (fun msg => decide (TTransform.tableDecrypt pke pk sk g cStar = some msg))
    x.2.2 = o
  cases o <;> simp [simulateQ_owImpl_liftM]

/-- The table game is the `owImpl` run of `owPcaReduction`, with the unit state appended. -/
lemma realTableRun_eq_owImpl (adv : IND_CCA_Adversary (uKEM pke prf)) (ks : PK × SK) (g : M → R)
    (m : M) :
    TTransform.realTableRun pke (owPcaReduction adv) g ks m =
      (fun a => (a, ())) <$> simulateQ (owImpl (pke := pke) g ks.1 ks.2 (pke.encrypt ks.1 m (g m)))
        (owPcaReduction adv ks.1 (pke.encrypt ks.1 m (g m))) := by
  unfold TTransform.realTableRun
  rw [TTransform.run_simulateQ_realTableImpl]
  congr 1
  exact QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => rfl) _

/-- The pointwise handler step: the G2 guess is at most the table-game output. -/
theorem prEvent_g2Guess_le (adv : IND_CCA_Adversary (uKEM pke prf)) (ks : PK × SK) (g : M → R)
    (m : M) :
    Pr{let x ← g2Guess adv ks.1 ks.2 g (pke.encrypt ks.1 m (g m))}[x = some m] ≤
      Pr{let z ← TTransform.realTableRun pke (owPcaReduction adv) g ks m}[z.1 = m] := by
  unfold g2Guess
  rw [realTableRun_eq_owImpl, simulateQ_owPca]
  refine (prEvent_bind_mono_of_forall_le (m := ProbComp)
    ((g2Exp adv ks.1 g (pke.encrypt ks.1 m (g m))).run (∅, []))
    (fun a => pure (List.find? (fun msg => decide (TTransform.tableDecrypt pke ks.1 ks.2 g
      (pke.encrypt ks.1 m (g m)) = some msg)) a.2.2))
    (fun a => (fun z => (z, ())) <$> match List.find? (fun msg => decide
      (TTransform.tableDecrypt pke ks.1 ks.2 g (pke.encrypt ks.1 m (g m)) = some msg)) a.2.2 with
      | some msg => pure msg
      | none => liftM ($ᵗ M))
    (fun y => y = some m) (fun z => z.1 = m) fun a => ?_).trans_eq ?_
  · generalize List.find? (fun msg => decide (TTransform.tableDecrypt pke ks.1 ks.2 g
      (pke.encrypt ks.1 m (g m)) = some msg)) a.2.2 = o
    cases o <;> simp [prEvent_norm]
  · simp only [prEvent_norm]

end Naturality

end FujisakiOkamoto.UTransformSecurity

end
