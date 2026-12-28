/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module

public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.Security

/-!
# Secret-key-free decapsulation for one phase of the implicit-rejection U-transform

A phase is a computation `oa pk` in the IND-CCA oracle world of `uKEM pke prf`: it may sample,
query the coin oracle `G`, the key oracle `H` and the decapsulation oracle. This file bounds the
distance between two runs of a phase:

* `phaseRealExperiment oa`: the real run, with key generation of `uKEM pke prf`, the lazy random
  oracles of `UTransform.runtime`, and decapsulation with the secret key and the PRF fallback;
* `phaseSimRun oa`: the secret-key-free run. It uses an eager coin table `g` and a lazy table `T`
  on ciphertexts. `T` answers a key query on `m` by `T (encrypt pk m (g m))` and a decapsulation
  query on `c` by `T c`.

`phase_boolDist_le` bounds the distance for a phase with at most `qH` hash queries, to the coin
oracle or the key oracle, and `qD` decapsulation queries. The bound is the PRF advantage of
`prfPhaseReduction oa` plus `(qH + qD + 1) * δ`.

The proof follows the whole-game hops of `UTransform/HopPrf.lean` and
`UTransform/HopSimulation.lean` with the IND-CCA experiment replaced by the phase:

1. the real run is a run against eager hash tables;
2. the PRF hop replaces the fallback `prf.eval kPrf` by a lazy random function on ciphertexts;
3. the eager key table becomes lazy, and the run is the bit of the joint run of `jointExp`;
4. the joint run and `phaseSimRun` are coupled until a touched message decrypts incorrectly;
5. that event is bounded by `prEvent_jointRun_touched_le` for the adversary `phaseAdversary oa`,
   whose joint run extends the joint run of the phase.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory
open KEMScheme PRFScheme
open OracleComp.ProgramLogic.Relational

namespace FujisakiOkamoto.UTransformSecurity

section projP

variable {M PK SK R C K : Type}

/-- The projection of the joint state onto the fallback cache and the key cache. -/
private def projP (s : JointState M K C) : (C →ₒ K).QueryCache × (M →ₒ K).QueryCache :=
  (s.1.2, s.1.1)

private lemma projP_jointLog (f : JointLog M → JointLog M) :
    ProjComm projP (jointLog (K := K) (C := C) f) (pure ()) := fun s => by
  simp [jointLog_run, projP]

private lemma projP_keyRead [DecidableEq M] [SampleableType K] (msg : M) :
    ProjComm projP (jointKeyRead (K := K) (C := C) msg) (lazyHom (keyQ msg)) := fun s => by
  simp [jointKeyRead_run, lazyHom_keyQ_run, projP]

private lemma projP_fallback [DecidableEq M] [DecidableEq C] [SampleableType K] (c : C) :
    ProjComm projP (jointFallback (M := M) (K := K) c)
      (lazyHom (liftKS ((C →ₒ K).randomOracle c))) := fun s => by
  simp [jointFallback_run, lazyHom_liftKS_run, projP]

private lemma projP_touchDec {pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C} (sk : SK)
    (c : C) : ProjComm projP (jointTouchDec (K := K) pke sk c) (pure ()) := by
  unfold jointTouchDec
  split
  · exact projP_jointLog _
  · exact ProjComm.pure ()

end projP

variable {M PK SK R C KPRF K : Type}
  [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
  {pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C} {prf : PRFScheme KPRF C K}

/-! ## Phases and their runs -/

variable (pke prf) in
/-- A phase in the IND-CCA oracle world of `uKEM pke prf`: given the public key, a computation that
may sample, query the coin and key oracles, and query the decapsulation oracle. -/
abbrev Phase (α : Type) : Type := PK → OracleComp (IND_CCA_oracleSpec (uKEM pke prf)) α

/-- Query budget of a phase: for every public key, at most `qH` hash queries, to the coin oracle
or the key oracle (index `.inl (.inr _)`), and at most `qD` decapsulation queries (index
`.inr _`). -/
@[expose]
def Phase.MakesAtMostQueries {α : Type} (oa : Phase pke prf α) (qH qD : ℕ) : Prop :=
  ∀ pk, (oa pk).IsQueryBoundP (· matches .inl (.inr _)) qH ∧
    (oa pk).IsQueryBoundP (· matches .inr _) qD

/-- The real run of a phase: key generation of `uKEM pke prf`, then the phase answered by the
pre-challenge oracles of the IND-CCA game, in the hash-oracle world of the U-transform. -/
@[expose]
noncomputable def phaseRealExperiment (oa : Phase pke prf Bool) :
    OracleComp (uSpec M R K) Bool := do
  let (pk, sk) ← (uKEM pke prf).keygen
  simulateQ ((uKEM pke prf).IND_CCA_preChallengeImpl sk) (oa pk)

/-- The secret-key-free run of a phase. It uses an eager coin table `g` and a lazy table `T` on
ciphertexts. `T` answers a key query on `m` by `T (encrypt pk m (g m))` and a decapsulation query
on `c` by `T c`. -/
@[expose]
noncomputable def phaseSimRun [Fintype M] (oa : Phase pke prf Bool) : ProbComp Bool := do
  let g ← $ᵗ (M → R)
  let (pk, _) ← pke.keygen
  (simulateQ (ccaHandler (pke := pke) (prf := prf) (fun x => pure (g x)) (fKey pke pk g) fDec)
    (oa pk)).run' ∅

/-- PRF reduction for a phase. It samples eager coin and key tables and the keys of `pke`. It runs
the phase with decapsulation answered by `decapsOf`, whose implicit-rejection fallback is a query
to the PRF oracle. -/
@[expose]
noncomputable def prfPhaseReduction [Fintype M] (oa : Phase pke prf Bool) :
    OracleComp (PRFOracleSpec C K) Bool := do
  let g ← liftM ($ᵗ (M → R) : ProbComp (M → R))
  let h ← liftM ($ᵗ (M → K) : ProbComp (M → K))
  let (pk, sk) ← liftM (pke.keygen : ProbComp (PK × SK))
  simulateQ (ccaHandler (pke := pke) (prf := prf) (m := OracleComp (PRFOracleSpec C K))
    (fun msg => pure (g msg)) (fun msg => pure (h msg))
    (decapsOf pke g pk sk (fun msg => pure (h msg)) fun c => functionQuery c)) (oa pk)

/-- The phase as an IND-CCA adversary: the pre-challenge phase is `oa`, and the post-challenge
phase returns the bit of `oa` without queries. -/
noncomputable def phaseAdversary (oa : Phase pke prf Bool) : IND_CCA_Adversary (uKEM pke prf) where
  State := Bool
  preChallenge := oa
  postChallenge b _ _ := pure b

lemma phaseAdversary_makesAtMostQueries {oa : Phase pke prf Bool} {qH qD : ℕ}
    (hq : oa.MakesAtMostQueries qH qD) :
    IND_CCA_MakesAtMostQueries (phaseAdversary oa) qH qD 0 0 :=
  ⟨hq, fun _ _ _ => ⟨isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _⟩⟩

/-! ## Step 1: table form of the real run -/

lemma evalDist_phaseRealExperiment_eq_table [Fintype M] (oa : Phase pke prf Bool) :
    (UTransform.runtime (M := M) (R := R) (KD := M) (K := K)).evalDist
        (phaseRealExperiment oa) =
      𝒟[do
        let g ← $ᵗ (M → R)
        let h ← $ᵗ (M → K)
        simulateQ (tableImpl g h) (phaseRealExperiment oa)] := by
  unfold UTransform.runtime
  rw [ProbCompRuntime.withStateOracle_evalDist, evalDist_pair_run',
    evalDist_romImpl_run'_eq_table]

lemma simulateQ_tableImpl_phaseRealExperiment (oa : Phase pke prf Bool) (g : M → R)
    (h : M → K) :
    simulateQ (tableImpl g h) (phaseRealExperiment oa) =
      (do
        let (pk, sk) ← pke.keygen
        let fb ← prf.keygen
        simulateQ (ccaHandler (pke := pke) (prf := prf) (fun msg => pure (g msg))
          (fun msg => pure (h msg))
          (decapsOf (m := ProbComp) pke g pk sk (fun msg => pure (h msg))
            (fun c => pure (prf.eval fb c)))) (oa pk)) := by
  unfold phaseRealExperiment
  simp [simulateQ_bind, simulateQ_tableImpl_keygen, simulateQ_tableImpl_pre]

/-! ## Step 2: the PRF hop -/

lemma simulateQ_prfRealQueryImpl_prfPhaseReduction [Fintype M] (oa : Phase pke prf Bool)
    (k : KPRF) :
    simulateQ (prf.prfRealQueryImpl k) (prfPhaseReduction oa) =
      (do
        let g ← ($ᵗ (M → R) : ProbComp (M → R))
        let h ← ($ᵗ (M → K) : ProbComp (M → K))
        let (pk, sk) ← pke.keygen
        simulateQ (ccaHandler (pke := pke) (prf := prf) (fun msg => pure (g msg))
          (fun msg => pure (h msg))
          (decapsOf (m := ProbComp) pke g pk sk (fun msg => pure (h msg))
            (fun c => pure (prf.eval k c)))) (oa pk)) := by
  have hR : ∀ {α : Type} (ob : ProbComp α),
      simulateQ (prf.prfRealQueryImpl k) (liftM ob : OracleComp (PRFOracleSpec C K) α) =
        liftM ob := fun ob => simulateQ_prfRealQueryImpl_probComp k ob
  unfold prfPhaseReduction
  simp only [simulateQ_bind, hR, simulateQ_simulateQ_ccaHandler hR, simulateQ_decapsOf,
    simulateQ_pure, simulateQ_prfRealQueryImpl_functionQuery]
  rfl

/-- The real PRF experiment on `prfPhaseReduction oa` is the run of the phase against uniform hash
tables. -/
lemma evalDist_prfRealExperiment_prfPhaseReduction [Fintype M] (oa : Phase pke prf Bool) :
    𝒟[prf.prfRealExperiment (prfPhaseReduction oa)] =
      𝒟[do
        let g ← ($ᵗ (M → R) : ProbComp (M → R))
        let h ← ($ᵗ (M → K) : ProbComp (M → K))
        simulateQ (tableImpl g h) (phaseRealExperiment oa)] := by
  unfold prfRealExperiment
  simp only [simulateQ_prfRealQueryImpl_prfPhaseReduction,
    simulateQ_tableImpl_phaseRealExperiment]
  refine (OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
  refine evalDist_bind_congr_of_support _ _ _ fun g _ => ?_
  refine (OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
  refine evalDist_bind_congr_of_support _ _ _ fun h _ => ?_
  exact OracleComp.evalDist_bind_bind_swap _ _ _

/-- The ideal PRF experiment on `prfPhaseReduction oa` runs the phase with a lazy random function
as the implicit-rejection fallback. -/
lemma prfIdealExperiment_prfPhaseReduction_eq [Fintype M] (oa : Phase pke prf Bool) :
    prfIdealExperiment (prfPhaseReduction oa) =
      (do
        let g ← ($ᵗ (M → R) : ProbComp (M → R))
        let h ← ($ᵗ (M → K) : ProbComp (M → K))
        let (pk, sk) ← pke.keygen
        (simulateQ (ccaHandler (pke := pke) (prf := prf)
          (m := StateT (C →ₒ K).QueryCache ProbComp) (fun msg => pure (g msg))
          (fun msg => pure (h msg))
          (decapsOf pke g pk sk (fun msg => pure (h msg)) fun c => (C →ₒ K).randomOracle c))
          (oa pk)).run' ∅) := by
  have hI : ∀ {α : Type} (ob : ProbComp α),
      simulateQ (prfIdealQueryImpl (D := C) (R := K))
          (liftM ob : OracleComp (PRFOracleSpec C K) α) =
        (liftM ob : StateT (C →ₒ K).QueryCache ProbComp α) :=
    fun ob => simulateQ_prfIdealQueryImpl_probComp ob
  unfold prfIdealExperiment prfPhaseReduction
  simp only [simulateQ_bind, hI, simulateQ_simulateQ_ccaHandler hI, simulateQ_decapsOf,
    simulateQ_pure, simulateQ_prfIdealQueryImpl_functionQuery, StateT.run'_liftM_bind]

/-! ## Step 3: erasure of the eager key table -/

/-- The joint run of a phase: eager coin table `g`, lazy key table and fallback, and the logs of
`JointLog`. It returns the bit and whether a touched message decrypts incorrectly. -/
private noncomputable def jointPhaseRun [Fintype M] (oa : Phase pke prf Bool) :
    ProbComp (Bool × Bool) := do
  let g ← $ᵗ (M → R)
  let (pk, sk) ← pke.keygen
  let z ← (simulateQ (ccaHandler (pke := pke) (prf := prf) (jCoin g) jKey (jDec pke pk sk g))
    (oa pk)).run ((∅, ∅), JointLog.empty)
  pure (z.1, touchedBad pke pk sk g z.2.2.touched)

/-- The phase in the key-table world: key reads are queries to the key oracle, and the fallback is
a lazy table on ciphertexts. -/
private noncomputable def keyPhase (g : M → R) (pk : PK) (sk : SK) (oa : Phase pke prf Bool) :
    StateT (C →ₒ K).QueryCache (OracleComp (KeySpec M K)) Bool :=
  simulateQ (ccaHandler (pke := pke) (prf := prf) (fun x => pure (g x)) (fun x => keyQ x)
    (decapsOf pke g pk sk (fun x => keyQ x) fun c => liftKS ((C →ₒ K).randomOracle c))) (oa pk)

private lemma eagerHom_keyPhase (g : M → R) (h : M → K) (pk : PK) (sk : SK)
    (oa : Phase pke prf Bool) :
    eagerHom h (keyPhase g pk sk oa) =
      simulateQ (ccaHandler (pke := pke) (prf := prf) (fun x => pure (g x))
        (fun x => pure (h x))
        (decapsOf pke g pk sk (fun x => pure (h x)) fun c => (C →ₒ K).randomOracle c)) (oa pk) := by
  simp only [keyPhase, mmap_simulateQ, mmap_ccaHandler _ (eagerHom_liftM h), MonadHom.mmap_pure,
    eagerHom_keyQ, mmap_decapsOf, eagerHom_liftKS]

private lemma projP_jointPhase (g : M → R) (pk : PK) (sk : SK) (oa : Phase pke prf Bool) :
    ProjComm projP
      (simulateQ (ccaHandler (pke := pke) (prf := prf) (jCoin g) jKey (jDec pke pk sk g)) (oa pk))
      (lazyHom (keyPhase g pk sk oa)) := by
  simp only [keyPhase, mmap_simulateQ, mmap_ccaHandler _ lazyHom_liftM, MonadHom.mmap_pure,
    mmap_decapsOf]
  refine ProjComm.simulateQ (projComm_ccaHandler (fun x => ?_) (fun x => ?_) (fun c => ?_)) _
  · exact (projP_jointLog _).seqRight_unit (ProjComm.pure _)
  · exact (projP_jointLog _).seqRight_unit (projP_keyRead x)
  · exact (projP_touchDec sk c).seqRight_unit (projComm_decapsOf g pk sk
      (fun x => (projP_jointLog _).seqRight_unit (projP_keyRead x)) (fun c' => projP_fallback c') c)

/-- For fixed coins and keys, the run with an eager uniform key table has the law of the bit of
the joint run. -/
private lemma evalDist_eager_eq_joint [Fintype M] (g : M → R) (pk : PK) (sk : SK)
    (oa : Phase pke prf Bool) :
    𝒟[($ᵗ (M → K) : ProbComp (M → K)) >>= fun h =>
        (simulateQ (ccaHandler (pke := pke) (prf := prf)
          (m := StateT (C →ₒ K).QueryCache ProbComp) (fun msg => pure (g msg))
          (fun msg => pure (h msg))
          (decapsOf pke g pk sk (fun msg => pure (h msg)) fun c => (C →ₒ K).randomOracle c))
          (oa pk)).run' ∅] =
      𝒟[Prod.fst <$> (simulateQ (ccaHandler (pke := pke) (prf := prf) (jCoin g) jKey
        (jDec pke pk sk g)) (oa pk)).run ((∅, ∅), JointLog.empty)] := by
  have he : ∀ h : M → K,
      (simulateQ (ccaHandler (pke := pke) (prf := prf)
          (m := StateT (C →ₒ K).QueryCache ProbComp) (fun msg => pure (g msg))
          (fun msg => pure (h msg))
          (decapsOf pke g pk sk (fun msg => pure (h msg)) fun c => (C →ₒ K).randomOracle c))
          (oa pk)).run' ∅ =
        simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (spec := M →ₒ K) h))
          ((keyPhase g pk sk oa).run' ∅) := by
    intro h
    rw [← eagerHom_keyPhase, StateT.run'_eq, StateT.run'_eq, simulateQ_map]
    rfl
  simp only [he]
  have hT := evalDist_simulateQ_romImpl_run'_eq_completeTable (spec := M →ₒ K)
    ((keyPhase g pk sk oa).run' ∅) ∅
  simp only [completeTable_empty] at hT
  refine hT.symm.trans ?_
  have hP := projP_jointPhase g pk sk oa ((∅, ∅), JointLog.empty)
  change _ = (lazyHom (keyPhase g pk sk oa)).run (∅, ∅) at hP
  have hL : (simulateQ (M →ₒ K).romImpl ((keyPhase g pk sk oa).run' ∅)).run' ∅ =
      Prod.fst <$> (lazyHom (keyPhase g pk sk oa)).run (∅, ∅) := by
    change _ = Prod.fst <$> ((fun z => (z.1.1, (z.1.2, z.2))) <$>
      (simulateQ (M →ₒ K).romImpl ((keyPhase g pk sk oa).run ∅)).run ∅)
    simp [StateT.run'_eq, simulateQ_map, Functor.map_map]
  rw [hL, ← hP, Functor.map_map]
  rfl

/-- The ideal PRF experiment on `prfPhaseReduction oa` has the law of the bit of the joint run. -/
private lemma evalDist_prfIdealExperiment_prfPhaseReduction [Fintype M]
    (oa : Phase pke prf Bool) :
    𝒟[prfIdealExperiment (prfPhaseReduction oa)] = 𝒟[Prod.fst <$> jointPhaseRun oa] := by
  rw [prfIdealExperiment_prfPhaseReduction_eq]
  simp only [jointPhaseRun, map_bind, map_pure]
  refine evalDist_bind_congr_of_support _ _ _ fun g _ => ?_
  refine (OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
  refine evalDist_bind_congr_of_support _ _ _ fun kp _ => ?_
  obtain ⟨pk, sk⟩ := kp
  refine (evalDist_eager_eq_joint g pk sk oa).trans ?_
  simp [map_eq_bind_pure_comp]

/-! ## Step 4: coupling up to a touched decryption failure -/

private lemma relTriple_jointPhaseRun_phaseSimRun [Fintype M] (oa : Phase pke prf Bool) :
    RelTriple (jointPhaseRun oa) (phaseSimRun oa) (fun a b => a.2 = true ∨ a.1 = b) := by
  unfold jointPhaseRun phaseSimRun
  refine relTriple_bind (relTriple_refl _) fun g g' hg => ?_
  cases hg
  refine relTriple_bind (relTriple_refl _) fun kp kp' hkp => ?_
  cases hkp
  obtain ⟨pk, sk⟩ := kp
  dsimp only
  have hR0 : JRel pke pk sk g ((∅, ∅), JointLog.empty) (∅ : (C →ₒ K).QueryCache) :=
    { key := by simp
      fb := by simp
      tbl := by simp
      cached := by simp
      fbValid := by simp
      hashed := by simp [JointLog.empty]
      decapsed := by simp [JointLog.empty] }
  rw [StateT.run'_eq, map_eq_bind_pure_comp]
  refine relTriple_bind (relTriple_simulateQ_run_until_bad _ _
    (fun s T => JRel pke pk sk g s T ∧ s.2.chal = none)
    (fun s => touchedBad pke pk sk g s.2.touched = true) _ ?_ ?_ _ _ (Or.inr ⟨hR0, rfl⟩)) ?_
  · rintro t s T ⟨hR, hc⟩ hnb
    have htb : touchedBad pke pk sk g s.2.touched = false := by simpa using hnb
    refine relTriple_post_mono (handler_step s T hR htb
      (fun c => jDec_step c s T hR htb (by simp [hc])) t) ?_
    rintro p₁ p₂ ⟨hch, hb | ⟨heq, hR'⟩⟩
    · left
      rw [jointFlags_bad_iff, hch, hc] at hb
      simpa using hb
    · exact Or.inr ⟨heq, hR', hch.trans hc⟩
  · intro t s hb z hz
    exact touchedBad_mono pke pk sk g
      ((grows_handler pke g (fun c => grows_jDec pke pk sk g c) t s z hz).1) hb
  rintro p₁ p₂ h
  refine relTriple_pure_pure ?_
  rcases h with hb | ⟨heq, -⟩
  · exact Or.inl hb
  · exact Or.inr heq

/-- The bit of the joint run and the secret-key-free run are within the probability of a touched
decryption failure. -/
private lemma boolDist_jointPhaseRun_phaseSimRun_le [Fintype M] (oa : Phase pke prf Bool) :
    (𝒟[Prod.fst <$> jointPhaseRun oa]).boolDist 𝒟[phaseSimRun oa] ≤
      Pr{let z ← jointPhaseRun oa}[z.2 = true] := by
  have hDist : (𝒟[Prod.fst <$> jointPhaseRun oa]).boolDist 𝒟[phaseSimRun oa] ≤
      measureETVDist (Prod.fst <$> jointPhaseRun oa) (phaseSimRun oa) := by
    unfold MeasureTheory.Measure.boolDist measureETVDist
    exact MeasureTheory.Measure.absDiff_apply_le_statEDist _ _ (measurableSet_singleton true)
  refine hDist.trans ?_
  rw [← id_map (phaseSimRun oa)]
  exact measureETVDist_map_le_prEvent_of_relTriple _ _ _ _ _
    (relTriple_jointPhaseRun_phaseSimRun oa)

/-! ## Step 5: the touch bound -/

/-- A touched decryption failure of the joint run of the phase is one of the joint run of
`phaseAdversary oa`: that run extends the phase, and its touched log only grows. -/
private lemma prEvent_jointPhaseRun_le_jointRun [Fintype M] (oa : Phase pke prf Bool) :
    Pr{let z ← jointPhaseRun oa}[z.2 = true] ≤
      Pr{let z ← jointRun (phaseAdversary oa)}[z.2.touched = true] := by
  have hJ := map_jointRun_eq id (phaseAdversary oa)
  rw [id_map] at hJ
  rw [hJ]
  unfold jointPhaseRun
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun g _ => ?_
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun kp _ => ?_
  obtain ⟨pk, sk⟩ := kp
  dsimp only
  rw [jointExp, ccaExp_eq_bind_ccaRest, StateT.run_bind, bind_assoc, bind_pure_comp,
    prEvent_map]
  refine prEvent_le_prEvent_bind_of_support _ _ _ _ fun a _ ha => ?_
  refine prEvent_eq_one_of_forall_mem_support _ _ fun y hy => ?_
  rw [mem_support_bind_iff] at hy
  obtain ⟨z, hz, hy⟩ := hy
  rw [support_pure, Set.mem_singleton_iff] at hy
  subst hy
  exact touchedBad_mono pke pk sk g (grows_ccaRest (phaseAdversary oa) a.1 a.2 z hz) ha

/-! ## The phase bound -/

/-- **Secret-key-free decapsulation for one phase.** For a phase with at most `qH` hash queries
and `qD` decapsulation queries, the real run and the secret-key-free run are within the PRF
advantage of `prfPhaseReduction oa` plus `(qH + qD + 1) * δ`. -/
theorem phase_boolDist_le [Fintype M] {δ : ℝ≥0∞} (hδ : pke.deltaCorrect δ)
    (oa : Phase pke prf Bool) {qH qD : ℕ} (hq : oa.MakesAtMostQueries qH qD) :
    (UTransform.runtime.evalDist (phaseRealExperiment oa)).boolDist 𝒟[phaseSimRun oa] ≤
      prf.prfAdvantage (prfPhaseReduction oa) + ((qH + qD + 1 : ℕ) : ℝ≥0∞) * δ := by
  have hReal : UTransform.runtime.evalDist (phaseRealExperiment oa) =
      𝒟[prf.prfRealExperiment (prfPhaseReduction oa)] :=
    (evalDist_phaseRealExperiment_eq_table oa).trans
      (evalDist_prfRealExperiment_prfPhaseReduction oa).symm
  have hPrf : (𝒟[prf.prfRealExperiment (prfPhaseReduction oa)]).boolDist
      𝒟[Prod.fst <$> jointPhaseRun oa] = prf.prfAdvantage (prfPhaseReduction oa) := by
    rw [prfAdvantage, evalDist_prfIdealExperiment_prfPhaseReduction]
  have hTouch := prEvent_jointRun_touched_le hδ (phaseAdversary oa)
    (phaseAdversary_makesAtMostQueries hq)
  simp only [add_zero] at hTouch
  rw [hReal]
  refine (Measure.boolDist_triangle _ 𝒟[Prod.fst <$> jointPhaseRun oa] _).trans ?_
  rw [hPrf]
  exact add_le_add le_rfl ((boolDist_jointPhaseRun_phaseSimRun_le oa).trans
    ((prEvent_jointPhaseRun_le_jointRun oa).trans hTouch))

end FujisakiOkamoto.UTransformSecurity

end
