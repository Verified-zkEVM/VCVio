/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module

public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.Reductions

/-!
# PRF hop for the implicit-rejection U-transform

Replacing the implicit-rejection fallback `prf.eval kPrf` by a lazy random function on
ciphertexts costs at most twice the PRF advantage of `prfReduction`.
-/

public section

open OracleComp OracleSpec ENNReal
open KEMScheme PRFScheme

namespace FujisakiOkamoto.UTransformSecurity

variable {M PK SK R C KPRF K : Type}
  [DecidableEq C]
  {pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C} {prf : PRFScheme KPRF C K}

/-!
## Naturality of the IND-CCA experiment under a PRF handler

A handler `impl` on `PRFOracleSpec C K` that is transparent on lifted `ProbComp` computations
commutes with the IND-CCA experiment `ccaExp` when pushed through `simulateQ`.
-/

section Naturality

variable {m' : Type → Type} [Monad m'] [LawfulMonad m'] [MonadLiftT ProbComp m']

omit [LawfulMonad m'] in
/-- Per-query naturality of `ccaHandler`: simulating a handler's answer equals running the
handler built from the simulated coin, key, and decapsulation answers. -/
lemma simulateQ_ccaHandler [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K]
    {impl : QueryImpl (PRFOracleSpec C K) m'}
    (hlift : ∀ {α : Type} (ob : ProbComp α),
      simulateQ impl (liftM ob : OracleComp (PRFOracleSpec C K) α) = liftM ob)
    (coin : M → OracleComp (PRFOracleSpec C K) R)
    (hk : M → OracleComp (PRFOracleSpec C K) K)
    (dec : C → OracleComp (PRFOracleSpec C K) (Option K))
    (t : (IND_CCA_oracleSpec (uKEM (pke := pke) (prf := prf))).Domain) :
    simulateQ impl (ccaHandler (pke := pke) (prf := prf) coin hk dec t) =
      ccaHandler (pke := pke) (prf := prf) (fun msg => simulateQ impl (coin msg))
        (fun msg => simulateQ impl (hk msg)) (fun c => simulateQ impl (dec c)) t := by
  rcases t with (n | (msg | msg)) | c <;>
    simp only [ccaHandler, QueryImpl.add_apply_eq, QueryImpl.add_apply_inl,
      QueryImpl.add_apply_inr] <;>
    first | exact hlift _ | rfl

/-- Simulating a computation in the IND-CCA oracle interface through `ccaHandler`, then through
`impl`, is the same as simulating through the transported handler directly. -/
lemma simulateQ_simulateQ_ccaHandler
    [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K]
    {impl : QueryImpl (PRFOracleSpec C K) m'}
    (hlift : ∀ {α : Type} (ob : ProbComp α),
      simulateQ impl (liftM ob : OracleComp (PRFOracleSpec C K) α) = liftM ob)
    (coin : M → OracleComp (PRFOracleSpec C K) R)
    (hk : M → OracleComp (PRFOracleSpec C K) K)
    (dec : C → OracleComp (PRFOracleSpec C K) (Option K)) {α : Type}
    (oa : OracleComp (IND_CCA_oracleSpec (uKEM (pke := pke) (prf := prf))) α) :
    simulateQ impl (simulateQ (ccaHandler (pke := pke) (prf := prf) coin hk dec) oa) =
      simulateQ (ccaHandler (pke := pke) (prf := prf) (fun msg => simulateQ impl (coin msg))
        (fun msg => simulateQ impl (hk msg)) (fun c => simulateQ impl (dec c))) oa :=
  QueryImpl.simulateQ_simulateQ_eq_of_apply (simulateQ_ccaHandler hlift coin hk dec) oa

/-- Naturality of `ccaExp`: simulating the IND-CCA experiment in the PRF oracle world equals
running the experiment in `m'` with simulated coins, keys, decapsulations, and challenge. -/
lemma simulateQ_ccaExp [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K]
    {impl : QueryImpl (PRFOracleSpec C K) m'}
    (hlift : ∀ {α : Type} (ob : ProbComp α),
      simulateQ impl (liftM ob : OracleComp (PRFOracleSpec C K) α) = liftM ob)
    (pk : PK) (coin : M → OracleComp (PRFOracleSpec C K) R)
    (hk : M → OracleComp (PRFOracleSpec C K) K)
    (dec : C → OracleComp (PRFOracleSpec C K) (Option K))
    (chal : OracleComp (PRFOracleSpec C K) (C × K))
    (adv : IND_CCA_Adversary (uKEM (pke := pke) (prf := prf))) :
    simulateQ impl (ccaExp (m := OracleComp (PRFOracleSpec C K)) pk coin hk dec chal adv) =
      ccaExp (m := m') pk (fun msg => simulateQ impl (coin msg))
        (fun msg => simulateQ impl (hk msg)) (fun c => simulateQ impl (dec c))
        (simulateQ impl chal) adv := by
  have hite : ∀ (cStar c : C) (x : OracleComp (PRFOracleSpec C K) (Option K)),
      simulateQ impl (if c = cStar then (pure none : OracleComp (PRFOracleSpec C K) (Option K))
        else x) =
        if c = cStar then (pure none : m' (Option K)) else simulateQ impl x := by
    intro cStar c x
    split_ifs <;> simp
  unfold ccaExp
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_simulateQ_ccaHandler hlift, hlift, hite]

omit [DecidableEq C] in
/-- Naturality of `encChal` under a PRF handler. -/
lemma simulateQ_encChal [SampleableType M] {impl : QueryImpl (PRFOracleSpec C K) m'}
    (hlift : ∀ {α : Type} (ob : ProbComp α),
      simulateQ impl (liftM ob : OracleComp (PRFOracleSpec C K) α) = liftM ob)
    (pk : PK) (g : M → R) (chalKey : M → C → OracleComp (PRFOracleSpec C K) K) :
    simulateQ impl (encChal (m := OracleComp (PRFOracleSpec C K)) pke pk g chalKey) =
      encChal (m := m') pke pk g (fun msg c => simulateQ impl (chalKey msg c)) := by
  unfold encChal
  simp [simulateQ_bind, hlift]

omit [MonadLiftT ProbComp m'] in
/-- Naturality of `decapsOf` under a PRF handler. -/
lemma simulateQ_decapsOf {impl : QueryImpl (PRFOracleSpec C K) m'}
    (g : M → R) (pk : PK) (sk : SK) (hk : M → OracleComp (PRFOracleSpec C K) K)
    (fb : C → OracleComp (PRFOracleSpec C K) K) (c : C) :
    simulateQ impl (decapsOf (m := OracleComp (PRFOracleSpec C K)) pke g pk sk hk fb c) =
      decapsOf (m := m') pke g pk sk (fun msg => simulateQ impl (hk msg))
        (fun c => simulateQ impl (fb c)) c := by
  unfold decapsOf
  cases pke.decrypt sk c with
  | none => simp [simulateQ_map]
  | some msg => dsimp only; split_ifs <;> simp [simulateQ_map]

end Naturality

section Table

/-- A `ProbComp` computation lifted into the two-RO world is answered unchanged by `tableImpl`. -/
lemma simulateQ_tableImpl_liftM (g : M → R) (h : M → K) {α : Type} (ob : ProbComp α) :
    simulateQ (tableImpl g h) (liftM ob : OracleComp (uSpec M R K) α) = ob := by
  unfold tableImpl
  exact simulateQ_unifFwdAnswerImpl_liftM _ ob

/-- The `UTransform` runtime lifts `ProbComp` computations by the monad lift. -/
lemma runtime_liftProbComp [DecidableEq M] [SampleableType R] [SampleableType K]
    {α : Type} (ob : ProbComp α) :
    (UTransform.runtime (M := M) (R := R) (KD := M) (K := K)).liftProbComp ob =
      (liftM ob : OracleComp (uSpec M R K) α) := rfl

/-- A uniform query against `tableImpl g h` is answered by the uniform oracle. -/
lemma simulateQ_tableImpl_unif (g : M → R) (h : M → K) (n : unifSpec.Domain) :
    simulateQ (tableImpl g h)
      (liftM (OracleSpec.query (Sum.inl n) : OracleQuery (uSpec M R K) (unifSpec.Range n)) :
        OracleComp (uSpec M R K) (unifSpec.Range n)) =
      (liftM (unifSpec.query n) : ProbComp (unifSpec.Range n)) := by
  simp [tableImpl, unifFwdAnswerImpl]

/-- A coin query against `tableImpl g h` returns the table entry `g msg`. -/
lemma simulateQ_tableImpl_coin (g : M → R) (h : M → K) (msg : M) :
    simulateQ (tableImpl g h)
      (liftM (OracleSpec.query (Sum.inr (Sum.inl msg)) : OracleQuery (uSpec M R K) R) :
        OracleComp (uSpec M R K) R) = pure (g msg) := by
  simp [tableImpl, unifFwdAnswerImpl]
  rfl

/-- A key query against `tableImpl g h` returns the table entry `h msg`. -/
lemma simulateQ_tableImpl_key (g : M → R) (h : M → K) (msg : M) :
    simulateQ (tableImpl g h)
      (liftM (OracleSpec.query (Sum.inr (Sum.inr msg)) : OracleQuery (uSpec M R K) K) :
        OracleComp (uSpec M R K) K) = pure (h msg) := by
  simp [tableImpl, unifFwdAnswerImpl]
  rfl

/-- A coin hash query, as produced by unfolding `HasQuery`, is answered by `g msg`. -/
lemma simulateQ_tableImpl_coin_hash (g : M → R) (h : M → K) (msg : M) :
    simulateQ (tableImpl g h)
      (liftM (OracleSpec.query (Sum.inl msg) :
          OracleQuery (UTransform.hashOracleSpec M R M K) R) : OracleComp (uSpec M R K) R) =
      pure (g msg) := by
  simp [tableImpl, unifFwdAnswerImpl]
  rfl

/-- A key hash query, as produced by unfolding `HasQuery`, is answered by `h msg`. -/
lemma simulateQ_tableImpl_key_hash (g : M → R) (h : M → K) (msg : M) :
    simulateQ (tableImpl g h)
      (liftM (OracleSpec.query (Sum.inr msg) :
          OracleQuery (UTransform.hashOracleSpec M R M K) K) : OracleComp (uSpec M R K) K) =
      pure (h msg) := by
  simp [tableImpl, unifFwdAnswerImpl]
  rfl

/-- Against `tableImpl g h`, the U-transform key generation is the base key generation. -/
lemma simulateQ_tableImpl_keygen
    [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K]
    (g : M → R) (h : M → K) :
    simulateQ (tableImpl g h) (uKEM (pke := pke) (prf := prf)).keygen =
      (do
        let (pk, sk) ← pke.keygen
        let fb ← prf.keygen
        return (pk, ((pk, sk), fb)) : ProbComp _) := by
  simp [uKEM, UTransform, FujisakiOkamoto.scheme, UTransform.variant, implicitRejection,
    simulateQ_bind, simulateQ_tableImpl_liftM]

/-- Against `tableImpl g h`, U-transform encapsulation is the challenge sampler `encChal`. -/
lemma simulateQ_tableImpl_encaps
    [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K]
    (g : M → R) (h : M → K) (pk : PK) :
    simulateQ (tableImpl g h) ((uKEM (pke := pke) (prf := prf)).encaps pk) =
      encChal (m := ProbComp) pke pk g (fun msg _ => pure (h msg)) := by
  simp [uKEM, UTransform, FujisakiOkamoto.scheme, UTransform.variant, encChal,
    simulateQ_bind, simulateQ_tableImpl_liftM, simulateQ_tableImpl_coin_hash,
    simulateQ_tableImpl_key_hash]

/-- Against `tableImpl g h`, U-transform decapsulation is `decapsOf` with the PRF fallback. -/
lemma simulateQ_tableImpl_decaps
    [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K]
    (g : M → R) (h : M → K) (pk : PK) (sk : SK) (fb : KPRF)
    (c : C) :
    simulateQ (tableImpl g h) ((uKEM (pke := pke) (prf := prf)).decaps ((pk, sk), fb) c) =
      decapsOf (m := ProbComp) pke g pk sk (fun msg => pure (h msg))
        (fun c' => pure (prf.eval fb c')) c := by
  unfold decapsOf
  cases hd : pke.decrypt sk c <;>
    simp [uKEM, UTransform, FujisakiOkamoto.scheme, UTransform.variant, implicitRejection,
    hd, simulateQ_bind, simulateQ_tableImpl_coin_hash, simulateQ_tableImpl_key_hash]

/-- Per-query matching of the pre-challenge handler against `ccaHandler` with table answers. -/
lemma simulateQ_tableImpl_pre_apply
    [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K]
    (g : M → R) (h : M → K) (kp : PK × SK) (fb : KPRF)
    (t : (IND_CCA_oracleSpec (uKEM (pke := pke) (prf := prf))).Domain) :
    simulateQ (tableImpl g h)
        (IND_CCA_preChallengeImpl (uKEM (pke := pke) (prf := prf)) (kp, fb) t) =
      ccaHandler (pke := pke) (prf := prf) (fun msg => pure (g msg)) (fun msg => pure (h msg))
        (decapsOf (m := ProbComp) pke g kp.1 kp.2 (fun msg => pure (h msg))
          (fun c => pure (prf.eval fb c))) t := by
  rcases t with (n | (msg | msg)) | c
  · exact simulateQ_tableImpl_unif g h n
  · exact simulateQ_tableImpl_coin g h msg
  · exact simulateQ_tableImpl_key g h msg
  · exact simulateQ_tableImpl_decaps g h kp.1 kp.2 fb c

/-- Per-query matching of the post-challenge handler against `ccaHandler` with table answers. -/
lemma simulateQ_tableImpl_post_apply
    [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K]
    (g : M → R) (h : M → K) (kp : PK × SK) (fb : KPRF)
    (cStar : C) (t : (IND_CCA_oracleSpec (uKEM (pke := pke) (prf := prf))).Domain) :
    simulateQ (tableImpl g h)
        (IND_CCA_postChallengeImpl (uKEM (pke := pke) (prf := prf)) (kp, fb) cStar t) =
      ccaHandler (pke := pke) (prf := prf) (fun msg => pure (g msg)) (fun msg => pure (h msg))
        (fun c => if c = cStar then pure none else
          decapsOf (m := ProbComp) pke g kp.1 kp.2 (fun msg => pure (h msg))
            (fun c' => pure (prf.eval fb c')) c) t := by
  rcases t with (n | (msg | msg)) | c
  · exact simulateQ_tableImpl_unif g h n
  · exact simulateQ_tableImpl_coin g h msg
  · exact simulateQ_tableImpl_key g h msg
  · by_cases hc : c = cStar
    · simp [IND_CCA_postChallengeImpl, ccaHandler, QueryImpl.add_apply_eq,
        QueryImpl.add_apply_inr, hc]
      rfl
    · simp only [IND_CCA_postChallengeImpl, ccaHandler, QueryImpl.add_apply_eq,
        QueryImpl.add_apply_inr, hc, ↓reduceIte]
      exact simulateQ_tableImpl_decaps g h kp.1 kp.2 fb c

/-- Pre-challenge phase of the IND-CCA game against the table handler. -/
lemma simulateQ_tableImpl_pre
    [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K]
    (g : M → R) (h : M → K) (kp : PK × SK) (fb : KPRF)
    {α : Type} (oa : OracleComp (IND_CCA_oracleSpec (uKEM (pke := pke) (prf := prf))) α) :
    simulateQ (tableImpl g h)
        (simulateQ (IND_CCA_preChallengeImpl (uKEM (pke := pke) (prf := prf)) (kp, fb)) oa) =
      simulateQ (ccaHandler (pke := pke) (prf := prf) (fun msg => pure (g msg))
        (fun msg => pure (h msg))
        (decapsOf (m := ProbComp) pke g kp.1 kp.2 (fun msg => pure (h msg))
          (fun c => pure (prf.eval fb c)))) oa :=
  QueryImpl.simulateQ_simulateQ_eq_of_apply (simulateQ_tableImpl_pre_apply g h kp fb) oa

/-- Post-challenge phase of the IND-CCA game against the table handler. -/
lemma simulateQ_tableImpl_post
    [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K]
    (g : M → R) (h : M → K) (kp : PK × SK) (fb : KPRF)
    (cStar : C) {α : Type}
    (oa : OracleComp (IND_CCA_oracleSpec (uKEM (pke := pke) (prf := prf))) α) :
    simulateQ (tableImpl g h)
        (simulateQ (IND_CCA_postChallengeImpl (uKEM (pke := pke) (prf := prf))
          (kp, fb) cStar) oa) =
      simulateQ (ccaHandler (pke := pke) (prf := prf) (fun msg => pure (g msg))
        (fun msg => pure (h msg))
        (fun c => if c = cStar then pure none else
          decapsOf (m := ProbComp) pke g kp.1 kp.2 (fun msg => pure (h msg))
            (fun c' => pure (prf.eval fb c')) c)) oa :=
  QueryImpl.simulateQ_simulateQ_eq_of_apply
    (simulateQ_tableImpl_post_apply g h kp fb cStar) oa

/-- The table-level IND-CCA game is the IND-CCA experiment with the PRF key sampled first. -/
lemma realTableGame_eq [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K]
    (adv : IND_CCA_Adversary (uKEM (pke := pke) (prf := prf)))
    (g : M → R) (h : M → K) :
    realTableGame adv g h =
      (do
        let (pk, sk) ← pke.keygen
        let fb ← prf.keygen
        ccaExp (m := ProbComp) pk (fun msg => pure (g msg)) (fun msg => pure (h msg))
          (decapsOf (m := ProbComp) pke g pk sk (fun msg => pure (h msg))
            (fun c => pure (prf.eval fb c)))
          (encChal (m := ProbComp) pke pk g (fun msg _ => pure (h msg))) adv) := by
  unfold realTableGame IND_CCA_Game ccaExp
  simp [simulateQ_bind, runtime_liftProbComp, simulateQ_tableImpl_liftM,
    simulateQ_tableImpl_keygen, simulateQ_tableImpl_encaps, simulateQ_tableImpl_pre,
    simulateQ_tableImpl_post, bind_assoc]

end Table

section PrfSide

omit [DecidableEq C] in
/-- Lifted `ProbComp` computations pass through the real PRF handler unchanged. -/
lemma simulateQ_prfRealQueryImpl_probComp (k : KPRF) {α : Type} (ob : ProbComp α) :
    simulateQ (prf.prfRealQueryImpl k) (liftM ob : OracleComp (PRFOracleSpec C K) α) =
      liftM ob := by
  rw [← OracleComp.liftComp_eq_liftM]
  exact simulateQ_prfRealQueryImpl_liftComp prf k ob

/-- Lifted `ProbComp` computations pass through the ideal PRF handler, threading the cache. -/
lemma simulateQ_prfIdealQueryImpl_probComp [SampleableType K] {α : Type} (ob : ProbComp α) :
    simulateQ (prfIdealQueryImpl (D := C) (R := K))
        (liftM ob : OracleComp (PRFOracleSpec C K) α) =
      (liftM ob : StateT (C →ₒ K).QueryCache ProbComp α) := by
  rw [← OracleComp.liftComp_eq_liftM]
  exact simulateQ_prfIdealQueryImpl_liftComp ob

/-- Under the real PRF handler with key `k`, `prfReduction` is the table game in which the
decapsulation function is `prf.eval k`. -/
lemma simulateQ_prfRealQueryImpl_prfReduction
    [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K]
    [Fintype M]
    (adv : IND_CCA_Adversary (uKEM pke prf)) (k : KPRF) :
    simulateQ (prf.prfRealQueryImpl k) (prfReduction adv) =
      (do
        let g ← ($ᵗ (M → R) : ProbComp (M → R))
        let h ← ($ᵗ (M → K) : ProbComp (M → K))
        let (pk, sk) ← pke.keygen
        ccaExp (m := ProbComp) pk (fun msg => pure (g msg)) (fun msg => pure (h msg))
          (decapsOf (m := ProbComp) pke g pk sk (fun msg => pure (h msg))
            (fun c => pure (prf.eval k c)))
          (encChal (m := ProbComp) pke pk g (fun msg _ => pure (h msg))) adv) := by
  have hR : ∀ {α : Type} (ob : ProbComp α),
      simulateQ (prf.prfRealQueryImpl k) (liftM ob : OracleComp (PRFOracleSpec C K) α) =
        liftM ob := fun ob => simulateQ_prfRealQueryImpl_probComp k ob
  unfold prfReduction
  simp only [simulateQ_bind, hR, simulateQ_ccaExp hR, simulateQ_encChal hR, simulateQ_decapsOf,
    simulateQ_pure, simulateQ_prfRealQueryImpl_functionQuery]
  rfl

/-- The real PRF experiment on `prfReduction` has the same output distribution as the table game
with uniform hash tables. The PRF key is sampled first in the experiment and is moved past the
three independent samples by `evalDist_bind_bind_swap`. -/
lemma evalDist_prfRealExperiment_prfReduction
    [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K]
    [Fintype M]
    (adv : IND_CCA_Adversary (uKEM pke prf)) :
    𝒟[prf.prfRealExperiment (prfReduction adv)] =
      𝒟[do
        let g ← ($ᵗ (M → R) : ProbComp (M → R))
        let h ← ($ᵗ (M → K) : ProbComp (M → K))
        realTableGame adv g h] := by
  unfold prfRealExperiment
  simp only [simulateQ_prfRealQueryImpl_prfReduction, realTableGame_eq]
  refine (OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
  refine evalDist_bind_congr_of_support _ _ _ fun g _ => ?_
  refine (OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
  refine evalDist_bind_congr_of_support _ _ _ fun h _ => ?_
  exact OracleComp.evalDist_bind_bind_swap _ _ _

/-- The ideal PRF experiment on `prfReduction` is the fallback game with the lazy random function
answering decapsulation, run from the empty cache. -/
lemma prfIdealExperiment_prfReduction_eq
    [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K]
    [Fintype M]
    (adv : IND_CCA_Adversary (uKEM pke prf)) :
    prfIdealExperiment (prfReduction adv) =
      (do
        let g ← ($ᵗ (M → R) : ProbComp (M → R))
        let h ← ($ᵗ (M → K) : ProbComp (M → K))
        let (pk, sk) ← pke.keygen
        (ccaExp (m := StateT (C →ₒ K).QueryCache ProbComp) pk (fun msg => pure (g msg))
          (fun msg => pure (h msg))
          (decapsOf pke g pk sk (fun msg => pure (h msg)) fun c => (C →ₒ K).randomOracle c)
          (encChal pke pk g fun msg _ => pure (h msg)) adv).run' ∅) := by
  have hI : ∀ {α : Type} (ob : ProbComp α),
      simulateQ (prfIdealQueryImpl (D := C) (R := K))
          (liftM ob : OracleComp (PRFOracleSpec C K) α) =
        (liftM ob : StateT (C →ₒ K).QueryCache ProbComp α) :=
    fun ob => simulateQ_prfIdealQueryImpl_probComp ob
  unfold prfIdealExperiment prfReduction
  simp only [simulateQ_bind, hI, simulateQ_ccaExp hI, simulateQ_encChal hI, simulateQ_decapsOf,
    simulateQ_pure, simulateQ_prfIdealQueryImpl_functionQuery, StateT.run'_liftM_bind]

end PrfSide

/-- PRF hop. Replacing the implicit-rejection fallback by a lazy random function costs at most
twice the PRF advantage of `prfReduction`. That advantage is the gap between the success
probabilities of the real game and game G1, and `boolBias_le_add_two_mul_boolDist` bounds the
real bias by the G1 bias plus twice that gap. -/
theorem hop_prf [DecidableEq M] [SampleableType M] [SampleableType R] [SampleableType K]
    [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    IND_CCA_Advantage UTransform.runtime adv ≤
      fallbackLazyBias adv + 2 * prf.prfAdvantage (prfReduction adv) := by
  rw [IND_CCA_Advantage_eq_realTableBias]
  unfold realTableBias fallbackLazyBias PRFScheme.prfAdvantage
  rw [evalDist_prfRealExperiment_prfReduction, prfIdealExperiment_prfReduction_eq]
  exact MeasureTheory.Measure.boolBias_le_add_two_mul_boolDist _ _

end FujisakiOkamoto.UTransformSecurity

end
