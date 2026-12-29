/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module

public import VCVio.CryptoFoundations.FiatShamir.Sigma.Stateful.Chain
public import VCVio.CryptoFoundations.FiatShamir.Sigma.Stateful.Compatibility
public import VCVio.CryptoFoundations.HardnessAssumptions.HardRelation
public import VCVio.EvalDist.Inequalities

import VCVio.OracleComp.Coercions.SubSpec

/-!
# Fiat-Shamir reductions for Sigma protocols

This file defines the two reductions behind the EUF-CMA security of the Fiat-Shamir
transform of a Sigma protocol and proves their quantitative bounds.

- `cmaToNmaAdv` turns an EUF-CMA adversary into a managed random-oracle NMA adversary
  (`Stateful.nmaAdvFromCmaWithFinalQuery`), and `cma_to_nma_advantage_bound` bounds the
  CMA advantage by the fork advantage of that adversary plus the simulation loss. The proof
  is discharged by the direct stateful game chain.
- `nmaReduction` turns a managed random-oracle NMA adversary into a witness-finding algorithm
  by replaying the forking lemma and applying special-soundness extraction, and
  `nma_to_hard_relation_bound` bounds its success probability in `hardRelationExperiment`.
- `cmaReduction` is the composite witness-finding algorithm.

Every bound names the reduction it is about. A statement of the form
`∃ reduction, bound ≤ Pr{let x ← hardRelationExperiment hr reduction}[x = true]` would be satisfied
by a reduction that returns a valid witness chosen classically, so it would carry no security
content. -/

@[expose] public section

namespace FiatShamir

open OracleComp OracleSpec
open scoped ENNReal
open scoped OracleSpec.PrimitiveQuery

variable {Stmt Wit Commit PrvState Chal Resp : Type} {rel : Stmt → Wit → Bool}
variable (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel)
  (hr : GenerableRelation Stmt Wit rel) (M : Type)

/-- CMA-to-NMA reduction for Fiat-Shamir signatures built from a Sigma protocol: run the
EUF-CMA adversary against simulated signing transcripts and a managed random oracle, then issue
one live random-oracle query at the forgery's hash point. -/
abbrev cmaToNmaAdv
    [DecidableEq M] [DecidableEq Commit]
    (simTranscript : Stmt → ProbComp (Commit × Chal × Resp))
    (adv : SignatureAlg.UnforgeableAdversary
      (FiatShamir.inROM σ hr M)) :
    SignatureAlg.ManagedRoNmaAdversary
      (FiatShamir.inROM σ hr M) :=
  Stateful.nmaAdvFromCmaWithFinalQuery σ hr M adv simTranscript

/-- The Fiat-Shamir EUF-CMA advantage is at most the success of the simulated CMA game, which
signs with the HVZK simulator `simTranscript` over a programmed random oracle, plus the
signing-simulation loss `qS · ζ_zk + qS · (qS + qH) · β`. The final verification hash is not
charged to the simulation. -/
theorem unforgeableAdvantage_le_cmaSim_add
    [DecidableEq M] [DecidableEq Commit] [SampleableType Chal]
    (simTranscript : Stmt → ProbComp (Commit × Chal × Resp))
    (ζ_zk : ℝ≥0∞) (hHVZK : σ.HVZK simTranscript ζ_zk)
    (β : ℝ≥0∞) (hPredSim : σ.simCommitPredictability simTranscript β)
    (adv : SignatureAlg.UnforgeableAdversary (FiatShamir.inROM σ hr M))
    (qS qH : ℕ)
    (hQ : ∀ pk, signHashQueryBound (M := M) (Commit := Commit) (Chal := Chal)
      (S' := Commit × Resp) (oa := adv.main pk) qS qH) :
    SignatureAlg.unforgeableAdvantage (runtime M) adv ≤
      Pr{let b ← (Stateful.cmaSim M Commit Chal hr simTranscript).runProb
          (Stateful.cmaInit M Commit Chal Stmt Wit)
          (Stateful.signedFreshAdv σ hr M adv)}[b = true] +
        ((qS : ℝ≥0∞) * ζ_zk + (qS : ℝ≥0∞) * (qS + qH) * β) := by
  have he := (Stateful.unforgeableAdvantage_eq_statefulPostKeygenFreshAdvantage
      (σ := σ) (hr := hr) (M := M) (Commit := Commit) (Chal := Chal) (Resp := Resp) adv).trans
    (Stateful.statefulPostKeygenFreshAdvantage_eq_cmaRealRunProb_signedFreshAdv
      (σ := σ) (hr := hr) (M := M) (Commit := Commit) (Chal := Chal) (Resp := Resp) adv)
  have hc := Stateful.signedFreshAdv_H3_bound σ hr M adv simTranscript ζ_zk β hHVZK hPredSim
    qS qH hQ
  rw [he, prEvent_eq_evalDist_singleton]
  exact (MeasureTheory.Measure.apply_true_le_add_boolDist _ _).trans
    (add_le_add le_rfl (by simpa only [Stateful.cmaH3Advantage,
      QueryImpl.Stateful.advantage] using hc))

/-- CMA-to-NMA bound for Fiat-Shamir signatures built from a Sigma protocol.

The reduction `cmaToNmaAdv` runs the CMA adversary with simulated signing transcripts and a
managed random oracle, then appends a single explicit live random-oracle query
for the forgery's hash point so that the verification challenge is part of the
forkable transcript. The quantitative
loss is the HVZK simulation cost plus the programming-collision term from
simulator commit predictability; no separate verifier-guessing slack is needed.

The bound is stated against `Fork.advantage σ hr M (cmaToNmaAdv σ hr M simTranscript adv) qH`:
the wrapped
adversary issues `qH + 1` random-oracle queries, and `Fork.forkPoint qH`
indexes `Fin (qH + 1)`, which is exactly the right number of forkable slots
(the framework's structural `+1` in `Fin (qH + 1)` is precisely the wrapper's
verifier slot). The replay-forking denominator is therefore `qH + 1`. -/
theorem cma_to_nma_advantage_bound
    [DecidableEq M] [DecidableEq Commit] [Inhabited Chal] [SampleableType Chal]
    (simTranscript : Stmt → ProbComp (Commit × Chal × Resp))
    (ζ_zk : ℝ≥0∞)
    (hHVZK : σ.HVZK simTranscript ζ_zk)
    (β : ℝ≥0∞)
    (hPredSim : σ.simCommitPredictability simTranscript β)
    (adv : SignatureAlg.UnforgeableAdversary
      (FiatShamir.inROM σ hr M))
    (qS qH : ℕ)
    (hQ : ∀ pk, signHashQueryBound (M := M) (Commit := Commit) (Chal := Chal)
      (S' := Commit × Resp) (oa := adv.main pk) qS qH) :
    SignatureAlg.unforgeableAdvantage (runtime M) adv ≤
      Fork.advantage σ hr M (cmaToNmaAdv σ hr M simTranscript adv) qH +
        (qS : ℝ≥0∞) * ζ_zk + (qS : ℝ≥0∞) * (qS + qH) * β :=
  Stateful.cma_advantage_le_fork_bound_of_h1h2 σ hr M
      simTranscript ζ_zk hHVZK β hPredSim adv qS qH hQ
      (le_of_eq <| (Stateful.unforgeableAdvantage_eq_statefulPostKeygenFreshAdvantage
          (σ := σ) (hr := hr) (M := M) (Commit := Commit) (Chal := Chal) (Resp := Resp) adv).trans
        (Stateful.statefulPostKeygenFreshAdvantage_eq_cmaRealRunProb_signedFreshAdv
          (σ := σ) (hr := hr) (M := M) (Commit := Commit) (Chal := Chal) (Resp := Resp) adv))

/-- The challenge-space reciprocal `(Fintype.card Chal)⁻¹` is finite. -/
@[aesop (rule_sets := [finiteness]) safe apply]
lemma challengeSpaceInv_ne_top [Fintype Chal] [Nonempty Chal] : challengeSpaceInv Chal ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top <|
    ENNReal.inv_le_one.2 (by exact_mod_cast Fintype.card_pos)

section nmaToExtraction

variable [DecidableEq M] [DecidableEq Commit]

/-- Replay-fork query budget for the NMA reduction: forward the `.inl unifSpec` component
live and rewind only the counted challenge oracle on the `.inr` side. -/
def nmaForkBudget (qH : ℕ) : ℕ ⊕ Unit → ℕ
  | .inl _ => 0
  | .inr () => qH

/-- Per-run invariant for the NMA replay fork. If `Fork.forkPoint qH` selects index `s`,
the cached RO value at `x.target`, the outer log's `s`-th counted-oracle response, and the
challenge under which `x.forgery` verifies all coincide. -/
private def forkSupportInvariant
    (qH : ℕ) (pk : Stmt)
    (x : Fork.Trace Commit Chal Resp M)
    (log : QueryLog (unifSpec + (Unit →ₒ Chal))) : Prop :=
  ∀ s : Fin (qH + 1),
    Fork.forkPoint Commit Chal Resp M qH x =
        some s →
    ∃ ω : Chal,
      QueryLog.getQueryValue? log (Sum.inr ()) (↑s : ℕ) = some ω ∧
      x.roCache x.target = some ω ∧
      σ.verify pk x.target.2 ω x.forgery.2.2 = true

/-- Every `(x, log)` in the support of `replayFirstRun (Fork.runTrace σ hr M nmaAdv pk)`
satisfies the per-run invariant `forkSupportInvariant`. -/
private theorem forkSupportInvariant_of_mem_replayFirstRun [SampleableType Chal]
    (nmaAdv : SignatureAlg.ManagedRoNmaAdversary
      (FiatShamir.inROM σ hr M))
    (qH : ℕ) (pk : Stmt)
    {x : Fork.Trace Commit Chal Resp M}
    {log : QueryLog (unifSpec + (Unit →ₒ Chal))}
    (h : (x, log) ∈ support (replayFirstRun (Fork.runTrace σ hr M nmaAdv pk))) :
    forkSupportInvariant σ M qH pk x log := by
  classical
  intro s hs
  have htarget : x.queryLog[(↑s : ℕ)]? = some x.target :=
    Fork.forkPoint_getElem?_eq_some_target (M := M) (Commit := Commit) (Resp := Resp)
      (Chal := Chal) hs
  have hverified : x.verified = true :=
    Fork.verified_of_forkPoint_eq_some (M := M) (Commit := Commit) (Resp := Resp)
      (Chal := Chal) hs
  obtain ⟨hslt, htgt_eq⟩ := List.getElem?_eq_some_iff.1 htarget
  obtain ⟨ω, hcache_idx, hlog⟩ :=
    Fork.runTrace_cache_outer_lockstep σ hr M nmaAdv pk h (↑s : ℕ) hslt
  rw [htgt_eq] at hcache_idx
  obtain ⟨ω', hcache', hverify⟩ :=
    Fork.exists_cached_verify_of_runTrace_verified σ hr M nmaAdv pk h hverified
  refine ⟨ω, hlog, hcache_idx, ?_⟩
  rwa [Option.some.inj (hcache'.symm.trans hcache_idx)] at hverify

/-- A successful managed-oracle fork gives two verified responses for the same
target, with distinct challenges in the live caches. -/
theorem nmaFork_pair_of_mem_support [DecidableEq Chal] [SampleableType Chal]
    (adv : SignatureAlg.ManagedRoNmaAdversary (FiatShamir.inROM σ hr M))
    (Q : ℕ) (pk : Stmt) {x y : Fork.Trace Commit Chal Resp M}
    (h : some (x, y) ∈ support (contextFork (Fork.runTrace σ hr M adv pk)
      (nmaForkBudget Q) (.inr ()) (Fork.forkPoint Commit Chal Resp M Q))) :
    ∃ (i : Fin (Q + 1)) (u v : Chal),
      Fork.forkPoint Commit Chal Resp M Q x = some i ∧
      Fork.forkPoint Commit Chal Resp M Q y = some i ∧ x.target = y.target ∧
      x.roCache x.target = some u ∧ y.roCache y.target = some v ∧ u ≠ v ∧
      σ.verify pk x.target.2 u x.forgery.2.2 = true ∧
      σ.verify pk y.target.2 v y.forgery.2.2 = true := by
  obtain ⟨_, _, i, hx, hy, hxlog, hylog, hne⟩ := contextFork_propertyTransfer
    (Fork.runTrace σ hr M adv pk) (nmaForkBudget Q) (.inr ())
    (Fork.forkPoint Commit Chal Resp M Q) (forkSupportInvariant σ M Q pk)
    (fun hz => forkSupportInvariant_of_mem_replayFirstRun σ hr M adv Q pk hz) h
  obtain ⟨u, hu, hxu, hverify⟩ := hxlog i hx
  obtain ⟨v, hv, hyv, hverify'⟩ := hylog i hy
  exact ⟨i, u, v, hx, hy,
    Fork.runTrace_target_eq_of_mem_contextFork σ hr M adv Q pk x y i h hx hy,
    hxu, hyv, fun e => hne (by rw [hu, hv, e]), hverify, hverify'⟩

variable [DecidableEq Chal] [SampleableType Wit] [SampleableType Chal]

/-- Extract from a common commitment and distinct cached challenges. Resample a witness
if either cache lookup failed or the pair does not meet these conditions. -/
def extractFromReplies (c₁ c₂ : Commit) (s₁ s₂ : Resp) (w₁ w₂ : Option Chal) :
    OracleComp (unifSpec + (Unit →ₒ Chal)) Wit :=
  if _hc : c₁ = c₂ then
    match w₁, w₂ with
    | some ω₁, some ω₂ =>
        if _hω : ω₁ ≠ ω₂ then
          liftComp (σ.extract ω₁ s₁ ω₂ s₂) (unifSpec + (Unit →ₒ Chal))
        else liftComp ($ᵗ Wit) (unifSpec + (Unit →ₒ Chal))
    | _, _ => liftComp ($ᵗ Wit) (unifSpec + (Unit →ₒ Chal))
  else
    liftComp ($ᵗ Wit) (unifSpec + (Unit →ₒ Chal))

/-- The branch the NMA extractor takes on a forking-lemma result: from two traces sharing a
commitment whose distinct cached challenges accept, run `σ.extract`; otherwise resample. This is
the post-`contextFork` continuation of `nmaForkExtract`. -/
def nmaForkExtractBranch :
    Option (Fork.Trace Commit Chal Resp M × Fork.Trace Commit Chal Resp M) →
      OracleComp (unifSpec + (Unit →ₒ Chal)) Wit
  | none => liftComp ($ᵗ Wit) (unifSpec + (Unit →ₒ Chal))
  | some (x₁, x₂) =>
    extractFromReplies σ x₁.forgery.2.1 x₂.forgery.2.1 x₁.forgery.2.2 x₂.forgery.2.2
      (x₁.roCache x₁.target) (x₂.roCache x₂.target)

/-- Witness-extraction computation used by the NMA reduction: replay the forking lemma, then
take the `nmaForkExtractBranch` continuation on the resulting trace pair. -/
def nmaForkExtract
    (nmaAdv : SignatureAlg.ManagedRoNmaAdversary
      (FiatShamir.inROM σ hr M))
    (qH : ℕ) (pk : Stmt) :
    OracleComp (unifSpec + (Unit →ₒ Chal)) Wit :=
  contextFork (Fork.runTrace σ hr M nmaAdv pk) (nmaForkBudget qH) (Sum.inr ())
    (Fork.forkPoint Commit Chal Resp M qH) >>=
    nmaForkExtractBranch (M := M) (Chal := Chal) σ

/-- NMA-to-witness reduction: run `nmaForkExtract`, answering its unit-indexed challenge oracle
with fresh uniform samples, so that the result is a `ProbComp` witness finder for
`hardRelationExperiment`. -/
def nmaReduction
    (nmaAdv : SignatureAlg.ManagedRoNmaAdversary
      (FiatShamir.inROM σ hr M))
    (qH : ℕ) : Stmt → ProbComp Wit := fun pk =>
  simulateQ (QueryImpl.ofLift unifSpec ProbComp +
    (uniformSampleImpl (spec := (Unit →ₒ Chal)))) (nmaForkExtract σ hr M nmaAdv qH pk)

variable [Fintype Chal] [Inhabited Chal]

/-- The replay experiment's challenge oracle answers uniformly; the wrapped specification combines
it with uniform selection. -/
noncomputable local instance replayChallengeUniform : UniformAnswerMeasure (Unit →ₒ Chal) :=
  UniformAnswerMeasure.ofFiniteNonempty _

/-- At a fixed statement, combine replay forking with the supported special-soundness
extractor: whenever both forked transcripts verify at the same target with distinct challenges,
extraction yields a valid witness, and the challenge oracle is answered by uniform sampling. -/
private theorem perPk_extraction_bound
    (nmaAdv : SignatureAlg.ManagedRoNmaAdversary
      (FiatShamir.inROM σ hr M))
    (qH : ℕ) (hss : σ.SpeciallySound) (pk : Stmt) :
    let acc := Pr{let t ← Fork.runTrace σ hr M nmaAdv pk}[(Fork.forkPoint _ _ _ M qH t).isSome]
    acc * (acc / (qH + 1 : ENNReal) - challengeSpaceInv Chal) ≤
      Pr{let w ← nmaReduction σ hr M nmaAdv qH pk}[rel pk w = true] := by
  classical
  let wrappedMain := Fork.runTrace σ hr M nmaAdv pk
  let cf := Fork.forkPoint Commit Chal Resp M qH
  let qb : ℕ ⊕ Unit → ℕ := nmaForkBudget qH
  have hExtract : Pr{let r ← contextFork wrappedMain qb (Sum.inr ()) cf}[r.isSome] ≤
      Pr{let w ← nmaReduction σ hr M nmaAdv qH pk}[rel pk w = true] := by
    have hsim : Pr{let w ← nmaReduction σ hr M nmaAdv qH pk}[rel pk w = true] =
        Pr{let w ← nmaForkExtract σ hr M nmaAdv qH pk}[rel pk w = true] := by
      rw [nmaReduction, (Fork.simulateQ_uniformImpl_evalDistEq _).prEvent_eq]
    rw [hsim, show nmaForkExtract σ hr M nmaAdv qH pk =
        contextFork wrappedMain qb (Sum.inr ()) cf >>=
          nmaForkExtractBranch (M := M) (Chal := Chal) σ from rfl]
    refine le_trans (le_of_eq (mul_one _).symm) (mul_le_prEvent_bind_of_forall _ _
      (fun r => r.isSome ∧ r ∈ support (contextFork wrappedMain qb (Sum.inr ()) cf)) _
      (prEvent_mono_of_support _ _ _ fun r hr hE => ⟨hE, hr⟩) fun r hrun => ?_)
    obtain ⟨⟨x₁, x₂⟩, hreq⟩ := Option.isSome_iff_exists.mp hrun.1
    obtain ⟨_, ω₁, ω₂, _, _, htgt, hcache₁, hcache₂, hω_ne, hverify₁, hverify₂⟩ :=
      nmaFork_pair_of_mem_support σ hr M nmaAdv qH pk (x := x₁) (y := x₂) (hreq ▸ hrun.2)
    simp only [Fork.Trace.target] at hcache₁ hcache₂ hverify₁ hverify₂
    have hc_eq : x₁.forgery.2.1 = x₂.forgery.2.1 := congrArg Prod.snd htgt
    -- On the live fork event, the branch reduces to the witness extractor `σ.extract`.
    have hbranch : nmaForkExtractBranch (M := M) (Chal := Chal) σ r =
        liftComp (σ.extract ω₁ x₁.forgery.2.2 ω₂ x₂.forgery.2.2) (Fork.wrappedSpec Chal) := by
      rw [hreq]
      simp only [nmaForkExtractBranch, extractFromReplies, Fork.Trace.target, hcache₁, hcache₂,
        dite_eq_left hc_eq, dite_eq_left hω_ne]
    -- Special soundness makes every extracted witness valid.
    rw [hbranch]
    refine (prEvent_eq_one_of_forall_mem_support _ _ fun w hw => ?_).ge
    rw [support_liftComp] at hw
    exact SigmaProtocol.extract_sound_of_speciallySoundAt σ (hss pk) hω_ne hverify₁
      (hc_eq.symm ▸ hverify₂) hw
  exact (Fork.replaySuccessBound σ hr M nmaAdv qH pk
    (Fork.runTrace_forkPoint_CfReachable (σ := σ) (hr := hr) (M := M) nmaAdv qH pk)).trans
    hExtract

/-- The named replay extractor's valid-witness probability at a fixed statement.
`acc` is forkable acceptance, whose identification with actual verification requires a
final verifier query and a query bound on the wrapped prover. Failed forks use the
reduction's explicit uniform-witness fallback. -/
theorem pointwise_extraction_bound
    (nmaAdv : SignatureAlg.ManagedRoNmaAdversary
      (FiatShamir.inROM σ hr M))
    (qH : ℕ) (hss : σ.SpeciallySound) (pk : Stmt) :
    let acc := Pr{let t ← Fork.runTrace σ hr M nmaAdv pk}[(Fork.forkPoint _ _ _ M qH t).isSome]
    acc * (acc / (qH + 1 : ENNReal) - challengeSpaceInv Chal) ≤
      Pr{let w ← nmaReduction σ hr M nmaAdv qH pk}[rel pk w = true] :=
  perPk_extraction_bound σ hr M nmaAdv qH hss pk

/-- NMA-to-extraction via the forking lemma and special soundness: the witness-finding
algorithm `nmaReduction σ hr M nmaAdv qH` succeeds in `hardRelationExperiment` with probability at
least `acc · (acc / (qH + 1) - 1/|Chal|)`, where `acc` is the fork advantage of `nmaAdv`.

The parameter `qH` is the *fork slot parameter* passed to `Fork.forkPoint qH`,
i.e., the number of `Fin (qH + 1)` candidate target positions over which the
replay-forking lemma sums. It is *not* required to be a valid query bound on
the adversary: callers may supply a wrapped adversary with up to `qH + 1`
queries (the framework's structural `+1` in `Fin (qH + 1)` accommodates the
extra slot). -/
theorem nma_to_hard_relation_bound (hss : σ.SpeciallySound)
    (nmaAdv : SignatureAlg.ManagedRoNmaAdversary
      (FiatShamir.inROM σ hr M))
    (qH : ℕ) :
    Fork.advantage σ hr M nmaAdv qH *
        (Fork.advantage σ hr M nmaAdv qH / (qH + 1 : ENNReal) - challengeSpaceInv Chal) ≤
      Pr{let x ← hardRelationExperiment hr (nmaReduction σ hr M nmaAdv qH)}[x = true] := by
  let : MeasurableSpace (Stmt × Wit) := ⊤
  let acc : Stmt × Wit → ℝ≥0∞ := fun pkw =>
    Pr{let t ← Fork.runTrace σ hr M nmaAdv pkw.1}[(Fork.forkPoint Commit Chal Resp M qH t).isSome]
  let B : Stmt × Wit → ℝ≥0∞ := fun pkw =>
    Pr{let w ← nmaReduction σ hr M nmaAdv qH pkw.1}[rel pkw.1 w = true]
  -- Both sides average a per-statement quantity over the key generator.
  have hAdv : Fork.advantage σ hr M nmaAdv qH = ∫⁻ pkw, acc pkw ∂𝒟[hr.gen] := by
    rw [Fork.advantage, Fork.experiment,
      (Fork.simulateQ_uniformImpl_evalDistEq _).prEvent_eq,
      prEvent_bind_eq_lintegral_of_discrete, OracleComp.evalDist_liftComp_uniform]
    refine MeasureTheory.lintegral_congr fun pkw => ?_
    rcases pkw with ⟨pk, w⟩
    simp only [acc, prEvent_norm]
  have hRHS : Pr{let x ← hardRelationExperiment hr (nmaReduction σ hr M nmaAdv qH)}[x = true] =
      ∫⁻ pkw, B pkw ∂𝒟[hr.gen] := by
    rw [hardRelationExperiment, prEvent_bind_eq_lintegral_of_discrete]
    refine MeasureTheory.lintegral_congr fun pkw => ?_
    rcases pkw with ⟨pk, w⟩
    simp only [B, prEvent_norm]
  rw [hAdv, hRHS]
  exact OracleComp.EvalDist.marginalized_jensen_forking_bound_of_discrete hr.gen acc B _ _
    (fun _ => prEvent_le_one _)
    (fun pkw => pointwise_extraction_bound σ hr M nmaAdv qH hss pkw.1)

end nmaToExtraction

/-- CMA-to-witness reduction for Fiat-Shamir signatures built from a Sigma protocol: the
NMA-to-witness reduction `nmaReduction` applied to the CMA-to-NMA adversary `cmaToNmaAdv`,
with fork slot parameter `qH`. -/
abbrev cmaReduction
    [DecidableEq M] [DecidableEq Commit] [DecidableEq Chal]
    [SampleableType Wit] [SampleableType Chal]
    (simTranscript : Stmt → ProbComp (Commit × Chal × Resp))
    (adv : SignatureAlg.UnforgeableAdversary
      (FiatShamir.inROM σ hr M))
    (qH : ℕ) : Stmt → ProbComp Wit :=
  nmaReduction σ hr M (cmaToNmaAdv σ hr M simTranscript adv) qH

end FiatShamir
