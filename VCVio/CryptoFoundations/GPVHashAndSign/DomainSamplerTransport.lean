/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import VCVio.CryptoFoundations.GPVHashAndSign.AppendQuery

/-! # GPV Hash-and-Sign: Domain-Sampler Transport on the Combined Run

Two domain samplers within total-variation distance `ε` give combined programmed-game runs
(`progGameRunImplCombined`) within `(qSign + qHash) · ε`, for any adversary making at most `qSign`
signing and `qHash` random-oracle queries. Every random-oracle miss and every signing step draws
one preimage from the domain sampler and updates the state deterministically; uniform steps and
random-oracle hits do not draw. The per-step budgets accumulate adaptively by
`measureETVDist_simulateQ_run_le_queryBoundP_mul`, as in
`VCVio.CryptoFoundations.GPVHashAndSign.SamplerTransport` for the trapdoor sampler.

`euf_cma_collision_bound_of_domainSample_measureTVDist` takes a distance in place of the exact
regularity hypothesis of `euf_cma_collision_bound_of_queryBound`. At each honest key the split
runs with the domain sampler `ν = ($ᵗ Range >>= trapdoorSample pk sk)`, for which regularity holds
exactly (`PreimageSampleableFunction.CorrectAt.target_preimage_eq`); only the distinct-preimage
(collision) branch moves to the given `domainSample`, at cost `ε` for every signing or
random-oracle query of the compiled adversary, `(qSign + qHash + 1) · ε` in all, where
`ε ≥ measureTVDist (domainSample pk) ν`. The exact-match branch keeps the trapdoor sampler's
guessing bound. -/

public section

open OracleComp OracleSpec ENNReal OracleComp.ProgramLogic.Relational

namespace GPVHashAndSign

variable {PK SK Domain Range : Type}
  {p : PK → SK → Bool}
  (psf : PreimageSampleableFunction PK SK Domain Range)
  (M Salt : Type) [DecidableEq M] [DecidableEq Salt] [SampleableType Salt]

/-- Uniform steps of the combined handler do not depend on the domain sampler. -/
lemma progGameRunImplCombined_run_inl_inl_domainSwap (ds₁ ds₂ : PK → ProbComp Domain) (pk : PK)
    (q : unifSpec.Domain)
    (s : ((((Salt × M →ₒ Range).QueryCache × Finset M) × Bool) × ((Salt × M) → Option Domain))) :
    (progGameRunImplCombined psf M Salt ds₁ pk (.inl (.inl q))).run s =
      (progGameRunImplCombined psf M Salt ds₂ pk (.inl (.inl q))).run s := by
  rw [progGameRunImplCombined_run_inl_inl, progGameRunImplCombined_run_inl_inl]

/-- A random-oracle step of the combined handler is within the domain samplers' distance: a hit
does not draw, and a miss maps one draw through a deterministic update. -/
lemma measureTVDist_run_progGameRunImplCombined_hash_le (ds₁ ds₂ : PK → ProbComp Domain)
    (pk : PK) {ε : ℝ} (hε : 0 ≤ ε)
    (hStep : letI : MeasurableSpace Domain := ⊤; measureTVDist (ds₁ pk) (ds₂ pk) ≤ ε)
    (q : (Salt × M →ₒ Range).Domain)
    (s : ((((Salt × M →ₒ Range).QueryCache × Finset M) × Bool) × ((Salt × M) → Option Domain))) :
    letI : MeasurableSpace (Range × (((Salt × M →ₒ Range).QueryCache × Finset M) × Bool) ×
      ((Salt × M) → Option Domain)) := ⊤
    measureTVDist (α := Range × (((Salt × M →ₒ Range).QueryCache × Finset M) × Bool) ×
      ((Salt × M) → Option Domain))
      ((progGameRunImplCombined psf M Salt ds₁ pk (.inl (.inr q))).run s)
      ((progGameRunImplCombined psf M Salt ds₂ pk (.inl (.inr q))).run s) ≤ ε := by
  let : MeasurableSpace Domain := ⊤
  let : MeasurableSpace (Range × (((Salt × M →ₒ Range).QueryCache × Finset M) × Bool) ×
    ((Salt × M) → Option Domain)) := ⊤
  rw [progGameRunImplCombined_run_inl_inr, progGameRunImplCombined_run_inl_inr]
  cases hq : s.1.1.1 q with
  | some v => simpa [measureTVDist_self] using hε
  | none =>
    simp only [bind_pure_comp]
    exact le_trans (measureTVDist_map_le _ _ _ Measurable.of_discrete) hStep

/-- A signing step of the combined handler is within the domain samplers' distance: it shares the
salt draw and maps one domain draw through a deterministic update. -/
lemma measureTVDist_run_progGameRunImplCombined_sign_le (ds₁ ds₂ : PK → ProbComp Domain)
    (pk : PK) {ε : ℝ} (hε : 0 ≤ ε)
    (hStep : letI : MeasurableSpace Domain := ⊤; measureTVDist (ds₁ pk) (ds₂ pk) ≤ ε)
    (msg : M)
    (s : ((((Salt × M →ₒ Range).QueryCache × Finset M) × Bool) × ((Salt × M) → Option Domain))) :
    letI : MeasurableSpace ((Salt × Domain) × (((Salt × M →ₒ Range).QueryCache × Finset M) ×
      Bool) × ((Salt × M) → Option Domain)) := ⊤
    measureTVDist (α := (Salt × Domain) × (((Salt × M →ₒ Range).QueryCache × Finset M) × Bool) ×
      ((Salt × M) → Option Domain))
      ((progGameRunImplCombined psf M Salt ds₁ pk (.inr msg)).run s)
      ((progGameRunImplCombined psf M Salt ds₂ pk (.inr msg)).run s) ≤ ε := by
  let : MeasurableSpace Domain := ⊤
  let : MeasurableSpace ((Salt × Domain) × (((Salt × M →ₒ Range).QueryCache × Finset M) × Bool) ×
    ((Salt × M) → Option Domain)) := ⊤
  rw [progGameRunImplCombined_run_inr, progGameRunImplCombined_run_inr]
  refine OracleComp.measureTVDist_bind_left_le_of_forall_le (β := (Salt × Domain) × _) _ _ _ hε
    fun r => ?_
  simp only [bind_pure_comp]
  exact le_trans (measureTVDist_map_le _ _ _ Measurable.of_discrete) hStep

/-- **Run-level domain-sampler transport.** Simulating any computation with at most `qSign`
signing and `qHash` random-oracle queries on the combined handlers of two domain samplers within
total-variation distance `ε` keeps the joint output-and-state laws within `(qSign + qHash) · ε`. -/
theorem measureTVDist_run_simulateQ_progGameRunImplCombined_domainSwap_le
    (ds₁ ds₂ : PK → ProbComp Domain) (pk : PK) {ε : ℝ} (hε : 0 ≤ ε)
    (hStep : letI : MeasurableSpace Domain := ⊤; measureTVDist (ds₁ pk) (ds₂ pk) ≤ ε)
    {α : Type}
    (oa : OracleComp ((unifSpec + (Salt × M →ₒ Range)) + (M →ₒ (Salt × Domain))) α)
    {qSign qHash : ℕ} (hQ : signHashQueryBound (S' := Salt × Domain) (α := α) (oa := oa)
      (qSign := qSign) (qHash := qHash))
    (s₀ : ((((Salt × M →ₒ Range).QueryCache × Finset M) × Bool) × ((Salt × M) → Option Domain)))
    [MeasurableSpace (α × (((Salt × M →ₒ Range).QueryCache × Finset M) × Bool) ×
      ((Salt × M) → Option Domain))] :
    measureTVDist ((simulateQ (progGameRunImplCombined psf M Salt ds₁ pk) oa).run s₀)
      ((simulateQ (progGameRunImplCombined psf M Salt ds₂ pk) oa).run s₀) ≤
        (qSign + qHash) * ε := by
  have hqb := hQ.1.or hQ.2
  have h := measureETVDist_simulateQ_run_le_queryBoundP_mul
    (progGameRunImplCombined psf M Salt ds₁ pk) (progGameRunImplCombined psf M Salt ds₂ pk)
    _ (ε := ENNReal.ofReal ε) ?_ ?_ oa hqb s₀
  · rw [measureTVDist_eq_toReal_measureETVDist]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      ENNReal.ofReal_ne_top) h).trans (le_of_eq ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε, ENNReal.toReal_natCast, Nat.cast_add]
  · rintro ((n | q) | msg) hSt s
    · simp at hSt
    · let : MeasurableSpace (Range × (((Salt × M →ₒ Range).QueryCache × Finset M) × Bool) ×
          ((Salt × M) → Option Domain)) := ⊤
      exact (ENNReal.le_ofReal_iff_toReal_le (measureETVDist_ne_top (α := Range × _) _ _) hε).2
        (measureTVDist_run_progGameRunImplCombined_hash_le psf M Salt ds₁ ds₂ pk hε hStep q s)
    · let : MeasurableSpace ((Salt × Domain) × (((Salt × M →ₒ Range).QueryCache × Finset M) ×
          Bool) × ((Salt × M) → Option Domain)) := ⊤
      exact (ENNReal.le_ofReal_iff_toReal_le
        (measureETVDist_ne_top (α := (Salt × Domain) × _) _ _) hε).2
        (measureTVDist_run_progGameRunImplCombined_sign_le psf M Salt ds₁ ds₂ pk hε hStep msg s)
  · rintro ((n | q) | msg) hSt s
    · exact progGameRunImplCombined_run_inl_inl_domainSwap psf M Salt ds₁ ds₂ pk n s
    · simp at hSt
    · simp at hSt

section Bound

variable [DecidableEq Range] [SampleableType Range] [Fintype Salt]

/-- **Per-key split with a domain-sampler distance.** At a key where the trapdoor sampler is
correct, for an adversary that queries its forgery point and makes at most `qSign` signing and
`qHash` random-oracle queries (`hQ`), the freshness game is bounded by the collision event of
`reduction psf hr M Salt adv domainSample pk`, the term `(qSign + qHash) · ε` for the distance `ε`
of `domainSample pk` to the preimage marginal `$ᵗ Range >>= trapdoorSample pk sk`, the
exact-match term `(qSign + qHash) · δ` of a guessing bound `δ`, and the salt term. -/
theorem realGameVerifyFresh_le_of_domainSample_measureTVDist [DecidableEq Domain] [Nonempty Salt]
    (hr : GenerableRelation PK SK p) (pk : PK) (sk : SK) (hcorrect : psf.CorrectAt pk sk)
    (domainSample : PK → ProbComp Domain) {ε : ℝ} (hε : 0 ≤ ε)
    (hdist : letI : MeasurableSpace Domain := ⊤
      measureTVDist (domainSample pk) (($ᵗ Range : ProbComp Range) >>= psf.trapdoorSample pk sk)
        ≤ ε)
    {δ : ℝ≥0∞}
    (hguess : ∀ (y : Range) (x : Domain), Pr{let z ← psf.trapdoorSample pk sk y}[z = x] ≤ δ)
    (qSign qHash : ℕ)
    (adv : SignatureAlg.UnforgeableAdversary
      (GPVHashAndSign (m := OracleComp (unifSpec + (Salt × M →ₒ Range))) psf hr M Salt))
    (hForge : ∀ ds : PK → ProbComp Domain, ForgesQueriedPoint psf hr M Salt adv ds)
    (hQ : signHashQueryBound (S' := Salt × Domain) (α := M × (Salt × Domain))
      (oa := adv.main pk) (qSign := qSign) (qHash := qHash)) :
    Pr{let x ← realGameVerifyFresh psf hr M Salt adv pk sk}[x = true]
      ≤ Pr{let x ← (reduction psf hr M Salt adv domainSample pk >>= fun xs =>
            pure (decide (xs.1 ≠ xs.2) && decide (psf.eval pk xs.1 = psf.eval pk xs.2) &&
              psf.isShort xs.1 && psf.isShort xs.2) : ProbComp Bool)}[x = true]
        + ((qSign + qHash : ℕ) : ℝ≥0∞) * (ENNReal.ofReal ε + δ)
        + collisionBound Salt qSign qHash := by
  classical
  let : Inhabited Range := Classical.inhabited_of_nonempty inferInstance
  let dsν : PK → ProbComp Domain := fun _ =>
    ($ᵗ Range : ProbComp Range) >>= psf.trapdoorSample pk sk
  have hreg : (do let s ← dsν pk; pure (psf.eval pk s, s) : ProbComp (Range × Domain)) =ᵈ
      (do let c ← ($ᵗ Range); let s ← psf.trapdoorSample pk sk c; pure (c, s)
        : ProbComp (Range × Domain)) := by
    rw [PreimageSampleableFunction.CorrectAt.target_preimage_eq hcorrect]
  refine le_trans (gpv_realGameVerifyFresh_le_progGameVerifyFresh_add_collisionBound psf hr M Salt
    pk sk adv dsν qSign qHash hQ hreg) ?_
  gcongr ?_ + _
  rw [progGameVerifyFresh_eq_prEvent_combined psf hr M Salt dsν pk adv]
  refine le_trans (prEvent_mono _ _
    (fun w => ((decide (w.1.1.1 ∉ w.2.1.1.2) && w.1.2) = true ∧
              w.2.2 (w.1.1.2.1, w.1.1.1) ≠ some w.1.1.2.2) ∨
            ((decide (w.1.1.1 ∉ w.2.1.1.2) && w.1.2) = true ∧
              w.2.2 (w.1.1.2.1, w.1.1.1) = some w.1.1.2.2)) (fun w hw => ?_)) ?_
  · by_cases heq : w.2.2 (w.1.1.2.1, w.1.1.1) = some w.1.1.2.2
    · exact Or.inr ⟨hw, heq⟩
    · exact Or.inl ⟨hw, heq⟩
  refine le_trans (prEvent_or_le _ _ _) ?_
  have hdistinct := gpv_perKey_distinct_le_collision psf hr M Salt dsν pk sk hcorrect hreg adv
    (hForge dsν)
  have hexact := gpv_perKey_exactMatch_le_reservoir psf hr M Salt dsν pk sk qSign qHash adv hreg
    (hForge dsν) hQ
  have hguess' := prEvent_programmedPreimage_le_of_prEvent_trapdoorSample_le psf hguess
    (programmedPreimageReduction psf hr M Salt adv dsν qSign qHash pk)
  let : MeasurableSpace Domain := ⊤
  let : MeasurableSpace ((M × (Salt × Domain)) × (((Salt × M →ₒ Range).QueryCache × Finset M) ×
    Bool) × ((Salt × M) → Option Domain)) := ⊤
  have htv := measureTVDist_run_simulateQ_progGameRunImplCombined_domainSwap_le psf M Salt dsν
    domainSample pk hε (by rw [measureTVDist_comm]; exact hdist) (adv.main pk) hQ
    ((((∅ : (Salt × M →ₒ Range).QueryCache), (∅ : Finset M)), false), fun _ => none)
  have hswap := prEvent_le_prEvent_add_measureETVDist
    ((simulateQ (progGameRunImplCombined psf M Salt dsν pk) (adv.main pk)).run
      ((((∅ : (Salt × M →ₒ Range).QueryCache), (∅ : Finset M)), false), fun _ => none))
    ((simulateQ (progGameRunImplCombined psf M Salt domainSample pk) (adv.main pk)).run
      ((((∅ : (Salt × M →ₒ Range).QueryCache), (∅ : Finset M)), false), fun _ => none))
    (fun w => ∃ sHidden : Domain, w.2.2 (w.1.2.1, w.1.1) = some sHidden ∧
      (decide (sHidden ≠ w.1.2.2) && decide (psf.eval pk sHidden = psf.eval pk w.1.2.2) &&
        psf.isShort sHidden && psf.isShort w.1.2.2) = true) Measurable.of_discrete
  rw [← reduction_collision_eq_prEvent_combined psf hr M Salt domainSample pk adv] at hswap
  have hetv : measureETVDist
      ((simulateQ (progGameRunImplCombined psf M Salt dsν pk) (adv.main pk)).run
        ((((∅ : (Salt × M →ₒ Range).QueryCache), (∅ : Finset M)), false), fun _ => none))
      ((simulateQ (progGameRunImplCombined psf M Salt domainSample pk) (adv.main pk)).run
        ((((∅ : (Salt × M →ₒ Range).QueryCache), (∅ : Finset M)), false), fun _ => none))
      ≤ ((qSign + qHash : ℕ) : ℝ≥0∞) * ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_toReal (measureETVDist_ne_top _ _),
      ← measureTVDist_eq_toReal_measureETVDist, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_add]
    exact ENNReal.ofReal_le_ofReal htv
  calc _ ≤ (Pr{let x ← (reduction psf hr M Salt adv domainSample pk >>= fun xs =>
            pure (decide (xs.1 ≠ xs.2) && decide (psf.eval pk xs.1 = psf.eval pk xs.2) &&
              psf.isShort xs.1 && psf.isShort xs.2) : ProbComp Bool)}[x = true]
          + ((qSign + qHash : ℕ) : ℝ≥0∞) * ENNReal.ofReal ε)
          + ((qSign + qHash : ℕ) : ℝ≥0∞) * δ :=
        add_le_add (hdistinct.trans (hswap.trans (add_le_add le_rfl hetv)))
          (hexact.trans (mul_le_mul' le_rfl hguess'))
    _ = _ := by rw [mul_add, add_assoc]

/-- **EUF-CMA bound with a domain-sampler distance in place of exact regularity.** For every
adversary obeying the query bound `(qSign, qHash)`, if at every honest key the trapdoor sampler is
correct, has guessing bound `δ`, and its preimage marginal `$ᵗ Range >>= trapdoorSample pk sk` is
within total variation `ε` of `domainSample pk`, then the advantage is at most the collision
advantage of `reduction psf hr M Salt (appendForgeQuery psf hr M Salt adv) domainSample`,
plus `(qSign + qHash + 1) · (ε + δ)`, plus the salt term. With `domainSample pk` equal in law to
the preimage marginal, `ε = 0`. -/
theorem euf_cma_collision_bound_of_domainSample_measureTVDist [DecidableEq Domain] [Nonempty Salt]
    (hr : GenerableRelation PK SK p)
    (hcorrect : ∀ pk sk, (pk, sk) ∈ support hr.gen → psf.CorrectAt pk sk)
    (domainSample : PK → ProbComp Domain) {ε : ℝ} (hε : 0 ≤ ε)
    (hdist : ∀ pk sk, (pk, sk) ∈ support hr.gen → letI : MeasurableSpace Domain := ⊤
      measureTVDist (domainSample pk) (($ᵗ Range : ProbComp Range) >>= psf.trapdoorSample pk sk)
        ≤ ε)
    {δ : ℝ≥0∞} (hguess : ∀ pk sk, (pk, sk) ∈ support hr.gen → ∀ (y : Range) (x : Domain),
      Pr{let z ← psf.trapdoorSample pk sk y}[z = x] ≤ δ)
    (qSign qHash : ℕ)
    (adv : SignatureAlg.UnforgeableAdversary
      (GPVHashAndSign (m := OracleComp (unifSpec + (Salt × M →ₒ Range))) psf hr M Salt))
    (hQ : ∀ pk, signHashQueryBound (S' := Salt × Domain) (α := M × (Salt × Domain))
      (oa := adv.main pk) (qSign := qSign) (qHash := qHash)) :
    SignatureAlg.unforgeableAdvantage (runtime M Salt) adv ≤
      collisionFindingAdvantage (psf := psf) (hr := hr)
          (reduction psf hr M Salt (appendForgeQuery psf hr M Salt adv) domainSample) +
        ((qSign + (qHash + 1) : ℕ) : ℝ≥0∞) * (ENNReal.ofReal ε + δ) +
        collisionBound Salt qSign (qHash + 1) := by
  classical
  rw [← advantage_appendForgeQuery psf hr M Salt adv,
    advantage_eq_keygen_average_realGameVerifyFresh psf hr M Salt,
    collisionFindingAdvantage_reduction_eq psf hr M Salt _ domainSample, bind_map_left,
    OracleComp.prEvent_bind_eq_tsum hr.gen, OracleComp.prEvent_bind_eq_tsum hr.gen]
  calc _ ≤ ∑' x : PK × SK, (Pr{let y ← hr.gen}[y = x] *
          Pr{let z ← (reduction psf hr M Salt (appendForgeQuery psf hr M Salt adv) domainSample
            x.1 >>= fun xs => pure (decide (xs.1 ≠ xs.2) &&
              decide (psf.eval x.1 xs.1 = psf.eval x.1 xs.2) &&
              psf.isShort xs.1 && psf.isShort xs.2) : ProbComp Bool)}[z = true] +
        Pr{let y ← hr.gen}[y = x] *
          (((qSign + (qHash + 1) : ℕ) : ℝ≥0∞) * (ENNReal.ofReal ε + δ) +
            collisionBound Salt qSign (qHash + 1))) := by
        refine tsum_le_tsum fun x => ?_
        by_cases hx : x ∈ support hr.gen
        · rw [← mul_add]
          exact mul_le_mul' le_rfl ((realGameVerifyFresh_le_of_domainSample_measureTVDist psf M
            Salt hr x.1 x.2 (hcorrect x.1 x.2 hx) domainSample hε (hdist x.1 x.2 hx)
            (hguess x.1 x.2 hx) qSign (qHash + 1) (appendForgeQuery psf hr M Salt adv)
            (forgesQueriedPoint_appendForgeQuery psf hr M Salt adv)
            (signHashQueryBound_appendForgeQuery psf hr M Salt adv qSign qHash x.1
              (hQ x.1))).trans_eq (add_assoc _ _ _))
        · have hzero : Pr{let y ← hr.gen}[y = x] = 0 := prEvent_eq_zero_of_not_mem_support _ hx
          simp [hzero]
    _ ≤ _ := by
        rw [tsum_add, ENNReal.tsum_mul_right, add_assoc]
        exact add_le_add le_rfl
          (le_trans (mul_le_mul' (OracleComp.tsum_prEvent_le_one hr.gen) le_rfl)
            (by rw [one_mul]))

end Bound

end GPVHashAndSign
