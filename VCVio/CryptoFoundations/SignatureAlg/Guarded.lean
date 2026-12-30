/-
Copyright (c) 2026 Dan Robinson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Robinson, 0xalpharush
-/

module

public import VCVio.CryptoFoundations.SignatureAlg.SigningOracle
public import VCVio.CryptoFoundations.SignatureAlg.RomQueryCount
public import VCVio.EvalDist.ProbabilityBounds
public import VCVio.OracleComp.QueryTracking.QueryBound.Simulation
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation

/-!
# A signature scheme behind a partial message encoding

Standards often sign an encoding of the caller's input rather than the input itself: FIPS 205
signs `0 ‖ |ctx| ‖ ctx ‖ M` and rejects a context longer than 255 bytes. This file wraps a scheme
`alg : SignatureAlg (OracleComp spec) M PK SK S` behind a partial encoding
`enc : E → Except ε M` and transfers strong unforgeability from `alg` to the wrapped scheme when
`enc` is injective on its domain. The ambient interface `spec` is arbitrary, so the transfer
holds in the random-oracle model as well as for `ProbComp`.

## Main definitions

* `SignatureAlg.Guarded.scheme alg enc`: signing `e` fails if `enc e` fails and otherwise signs
  `m` via `alg.sign`. Verification accepts only `.ok σ` when `enc e = .ok m` and `σ` verifies.
* `SignatureAlg.Guarded.reduceS alg enc fallback adv`: runs `adv` once and forwards ambient
  queries. It rejects unencodable signing queries locally, forwards encodable ones to `alg`, and
  outputs the encoded forgery.

## Main statements

* `SignatureAlg.Guarded.map_scheme`: interpreting the ambient oracles commutes with the wrapper.
* `SignatureAlg.Guarded.prEvent_strongUnforgeableExperiment_le`: under every stateful
  interpretation of the ambient oracles, the forger wins against `scheme alg enc` with at most
  the probability that `reduceS` wins against `alg`.
* `SignatureAlg.Guarded.strongUnforgeableAdvantage_le`: the same in the random-oracle runtime.
* `SignatureAlg.Guarded.romQueryBound_reduceS`: `reduceS` makes at most as many hash queries and
  at most as many signing queries as the forger.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace SignatureAlg

namespace Guarded

variable {ι : Type} {spec : OracleSpec ι} {E M PK SK S ε : Type}

/-- The scheme `alg` behind the partial message encoding `enc`. -/
def scheme (alg : SignatureAlg (OracleComp spec) M PK SK S) (enc : E → Except ε M) :
    SignatureAlg (OracleComp spec) E PK SK (Except ε S) where
  keygen := alg.keygen
  sign pk sk e := match enc e with
    | .error x => pure (.error x)
    | .ok m => Except.ok <$> alg.sign pk sk m
  verify pk e s := match enc e, s with
    | .ok m, .ok σ => alg.verify pk m σ
    | _, _ => pure false

/-- Interpreting the ambient oracles commutes with the wrapper. -/
theorem map_scheme {ι' : Type} {spec' : OracleSpec ι'}
    (alg : SignatureAlg (OracleComp spec) M PK SK S) (enc : E → Except ε M)
    (handler : QueryImpl spec (OracleComp spec')) :
    (scheme alg enc).map (simulateQ' handler) = scheme (alg.map (simulateQ' handler)) enc := by
  apply SignatureAlg.ext
  · rfl
  · funext pk sk e
    simp only [SignatureAlg.map_sign, scheme]
    cases enc e <;> simp
  · funext pk e s
    simp only [SignatureAlg.map_verify, scheme]
    cases enc e <;> cases s <;> simp

/-- Every ambient query is forwarded; a signing query `e` is answered with the error if `enc e`
fails, and otherwise by one signing query `enc e`. -/
@[simps -isSimp]
def signingImpl (enc : E → Except ε M) :
    QueryImpl (spec + (E →ₒ Except ε S)) (OracleComp (spec + (M →ₒ S))) := .mk fun
  | .inl t => (query (spec := spec + (M →ₒ S)) (.inl t) : OracleComp _ (spec.Range t))
  | .inr e => match enc e with
    | .error x => pure (.error x)
    | .ok m => Except.ok <$> (query (spec := spec + (M →ₒ S)) (.inr m) : OracleComp _ S)

/-- The encoded message with the signature if both are well-formed, and `fallback` otherwise (in
which case the forger has lost against `scheme alg enc`). -/
def readForgery (enc : E → Except ε M) (fallback : M × S) (out : E × Except ε S) : M × S :=
  match enc out.1, out.2 with
  | .ok m, .ok σ => (m, σ)
  | _, _ => fallback

/-- The signing log of the reduction, computed from the log of the forger: entries with an
error are dropped (they caused no query), the others are encoded. -/
def decodeLog (enc : E → Except ε M) (log : QueryLog (E →ₒ Except ε S)) : QueryLog (M →ₒ S) :=
  log.filterMap fun entry =>
    match enc entry.1, (entry.2 : Except ε S) with
    | .ok m, .ok σ => some ⟨m, σ⟩
    | _, _ => none

/-- If `enc` is injective on its domain and the forger never received `.ok σ` on `e`, where
`enc e = .ok m`, then the reduction never received `σ` on `m`. -/
theorem pairFresh_of_pairFresh (enc : E → Except ε M)
    (hinj : ∀ e e' m, enc e = .ok m → enc e' = .ok m → e = e')
    (log : QueryLog (E →ₒ Except ε S)) (e : E) (m : M) (σ : S) (he : enc e = .ok m)
    (hfresh : (⟨e, Except.ok σ⟩ : (_ : E) × Except ε S) ∉ log) :
    (⟨m, σ⟩ : (_ : M) × S) ∉ decodeLog enc log := by
  intro hm
  obtain ⟨⟨e', s⟩, hw, hdec⟩ := List.mem_filterMap.mp hm
  apply hfresh
  cases he' : enc e' with
  | error x => simp [he'] at hdec
  | ok m'' =>
    cases s with
    | error x => simp [he'] at hdec
    | ok σ' =>
      simp only [he', Option.some.injEq, Sigma.mk.injEq] at hdec
      obtain ⟨rfl, hσ⟩ := hdec
      obtain rfl : σ' = σ := eq_of_heq hσ
      obtain rfl := hinj e e' _ he he'
      exact hw

/-- **The reduction**: run the forger once under `signingImpl`, translate its output by
`readForgery`. -/
def reduceS (alg : SignatureAlg (OracleComp spec) M PK SK S) (enc : E → Except ε M)
    (fallback : M × S) (adv : StrongUnforgeableAdversary (scheme alg enc)) :
    StrongUnforgeableAdversary alg where
  main pk := readForgery enc fallback <$> simulateQ (signingImpl enc) (adv.main pk)

/-- Running the reduction's simulation against the signing oracle of `alg` is running the
forger against the signing oracle of `scheme alg enc`, with the log translated. -/
theorem runWithSigningOracle_signingImpl (alg : SignatureAlg (OracleComp spec) M PK SK S)
    (enc : E → Except ε M) (pk : PK) (sk : SK) {α : Type}
    (oa : OracleComp (spec + (E →ₒ Except ε S)) α) :
    alg.runWithSigningOracle pk sk (simulateQ (signingImpl enc) oa) =
      (fun z => (z.1, decodeLog enc z.2)) <$> (scheme alg enc).runWithSigningOracle pk sk oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [decodeLog]
  | query_bind t k ih =>
    simp only [runWithSigningOracle, signingOracle, QueryImpl.passthrough_add, decodeLog] at ih
    cases t with
    | inl t =>
      simp [runWithSigningOracle, signingImpl_apply, signingOracle, QueryImpl.passthrough_add,
        ih, decodeLog]
    | inr e =>
      cases he : enc e with
      | error x =>
        have hs : (scheme alg enc).sign pk sk e = pure (.error x) := by simp [scheme, he]
        simp [runWithSigningOracle, signingImpl_apply, signingOracle, hs,
          QueryImpl.passthrough_add, ih, decodeLog, he]
      | ok m =>
        have hs : (scheme alg enc).sign pk sk e = Except.ok <$> alg.sign pk sk m := by
          simp [scheme, he]
        simp [runWithSigningOracle, signingImpl_apply, signingOracle, hs,
          QueryImpl.passthrough_add, ih, decodeLog, he]

open scoped Classical in
/-- The SUF-CMA experiment of the reduction, written over the run of the forger. -/
theorem strongUnforgeableExperiment_reduceS (alg : SignatureAlg (OracleComp spec) M PK SK S)
    (enc : E → Except ε M) (fallback : M × S)
    (adv : StrongUnforgeableAdversary (scheme alg enc)) :
    strongUnforgeableExperiment (reduceS alg enc fallback adv) = do
      let (pk, sk) ← alg.keygen
      let (out, log) ← (scheme alg enc).runWithSigningOracle pk sk (adv.main pk)
      let verified ← alg.verify pk (readForgery enc fallback out).1
        (readForgery enc fallback out).2
      return !signingLogContains (decodeLog enc log) (readForgery enc fallback out).1
        (readForgery enc fallback out).2 && verified := by
  simp only [strongUnforgeableExperiment, reduceS, runWithSigningOracle_map, bind_map_left]
  simp only [runWithSigningOracle_signingImpl alg enc, bind_map_left]
  rfl

open scoped Classical in
/-- **Advantage transfer under every stateful oracle interpretation.** Assume `enc` is injective
on its domain. For every stateful interpretation `so` of the ambient oracles and initial state,
`adv` wins SUF-CMA against `scheme alg enc` at most as often as `reduceS` wins against `alg`. -/
theorem prEvent_strongUnforgeableExperiment_le (alg : SignatureAlg (OracleComp spec) M PK SK S)
    (enc : E → Except ε M) (hinj : ∀ e e' m, enc e = .ok m → enc e' = .ok m → e = e')
    (fallback : M × S) (adv : StrongUnforgeableAdversary (scheme alg enc))
    {σ : Type} (so : QueryImpl spec (StateT σ ProbComp)) (state : σ) :
    Pr{let z ← (simulateQ so (strongUnforgeableExperiment adv)).run state}[z.1 = true] ≤
      Pr{let z ← (simulateQ so (strongUnforgeableExperiment
        (reduceS alg enc fallback adv))).run state}[z.1 = true] := by
  classical
  rw [strongUnforgeableExperiment_reduceS]
  simp only [strongUnforgeableExperiment, simulateQ_bind, StateT.run_bind]
  apply prEvent_bind_mono_of_forall_le
  rintro ⟨⟨pk, sk⟩, st⟩
  apply prEvent_bind_mono_of_forall_le
  rintro ⟨⟨⟨e, s⟩, log⟩, st'⟩
  cases he : enc e with
  | error x => simp [scheme, he, StateT.run_pure]
  | ok m =>
    cases s with
    | error x => simp [scheme, he, StateT.run_pure]
    | ok σ' =>
      simp only [scheme, readForgery, he]
      apply prEvent_bind_mono_of_forall_le
      rintro ⟨verified, st''⟩
      simp only [simulateQ_pure, StateT.run_pure, prEvent_pure]
      by_cases hf : (⟨e, Except.ok σ'⟩ : (_ : E) × Except ε S) ∈ log
      · simp [signingLogContains, hf]
      · have ht := pairFresh_of_pairFresh enc hinj log e m σ' he hf
        simp [signingLogContains, ht, hf]

/-- **Advantage transfer in the random-oracle model.** -/
theorem strongUnforgeableAdvantage_le {ιh : Type} {hs : OracleSpec ιh}
    [DecidableEq ιh] [∀ t, SampleableType (hs.Range t)]
    (alg : SignatureAlg (OracleComp (unifSpec + hs)) M PK SK S)
    (enc : E → Except ε M) (hinj : ∀ e e' m, enc e = .ok m → enc e' = .ok m → e = e')
    (fallback : M × S) (adv : StrongUnforgeableAdversary (scheme alg enc)) :
    strongUnforgeableAdvantage (ProbCompRuntime.rom hs) adv ≤
      strongUnforgeableAdvantage (ProbCompRuntime.rom hs) (reduceS alg enc fallback adv) := by
  let : MeasurableSpace (Bool × hs.QueryCache) := ⊤
  have h := prEvent_strongUnforgeableExperiment_le alg enc hinj fallback adv
    (romImpl hs) (∅ : hs.QueryCache)
  rw [strongUnforgeableAdvantage, strongUnforgeableAdvantage, ProbCompRuntime.rom_evalDist,
    ProbCompRuntime.rom_evalDist]
  simp only [StateT.run'_eq, evalDist_map_of_discrete,
    MeasureTheory.Measure.map_apply Measurable.of_discrete (measurableSet_singleton true)]
  simpa only [prEvent_eq_evalDist_of_discrete, Set.preimage, Set.mem_singleton_iff] using h

/-- **Query budget in the random-oracle model**: every hash query is forwarded once, and a
signing query costs one signing query, or none if its encoding fails. -/
theorem romQueryBound_reduceS {ιh : Type} {hs : OracleSpec ιh}
    (alg : SignatureAlg (OracleComp (unifSpec + hs)) M PK SK S)
    (enc : E → Except ε M) (fallback : M × S)
    (adv : StrongUnforgeableAdversary (scheme alg enc)) {qh qs : ℕ}
    (h : adv.RomQueryBound qh qs) : (reduceS alg enc fallback adv).RomQueryBound qh qs := by
  intro pk
  obtain ⟨hh, hs⟩ := h pk
  constructor
  · simp only [StrongUnforgeableAdversary.toUnforgeableAdversary, reduceS,
      isQueryBoundP_map_iff]
    apply hh.simulateQ_of_step
    · rintro ((_ | _) | e) ht
      · simp [IsHashQuery] at ht
      · simp [signingImpl, IsHashQuery]
      · simp [IsHashQuery] at ht
    · rintro ((_ | _) | e) ht
      · simp [signingImpl, IsHashQuery]
      · simp [IsHashQuery] at ht
      · simp only [signingImpl]
        cases enc e <;> simp [IsHashQuery]
  · simp only [StrongUnforgeableAdversary.toUnforgeableAdversary, reduceS,
      isQueryBoundP_map_iff]
    apply hs.simulateQ_of_step
    · rintro ((_ | _) | e) ht
      · simp [IsSignQuery] at ht
      · simp [IsSignQuery] at ht
      · simp only [signingImpl]
        cases enc e <;> simp [IsSignQuery]
    · rintro ((_ | _) | e) ht
      · simp [signingImpl, IsSignQuery]
      · simp [signingImpl, IsSignQuery]
      · simp [IsSignQuery] at ht

end Guarded

end SignatureAlg
