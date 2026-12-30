/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import VCVio.CryptoFoundations.SyncSignatureAlg
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.EvalDist.Instances.OptionT

/-!
# Joint and per-key correctness probes

A one-epoch unit-message scheme distinguishes joint correctness from correctness for each
generated key. A fair bit selects a good or bad public key: joint acceptance has probability
one half, while the bad key violates the per-key half-error bound. An optional aborting keygen
separately exposes vacuous per-key correctness and failed joint correctness.

A Boolean configuration is captured by all three algorithms of a separate family. Its correctness
holds for every configuration and every epoch type, without epoch equality or finiteness
assumptions. A two-epoch scheme that fails at its second epoch separates correctness on active
epochs from correctness at every epoch.

A signer that fails when two fair bits are both `true`, and otherwise returns the negation of
`false`, which verification accepts, has success mass three quarters.

The unforgeability probes use two Boolean epochs and messages to distinguish exact pair replay,
alternative valid signatures, cross-epoch freshness and failed requests, and evaluate both
advantages for a concrete adversary.
-/

public section

namespace VCVioTest.SyncSignatureProbe

open ENNReal OracleComp SyncSignatureAlg

/-- A failed callback at a fresh epoch consumes that epoch even for a different next message. -/
example : ¬ AllEpochsFresh emptyHistory
    [((false, false), (none : Option Unit)), ((false, true), some ())] := by
  simp [AllEpochsFresh, emptyHistory, record, Function.update]

/-- One-epoch honest signing always returns the accepted unit signature. -/
@[expose] def honest : SyncSignatureAlg ProbComp Unit Unit Unit Unit (Fin 1) where
  keygen := pure ((), ())
  sign _ _ _ := pure (some ())
  verify _ _ _ _ := true

/-- One-epoch signing always returns an explicit failure. -/
@[expose] def alwaysFails : SyncSignatureAlg ProbComp Unit Unit Unit Unit (Fin 1) where
  keygen := pure ((), ())
  sign _ _ _ := pure none
  verify _ _ _ _ := true

/-- A fair bit selects either an always-accepted or always-rejected public key. -/
@[expose] def mixed : SyncSignatureAlg ProbComp Unit Bool Unit Unit (Fin 1) where
  keygen := (fun b => (b, ())) <$> ($ᵗ Bool)
  sign _ _ _ := pure (some ())
  verify pk _ _ _ := pk

/-- The honest scheme's concrete key has probability one. -/
theorem honest_key_probability :
    ProbCompRuntime.probComp.evalDist
      ((fun ks => ks = ((), ())) <$> honest.keygen) {True} = 1 := by
  simp [honest]

/-- Every epoch and message under the honest key has acceptance mass one. -/
theorem honest_success (ep : Fin 1) (msg : Unit) :
    honest.successMass ProbCompRuntime.probComp ((), ()) ep msg = 1 := by
  simp [successMass, honest, accepts]

/-- Honest signing has zero correctness error. -/
theorem honest_completePerKey_zero : honest.CompletePerKey ProbCompRuntime.probComp 0 := by
  intro ks hks ep msg
  simpa using le_of_eq (honest_success ep msg).symm

/-- Explicit failure has zero acceptance mass even with an always-true verifier. -/
theorem alwaysFails_success (ep : Fin 1) (msg : Unit) :
    alwaysFails.successMass ProbCompRuntime.probComp ((), ()) ep msg = 0 := by
  simp [successMass, alwaysFails, accepts]

/-- A returned-failure signer cannot satisfy zero-error correctness. -/
theorem not_alwaysFails_completePerKey_zero :
    ¬ alwaysFails.CompletePerKey ProbCompRuntime.probComp 0 := by
  intro h
  have hkey : alwaysFails.Generated ProbCompRuntime.probComp ((), ()) := by
    simp [Generated, alwaysFails]
  have hbad := h ((), ()) hkey 0 ()
  simp [alwaysFails_success] at hbad

/-- Both mixed-scheme keys have probability exactly one half. -/
theorem mixed_key_probability (b : Bool) :
    ProbCompRuntime.probComp.evalDist
      ((fun ks => ks = (b, ())) <$> mixed.keygen) {True} = 2⁻¹ := by
  rw [ProbCompRuntime.probComp_evalDist]
  simp only [mixed, Functor.map_map, Prod.mk.injEq, and_true]
  rw [← prEvent_eq_evalDist_map]
  exact SampleableType.prEvent_uniformSample_eq_singleton b

/-- Both mixed-scheme keys are producible, including the bad key. -/
theorem mixed_generated (b : Bool) : mixed.Generated ProbCompRuntime.probComp (b, ()) := by
  rw [Generated, mixed_key_probability]
  norm_num

/-- The good key accepts with probability one. -/
theorem mixed_good_success (ep : Fin 1) (msg : Unit) :
    mixed.successMass ProbCompRuntime.probComp (true, ()) ep msg = 1 := by
  simp [successMass, mixed, accepts]

/-- The bad key accepts with probability zero. -/
theorem mixed_bad_success (ep : Fin 1) (msg : Unit) :
    mixed.successMass ProbCompRuntime.probComp (false, ()) ep msg = 0 := by
  simp [successMass, mixed, accepts]

/-- Averaging fixed-key verification observations over the generated key distribution. -/
@[expose] noncomputable def mixedAverage (ep : Fin 1) (msg : Unit) : ℝ≥0∞ :=
  ProbCompRuntime.probComp.evalDist (do
    let ks ← mixed.keygen
    let out ← mixed.sign ks.2 ep msg
    return mixed.accepts ks.1 ep msg out) {true}

/-- Averaged acceptance of the mixed scheme is exactly one half. -/
theorem mixed_average_probability (ep : Fin 1) (msg : Unit) : mixedAverage ep msg = 2⁻¹ := by
  simp [mixedAverage, mixed, accepts]

/-- The canonical surface keygen-sign-verify execution also accepts with probability one half. -/
theorem mixed_runtime_average_probability (ep : Fin 1) (msg : Unit) :
    ProbCompRuntime.probComp.evalDist (do
      let ks ← mixed.keygen
      let out ← mixed.sign ks.2 ep msg
      pure (mixed.accepts ks.1 ep msg out)) {true} = (2⁻¹ : ℝ≥0∞) := by
  simp [mixed, accepts]

/-- The average bound at error one half holds at every epoch and message. -/
theorem mixed_average_half : ∀ ep msg, 1 - (2⁻¹ : ℝ≥0∞) ≤ mixedAverage ep msg := by
  intro ep msg
  rw [mixed_average_probability]
  norm_num

/-- The per-key correctness bound at error one half fails at the producible bad key. -/
theorem not_mixed_completePerKey_half : ¬ mixed.CompletePerKey ProbCompRuntime.probComp (2⁻¹) := by
  intro h
  have hbad := h (false, ()) (mixed_generated false) 0 ()
  rw [mixed_bad_success] at hbad
  norm_num at hbad

/-- Average correctness at error one half does not imply per-key correctness. -/
theorem mixed_separates :
    (∀ ep msg, 1 - (2⁻¹ : ℝ≥0∞) ≤ mixedAverage ep msg) ∧
      ¬ mixed.CompletePerKey ProbCompRuntime.probComp (2⁻¹) :=
  ⟨mixed_average_half, not_mixed_completePerKey_half⟩

/-- A configuration captured by key generation, signing and verification at arbitrary epochs. -/
@[expose] def configured (E : Type) (cfg : Bool) :
    SyncSignatureAlg ProbComp Unit Bool Bool Bool E where
  keygen := pure (cfg, cfg)
  sign sk _ _ := pure (some (cfg && sk))
  verify pk _ _ sig := (pk == cfg) && (sig == (cfg && pk))

/-- The configured family produces exactly the key pair determined by its configuration. -/
theorem configured_generated_iff (E : Type) (cfg : Bool) (ks : Bool × Bool) :
    (configured E cfg).Generated ProbCompRuntime.probComp ks ↔ ks = (cfg, cfg) := by
  by_cases h : ks = (cfg, cfg)
  · simp [Generated, configured, h]
  · simp [Generated, configured, h, Ne.symm h]

/-- Every configuration has zero correctness error, without any structure on its epoch type. -/
theorem configured_completePerKey_zero (E : Type) :
    ∀ cfg, (configured E cfg).CompletePerKey ProbCompRuntime.probComp 0 := by
  intro cfg ks hks ep msg
  have hkey : ks = (cfg, cfg) := (configured_generated_iff E cfg ks).mp hks
  subst ks
  simp [successMass, configured, accepts]

/-- Canonical per-key correctness transports to the joint honest experiment. -/
theorem honest_complete_zero : honest.Complete ProbCompRuntime.probComp 0 :=
  honest_completePerKey_zero.complete

/-- The mixed scheme meets joint correctness at error one half. -/
theorem mixed_complete_half : mixed.Complete ProbCompRuntime.probComp (2⁻¹) := by
  intro ep msg
  simp [jointSuccessMass, correctnessExperiment, mixed, accepts]

/-- Joint correctness at error one half does not imply correctness for each generated key. -/
theorem joint_separates_perKey :
    mixed.Complete ProbCompRuntime.probComp (2⁻¹) ∧
      ¬ mixed.CompletePerKey ProbCompRuntime.probComp (2⁻¹) :=
  ⟨mixed_complete_half, not_mixed_completePerKey_half⟩

/-- An always-rejected returned failure has zero joint acceptance as well. -/
theorem not_alwaysFails_complete_zero : ¬ alwaysFails.Complete ProbCompRuntime.probComp 0 := by
  intro h
  have hbad := h 0 ()
  simp [jointSuccessMass, correctnessExperiment, alwaysFails, accepts] at hbad

/-- Optional abort denotes missing output mass, with the canonical public-randomness lift. -/
@[expose] noncomputable def optionalRuntime : ProbCompRuntime (OptionT ProbComp) where
  toSemanticsVia := SemanticsVia.ofEvalDistSemantics (OptionT ProbComp)
  toProbCompLift := ProbCompLift.ofMonadLift (OptionT ProbComp)
  evalDist_map_eq _f hf mx := evalDist_map mx hf

/-- Aborting key generation returns no key pair, even though signing would accept. -/
@[expose] def abortingKeygen :
    SyncSignatureAlg (OptionT ProbComp) Unit Unit Unit Unit (Fin 1) where
  keygen := failure
  sign _ _ _ := pure (some ())
  verify _ _ _ _ := true

/-- Per-key correctness can be vacuous when key generation has entirely missing mass. -/
theorem abortingKeygen_completePerKey : abortingKeygen.CompletePerKey optionalRuntime 0 := by
  intro ks hks
  simp [Generated, abortingKeygen, optionalRuntime, ProbCompRuntime.evalDist,
    SemanticsVia.ofEvalDistSemantics_evalDist] at hks

/-- Joint correctness still rejects missing key-generation mass. -/
theorem not_abortingKeygen_complete : ¬ abortingKeygen.Complete optionalRuntime 0 := by
  intro h
  have hbad := h 0 ()
  simp [jointSuccessMass, correctnessExperiment, abortingKeygen, optionalRuntime,
    ProbCompRuntime.evalDist, SemanticsVia.ofEvalDistSemantics_evalDist] at hbad

/-- Signing succeeds at epoch `0` and returns failure at epoch `1`. -/
@[expose] def firstEpochOnly : SyncSignatureAlg ProbComp Unit Unit Unit Unit (Fin 2) where
  keygen := pure ((), ())
  sign _ ep _ := pure (if ep = 0 then some () else none)
  verify _ _ _ _ := true

/-- Per-key correctness with zero error holds when only epoch `0` is active. -/
theorem firstEpochOnly_completeOnPerKey_zero :
    firstEpochOnly.CompleteOnPerKey ProbCompRuntime.probComp (· = 0) 0 := by
  rintro ks hks ep rfl msg
  simp [successMass, firstEpochOnly, accepts]

/-- Joint correctness with zero error holds when only epoch `0` is active. -/
theorem firstEpochOnly_completeOn_zero :
    firstEpochOnly.CompleteOn ProbCompRuntime.probComp (· = 0) 0 := by
  rintro ep rfl msg
  simp [jointSuccessMass, correctnessExperiment, firstEpochOnly, accepts]

/-- Per-key correctness at every epoch fails at the failing epoch `1`. -/
theorem not_firstEpochOnly_completePerKey_zero :
    ¬ firstEpochOnly.CompletePerKey ProbCompRuntime.probComp 0 := by
  intro h
  have hkey : firstEpochOnly.Generated ProbCompRuntime.probComp ((), ()) := by
    simp [Generated, firstEpochOnly]
  have hbad := h ((), ()) hkey 1 ()
  simp [successMass, firstEpochOnly, accepts] at hbad

/-- Joint correctness at every epoch fails at the failing epoch `1`. -/
theorem not_firstEpochOnly_complete_zero :
    ¬ firstEpochOnly.Complete ProbCompRuntime.probComp 0 := by
  intro h
  have hbad := h 1 ()
  simp [jointSuccessMass, correctnessExperiment, firstEpochOnly, accepts] at hbad

/-- Two fair bits: the attempt fails when both are `true` and otherwise returns `false`. -/
@[expose] def coinAttempt : ProbComp (Option Bool) := do
  let b₁ ← $ᵗ Bool
  let b₂ ← $ᵗ Bool
  return if b₁ && b₂ then none else some false

/-- Signing negates the attempt's value. Verification accepts only the signature `true`. -/
@[expose] def coinSigner : SyncSignatureAlg ProbComp Unit Unit Unit Bool (Fin 1) where
  keygen := pure ((), ())
  sign _ _ _ := Option.map not <$> coinAttempt
  verify _ _ _ sig := sig

/-- When the attempt returns `some`, its value is `false`, and verification accepts its negation,
so the success mass is the probability three quarters that the attempt returns `some`. -/
theorem coinSigner_success (ep : Fin 1) (msg : Unit) :
    coinSigner.successMass ProbCompRuntime.probComp ((), ()) ep msg = 3 / 4 := by
  have hverify :
      ∀ a, some a ∈ support coinAttempt → coinSigner.verify () ep msg (not a) = true := by
    intro a ha
    simp only [coinAttempt, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ha
    obtain ⟨b₁, -, b₂, -, hb⟩ := ha
    cases b₁ <;> cases b₂ <;> simp_all [coinSigner]
  rw [coinSigner.successMass_probComp_eq_of_sign_eq_map ((), ()) ep msg coinAttempt not rfl
    hverify]
  simp only [coinAttempt, map_bind, map_pure]
  have hmap : (fun b : Bool => (if b = true then none else some false : Option Bool).isNone) =
      id := by
    funext b
    cases b <;> rfl
  have harith : (2 : ℝ≥0∞)⁻¹ * 2⁻¹ + 2⁻¹ = 3 / 4 := by
    have hc : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    rw [ENNReal.eq_div_iff (by norm_num) (by norm_num), mul_add,
      show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_mul_mul_comm, hc, one_mul, mul_assoc, hc, mul_one]
    norm_num
  rw [evalDist_bind_of_discrete, MeasureTheory.Measure.bind_apply (measurableSet_singleton false)
    Measurable.of_discrete.aemeasurable, MeasureTheory.lintegral_fintype, Fintype.sum_bool]
  simp only [Bool.false_and, Bool.true_and]
  simp [hmap, harith]

/-! ## Unforgeability probes

The deliberately insecure toy verifier accepts both signatures, although its signer returns only
one signature.
-/

open OracleSpec

/-- A deterministic signer returns `false` except on the message `true`, which returns failure. -/
@[expose] def toy : SyncSignatureAlg ProbComp Bool Unit Unit Bool Bool where
  keygen := pure ((), ())
  sign _ _ msg := pure (if msg then none else some false)
  verify _ _ _ _ := true

/-- One successful request at epoch `false` and no request at epoch `true`. -/
@[expose] def signed : History Bool Bool Bool :=
  fun ep => if ep then none else some (false, some false)

/-- One failed eligible request at epoch `false`. -/
@[expose] def failed : History Bool Bool Bool :=
  fun ep => if ep then none else some (true, none)

/-- Exact replay loses both notions. -/
theorem replay_loses :
    strongValid toy ((), (false, false, false), signed) = false ∧
    valid toy ((), (false, false, false), signed) = false := by
  decide

/-- A different valid signature on the same epoch and message satisfies only strong validity. -/
theorem alternative_signature_valid_only_strong :
    strongValid toy ((), (false, false, true), signed) = true ∧
    valid toy ((), (false, false, true), signed) = false := by
  decide

/-- Requesting a message at another epoch does not spoil freshness at an unused epoch. -/
theorem cross_epoch_freshness :
    strongValid toy ((), (true, false, false), signed) = true ∧
    valid toy ((), (true, false, false), signed) = true := by
  decide

/-- Failure records the message: a later valid forgery for it wins only strong security. -/
theorem failed_message_valid_only_strong :
    strongValid toy ((), (false, true, true), failed) = true ∧
    valid toy ((), (false, true, true), failed) = false := by
  decide

/-- Both signatures verify despite the signer's deterministic successful answer. -/
theorem deterministic_does_not_imply_unique_valid :
    toy.sign () false false = pure (some false) ∧
    toy.verify () false false false = true ∧ toy.verify () false false true = true ∧
    (false : Bool) ≠ true := by
  simp [toy]

/-- A failed oracle answer is followed by a request at another epoch. -/
@[expose] def continueAfterFailure : OracleComp unifSpec
    (Option Bool × Option Bool × History Bool Bool Bool) := do
  let (first, history) ← signingOracle toy () (false, true) emptyHistory
  let (second, history) ← signingOracle toy () (true, false) history
  pure (first, second, history)

/-- The failed request consumes its epoch and successful interaction continues at the other one. -/
theorem failure_consumes_and_continues :
    continueAfterFailure = pure (none, some false,
      fun ep => if ep then some (false, some false) else some (true, none)) := by
  change (pure (none, some false,
    Function.update (Function.update emptyHistory false (some (true, none)))
      true (some (false, some false))) : ProbComp _) = _
  congr 3
  funext ep
  cases ep <;> rfl

/-- A repeated request after a failed request returns failure without overwriting the message. -/
theorem duplicate_failed_preserves :
    signingOracle toy () (false, false) failed = pure (none, failed) := by
  exact signingOracle_used toy () failed false false true none rfl

/-- A repeated request after success returns failure without overwriting the returned pair. -/
theorem duplicate_signed_preserves :
    signingOracle toy () (false, true) signed = pure (none, signed) := by
  exact signingOracle_used toy () signed false true false (some false) rfl

/-- The second query's epoch and message depend on the first optional response. -/
@[expose] def adaptive : UnforgeableAdversary unifSpec Unit Bool Bool Bool where
  forge _ := do
    let answer ← query (spec := unifSpec + signingSpec Bool Bool Bool)
      (Sum.inr (false, true))
    match answer with
    | none =>
      let second ← query (spec := unifSpec + signingSpec Bool Bool Bool)
        (Sum.inr (true, false))
      pure (true, false, second.getD true)
    | some sig => pure (false, true, sig)

/-- The adaptive interaction continues after failure and returns the later signed forgery. -/
theorem adaptive_failure_result :
    interaction toy adaptive = pure ((), (true, false, false),
      fun ep => if ep then some (false, some false) else some (true, none)) := by
  change (pure ((), (true, false, false),
    Function.update (Function.update emptyHistory false (some (true, none)))
      true (some (false, some false))) : ProbComp _) = _
  congr 4
  funext ep
  cases ep <;> rfl

/-- Three source requests include a consumed failure, a rejected duplicate and a fresh success. -/
@[expose] def repeatedFailure : UnforgeableAdversary unifSpec Unit Bool Bool Bool where
  forge _ := do
    let _ ← query (spec := unifSpec + signingSpec Bool Bool Bool) (.inr (false, true))
    let _ ← query (spec := unifSpec + signingSpec Bool Bool Bool) (.inr (false, false))
    let answer ← query (spec := unifSpec + signingSpec Bool Bool Bool) (.inr (true, false))
    pure (true, false, answer.getD true)

/-- All three signing requests count, even though only two invoke the actual signer. -/
theorem repeatedFailure_bound : SigningQueryBound 3 repeatedFailure := by
  intro pk
  suffices ∀ answer : Option Bool,
      IsQueryBoundP (pure (true, false, answer.getD true) :
        OracleComp (unifSpec + signingSpec Bool Bool Bool) (Forgery Bool Bool Bool))
        (fun q => q.isRight = true) 0 by
    simpa [repeatedFailure] using this
  intro answer
  exact isQueryBoundP_pure _ _ _

/-- Counting only distinct epochs or successful replies would incorrectly give budget two. -/
theorem repeatedFailure_not_two : ¬ SigningQueryBound 2 repeatedFailure := by
  simp [SigningQueryBound, repeatedFailure]

/-- The common handler leaves the failed first request intact when its epoch is queried again. -/
theorem repeatedFailure_result :
    runWithSigningOracle toy () (repeatedFailure.forge ()) emptyHistory =
      pure ((true, false, false),
        fun ep => if ep then some (false, some false) else some (true, none)) := by
  change (pure ((true, false, false),
    Function.update (Function.update emptyHistory false (some (true, none)))
      true (some (false, some false))) : ProbComp _) = _
  congr 3
  funext ep
  cases ep <;> rfl

/-- Every successful record retained by the common run carries the signer's actual false reply. -/
theorem retained_successful_records (z : Forgery Bool Bool Bool × History Bool Bool Bool)
    (hz : z ∈ support (runWithSigningOracle toy () (repeatedFailure.forge ()) emptyHistory)) :
    SuccessfulHistorySatisfies (fun _ _ sig => sig = false) z.2 := by
  exact runWithSigningOracle_preserves_successfulHistorySatisfies toy ()
    (fun _ _ sig => sig = false)
    (by intro ep msg sig hs; cases msg <;> simp_all [toy])
    (repeatedFailure.forge ()) emptyHistory (successfulHistorySatisfies_empty _) z hz


/-- Query `(false, false)`, receive the signature `false`, and output the other signature `true`
for the same epoch and message. -/
@[expose] def resign : UnforgeableAdversary unifSpec Unit Bool Bool Bool where
  forge _ := do
    let _ ← query (spec := unifSpec + signingSpec Bool Bool Bool) (.inr (false, false))
    pure (false, false, true)

/-- The run records the one successful request at epoch `false`. -/
theorem resign_interaction :
    toy.interaction resign = (pure ((), (false, false, true), signed) :
      ProbComp (ExperimentResult Unit Bool Bool Bool)) := by
  change (pure ((), (false, false, true),
    Function.update emptyHistory false (some (false, some false))) : ProbComp _) = _
  congr 3
  funext ep
  cases ep <;> rfl

/-- The new signature on a signed message is a strong forgery. -/
theorem resign_strongUnforgeableExperiment :
    toy.strongUnforgeableExperiment resign = pure true := by
  rw [strongUnforgeableExperiment, resign_interaction]
  rfl

/-- The same forgery is not a forgery for unforgeability, because its message was requested. -/
theorem resign_unforgeableExperiment :
    toy.unforgeableExperiment resign = pure false := by
  rw [unforgeableExperiment, resign_interaction]
  rfl

/-- The strong unforgeability advantage of `resign` is one. -/
theorem resign_strongUnforgeableAdvantage :
    toy.strongUnforgeableAdvantage ProbCompRuntime.probComp resign = 1 := by
  rw [strongUnforgeableAdvantage, resign_strongUnforgeableExperiment]
  simp

/-- The unforgeability advantage of `resign` is zero, so the two advantages can differ. -/
theorem resign_unforgeableAdvantage :
    toy.unforgeableAdvantage ProbCompRuntime.probComp resign = 0 := by
  rw [unforgeableAdvantage, resign_unforgeableExperiment]
  simp

/-! ## The interaction at given keys, and with its secret key -/

/-- Key generation draws one bit and uses it as both keys. -/
@[expose] def keyed : SyncSignatureAlg ProbComp Unit Bool Bool Unit (Fin 1) where
  keygen := (fun b => (b, b)) <$> ($ᵗ Bool)
  sign _ _ _ := pure (some ())
  verify _ _ _ _ := true

/-- An adversary that asks nothing and returns a fixed forgery. -/
@[expose] def silent : UnforgeableAdversary unifSpec Bool (Fin 1) Unit Unit where
  forge _ := pure (0, (), ())

/-- At given keys, the silent adversary's result is its forgery with the given public key and
the empty history. -/
example (pk sk : Bool) :
    keyed.interactionWithKeys silent pk sk = pure (pk, (0, (), ()), emptyHistory) :=
  rfl

/-- The secret key returned beside the result is the one generated with the result's public key:
for `keyed`, the two are equal. -/
example {sk : Bool} {out : ExperimentResult Bool (Fin 1) Unit Unit}
    (h : (sk, out) ∈ support (keyed.interactionWithSecretKey silent)) : out.1 = sk := by
  have hkeys := keyed.mem_support_keygen_of_mem_support_interactionWithSecretKey silent h
  simp only [keyed, support_map, Set.mem_image, Prod.mk.injEq] at hkeys
  obtain ⟨b, _, h₁, h₂⟩ := hkeys
  exact h₁.symm.trans h₂

/-- Forgetting the secret key gives the interaction. -/
example : Prod.snd <$> keyed.interactionWithSecretKey silent = keyed.interaction silent :=
  keyed.snd_map_interactionWithSecretKey silent

end VCVioTest.SyncSignatureProbe

end
