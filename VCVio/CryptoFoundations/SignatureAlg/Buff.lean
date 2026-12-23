/-
Copyright (c) 2026 0xalpharush. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 0xalpharush
-/

module

public import VCVio.CryptoFoundations.SignatureAlg
public import VCVio.EvalDist.ProbabilityBounds
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation

/-!
# Beyond unforgeability: message binding and exclusive ownership

Unforgeability says nothing about signatures that verify under keys or messages the signer did
not intend. Cremers, Düzlü, Fiedler, Fischlin and Janson ("BUFFing signature schemes beyond
unforgeability", IEEE S&P 2021) name the properties that protocols rely on in practice. This
file defines three of them as games for an arbitrary scheme
`sigAlg : SignatureAlg (OracleComp spec) M PK SK S`, with advantages under a `ProbCompRuntime`.

* **Message binding (MBS).** No adversary can output a public key of its choice (possibly
  malformed) and one signature that verifies on two different messages.
* **Conservative exclusive ownership (S-CEO).** Given an honest public key and a signing oracle,
  no adversary can output a different public key under which a pair the oracle returned verifies.
* **Destructive exclusive ownership (S-DEO).** The same, for a signature the oracle returned on
  one message, verified on another message under a different key.

## Main definitions

* `SignatureAlg.messageBindingExperiment`, `SignatureAlg.messageBindingAdvantage`.
* `SignatureAlg.conservativeExclusiveOwnershipExperiment`,
  `SignatureAlg.conservativeExclusiveOwnershipAdvantage`.
* `SignatureAlg.destructiveExclusiveOwnershipExperiment`,
  `SignatureAlg.destructiveExclusiveOwnershipAdvantage`.

## Main statements

* `ProbCompRuntime.rom_evalDist_true_le`: a bound between two Boolean experiments run against
  the lazy random oracle from the empty cache is a bound between their random-oracle-runtime
  probabilities of `true`.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace SignatureAlg

variable {ι : Type} {spec : OracleSpec ι} {M PK SK S : Type}

/-- A message-binding adversary: using the ambient oracles, it outputs a public key of its
choice, two messages and a signature. -/
structure MessageBindingAdversary (_sigAlg : SignatureAlg (OracleComp spec) M PK SK S) where
  /-- Output a public key, two messages and one signature. -/
  main : OracleComp spec (PK × M × M × S)

open scoped Classical in
/-- The message-binding experiment: the adversary wins when its two messages differ and its
signature verifies on both under its public key. -/
noncomputable def messageBindingExperiment {sigAlg : SignatureAlg (OracleComp spec) M PK SK S}
    (adv : MessageBindingAdversary sigAlg) : OracleComp spec Bool := do
  let (pk, m, m', σ) ← adv.main
  let b ← sigAlg.verify pk m σ
  let b' ← sigAlg.verify pk m' σ
  return decide (m ≠ m') && b && b'

/-- The probability that `messageBindingExperiment adv` returns `true` under `runtime`. -/
noncomputable def messageBindingAdvantage {sigAlg : SignatureAlg (OracleComp spec) M PK SK S}
    (runtime : ProbCompRuntime (OracleComp spec)) (adv : MessageBindingAdversary sigAlg) :
    ℝ≥0∞ :=
  runtime.evalDist (messageBindingExperiment adv) {true}

/-- An exclusive-ownership adversary: given the honest public key, with the ambient oracles and a
signing oracle, it outputs a public key, a message and a signature. -/
structure ExclusiveOwnershipAdversary (_sigAlg : SignatureAlg (OracleComp spec) M PK SK S) where
  /-- Given the honest public key, output a public key, a message and a signature. -/
  main (pk : PK) : OracleComp (spec + (M →ₒ S)) (PK × M × S)

open scoped Classical in
/-- The S-CEO experiment. The adversary wins when its public key differs from the honest one,
`(m, σ)` came from the signing oracle, and `σ` verifies on `m` under its key. -/
noncomputable def conservativeExclusiveOwnershipExperiment
    {sigAlg : SignatureAlg (OracleComp spec) M PK SK S}
    (adv : ExclusiveOwnershipAdversary sigAlg) : OracleComp spec Bool := do
  let (pk, sk) ← sigAlg.keygen
  let ((pk', m, σ), log) ← sigAlg.runWithSigningOracle pk sk (adv.main pk)
  let verified ← sigAlg.verify pk' m σ
  return decide (pk' ≠ pk) && signingLogContains log m σ && verified

/-- The probability that `conservativeExclusiveOwnershipExperiment adv` returns `true` under
`runtime`. -/
noncomputable def conservativeExclusiveOwnershipAdvantage
    {sigAlg : SignatureAlg (OracleComp spec) M PK SK S}
    (runtime : ProbCompRuntime (OracleComp spec)) (adv : ExclusiveOwnershipAdversary sigAlg) :
    ℝ≥0∞ :=
  runtime.evalDist (conservativeExclusiveOwnershipExperiment adv) {true}

open scoped Classical in
/-- The S-DEO experiment. The adversary wins when its public key differs from the honest one,
the signing oracle returned `σ` on another message, and `σ` verifies on `m` under its key. -/
noncomputable def destructiveExclusiveOwnershipExperiment
    {sigAlg : SignatureAlg (OracleComp spec) M PK SK S}
    (adv : ExclusiveOwnershipAdversary sigAlg) : OracleComp spec Bool := do
  let (pk, sk) ← sigAlg.keygen
  let ((pk', m, σ), log) ← sigAlg.runWithSigningOracle pk sk (adv.main pk)
  let verified ← sigAlg.verify pk' m σ
  return decide (pk' ≠ pk) && log.any (fun e => decide (e.1 ≠ m ∧ (e.2 : S) = σ)) && verified

/-- The probability that `destructiveExclusiveOwnershipExperiment adv` returns `true` under
`runtime`. -/
noncomputable def destructiveExclusiveOwnershipAdvantage
    {sigAlg : SignatureAlg (OracleComp spec) M PK SK S}
    (runtime : ProbCompRuntime (OracleComp spec)) (adv : ExclusiveOwnershipAdversary sigAlg) :
    ℝ≥0∞ :=
  runtime.evalDist (destructiveExclusiveOwnershipExperiment adv) {true}

end SignatureAlg

/-- Comparing two Boolean experiments against the lazy random oracle, run from the empty cache,
compares their probabilities of `true` in the random-oracle runtime. -/
theorem ProbCompRuntime.rom_evalDist_true_le {ιh : Type} {hs : OracleSpec ιh} [DecidableEq ιh]
    [∀ t, SampleableType (hs.Range t)] (x y : OracleComp (unifSpec + hs) Bool)
    (h : Pr{let z ← (simulateQ (romImpl hs) x).run (∅ : hs.QueryCache)}[z.1 = true] ≤
      Pr{let z ← (simulateQ (romImpl hs) y).run (∅ : hs.QueryCache)}[z.1 = true]) :
    (ProbCompRuntime.rom hs).evalDist x {true} ≤ (ProbCompRuntime.rom hs).evalDist y {true} := by
  let : MeasurableSpace (Bool × hs.QueryCache) := ⊤
  rw [ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist]
  simp only [StateT.run'_eq, evalDist_map_of_discrete,
    MeasureTheory.Measure.map_apply Measurable.of_discrete (measurableSet_singleton true)]
  simpa only [prEvent_eq_evalDist_of_discrete, Set.preimage, Set.mem_singleton_iff] using h
