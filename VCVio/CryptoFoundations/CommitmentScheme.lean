/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.ReachableWhen
public import VCVio.OracleComp.Support
public import PolyFun.PFunctor.Free.WP
public import VCVio.OracleComp.SimSemantics.SimulateQ
public import ToMathlib.Data.Set.Functor
public import VCVio.OracleComp.EvalDist.AnswerMeasure
public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.OracleComp.Constructions.UniformFinMeasure
public import ToMathlib.MeasureTheory.Measure.Bool

/-!
# Commitment Schemes

This file defines non-interactive commitment schemes and their standard properties:
correctness, hiding, binding and trapdoor extraction. A scheme samples public parameters, commits
to a message by producing a commitment and an opening, and checks an opening deterministically.
Hiding says that the commitment reveals nothing about the message. Binding says that no adversary
can open one commitment to two different messages. All algorithms and adversaries are `ProbComp`
computations.

## Main definitions

* `CommitmentScheme PP M C D`: a commitment scheme with public parameters `PP`, messages `M`,
  commitments `C` and openings `D`.
* `CommitmentScheme.PerfectlyCorrect`: every honest commitment and opening verifies.
* `CommitmentScheme.PerfectlyHiding`: for honest parameters, the distribution of the commitment
  does not depend on the message.
* `CommitmentScheme.hidingGame`, `CommitmentScheme.hidingAdvantage`: the computational hiding
  game and the adversary's advantage `|Pr[b = b'] - Pr[b ≠ b']|` in it.
* `CommitmentScheme.bindingExperiment`, `CommitmentScheme.bindingAdvantage`: the computational
  binding experiment and the probability that the adversary wins it.
* `CommitmentScheme.TrapdoorExtractor PP TD C M`: a setup that also outputs a trapdoor, and an
  algorithm that recovers the message from a commitment with the trapdoor.
* `CommitmentScheme.TrapdoorExtractor.SetupConsistent`: the trapdoor setup gives the same
  distribution of public parameters as the honest setup.
* `CommitmentScheme.extractExperiment`: the experiment in which the extractor tries to recover
  an honestly committed message.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

/-- A non-interactive commitment scheme with public parameters `PP`, message space `M`,
commitment space `C`, and opening (decommitment) space `D`. `setup` samples the public
parameters, `commit pp m` returns a commitment with its opening, and `verify pp m c d` checks
that `d` opens `c` to `m`. -/
structure CommitmentScheme (PP M C D : Type) where
  /-- Generate public parameters (e.g. a common reference string). -/
  setup : ProbComp PP
  /-- Commit to a message, producing a commitment and an opening. -/
  commit (pp : PP) (m : M) : ProbComp (C × D)
  /-- Deterministic verification that an opening is valid. -/
  verify (pp : PP) (m : M) (c : C) (d : D) : Bool

namespace CommitmentScheme

variable {PP M C D : Type}

/-- A commitment scheme is perfectly correct if, for every possible output `pp` of `setup`,
every message `m` and every possible output `(c, d)` of `commit pp m`, `verify pp m c d` is
`true`. -/
def PerfectlyCorrect (cs : CommitmentScheme PP M C D) : Prop :=
  ∀ pp, pp ∈ support cs.setup →
    ∀ m cd, cd ∈ support (cs.commit pp m) → cs.verify pp m cd.1 cd.2 = true

/-- A commitment scheme is perfectly hiding if, for every possible output `pp` of `setup` and
all messages `m₁`, `m₂`, the commitment (first component) of `commit pp m₁` has the same
distribution as that of `commit pp m₂`. The commitments carry the discrete measurable structure,
so the distributions agree on every event. -/
def PerfectlyHiding (cs : CommitmentScheme PP M C D) : Prop :=
  letI : MeasurableSpace C := ⊤
  ∀ pp, pp ∈ support cs.setup →
    ∀ m₁ m₂, 𝒟[Prod.fst <$> cs.commit pp m₁] = 𝒟[Prod.fst <$> cs.commit pp m₂]

/-! ### Computational hiding -/

/-- A two-phase hiding adversary: phase 1 chooses two messages given the public parameters;
phase 2 receives the commitment and tries to guess which message was committed.
`State` carries information between the two phases. -/
structure HidingAdversary (PP M C : Type) where
  /-- State carried from the message-choice phase to the distinguishing phase. -/
  State : Type
  /-- Given the public parameters, choose the two messages and a state. -/
  chooseMessages : PP → ProbComp (M × M × State)
  /-- Given the state and the commitment, guess which message was committed. -/
  distinguish : State → C → ProbComp Bool

/-- Hiding experiment. The challenger samples `pp`, and the adversary chooses two messages
`m₁`, `m₂`. The challenger draws a uniform bit `b` and commits to `m₁` if `b = true` and to `m₂`
otherwise. The adversary sees the commitment and outputs a guess `b'`. The experiment returns
`b == b'`, which is `true` when the adversary guessed the bit. -/
def hidingGame (cs : CommitmentScheme PP M C D) (adversary : HidingAdversary PP M C) :
    ProbComp Bool := do
  let pp ← cs.setup
  let (m₁, m₂, st) ← adversary.chooseMessages pp
  let b ← $ᵗ Bool
  let (c, _) ← cs.commit pp (if b then m₁ else m₂)
  let b' ← adversary.distinguish st c
  return (b == b')

/-- The hiding advantage of an adversary: the Boolean bias `Measure.boolBias` of
`hidingGame`, that is `|Pr[b = b'] - Pr[b ≠ b']|`. This is twice the textbook advantage
`|Pr[b = b'] - 1/2|`. -/
noncomputable def hidingAdvantage (cs : CommitmentScheme PP M C D)
    (adversary : HidingAdversary PP M C) : ℝ≥0∞ :=
  𝒟[cs.hidingGame adversary].boolBias

/-! ### Computational binding -/

/-- A binding adversary outputs a commitment with two openings to different messages. -/
def BindingAdversary (PP M C D : Type) := PP → ProbComp (C × M × D × M × D)

/-- Binding experiment: the challenger samples `pp`, and the adversary outputs a commitment `c`
with two message-opening pairs `(m₁, d₁)` and `(m₂, d₂)`. The experiment returns `true` iff
`m₁ ≠ m₂` and both openings verify for `c`. -/
def bindingExperiment [DecidableEq M] (cs : CommitmentScheme PP M C D)
    (adversary : BindingAdversary PP M C D) : ProbComp Bool := do
  let pp ← cs.setup
  let (c, m₁, d₁, m₂, d₂) ← adversary pp
  return (decide (m₁ ≠ m₂) && cs.verify pp m₁ c d₁ && cs.verify pp m₂ c d₂)

/-- The binding advantage of an adversary: the probability `Pr[bindingExperiment = true]` that
it opens a single commitment to two distinct messages. -/
noncomputable def bindingAdvantage [DecidableEq M] (cs : CommitmentScheme PP M C D)
    (adversary : BindingAdversary PP M C D) : ℝ≥0∞ :=
  𝒟[cs.bindingExperiment adversary] {true}

/-! ### Trapdoor extractability -/

/-- A trapdoor extractor for a commitment scheme: an alternative setup that outputs a trapdoor
together with the public parameters, and a possibly probabilistic algorithm that recovers the
committed message from a commitment using the trapdoor.

The name says "trapdoor" to leave room for other kinds of extraction, such as extraction by
rewinding. -/
structure TrapdoorExtractor (PP TD C M : Type) where
  /-- Generate public parameters together with an extraction trapdoor. -/
  setupExtract : ProbComp (PP × TD)
  /-- Recover the committed message from a commitment using the trapdoor. -/
  extract : TD → C → ProbComp M

/-- The extraction setup produces the same public parameter distribution as
the scheme's normal setup. Required for reductions that swap in the
trapdoor setup without the adversary noticing. -/
def TrapdoorExtractor.SetupConsistent {TD : Type} (extractor : TrapdoorExtractor PP TD C M)
    (cs : CommitmentScheme PP M C D) : Prop :=
  letI : MeasurableSpace PP := ⊤
  𝒟[Prod.fst <$> extractor.setupExtract] = 𝒟[cs.setup]

/-- Extraction experiment: generate parameters with a trapdoor, honestly commit to the message
`m`, and return `true` iff the extractor recovers `m` from the commitment.

The definition fixes no error tolerance. Two common requirements are:
- Perfect extraction: `∀ m, 𝒟[extractExperiment cs ext m] {true} = 1`
- Computational: bound `1 - 𝒟[extractExperiment cs ext m] {true}` -/
def extractExperiment [DecidableEq M] (cs : CommitmentScheme PP M C D) {TD : Type}
    (extractor : TrapdoorExtractor PP TD C M) (m : M) : ProbComp Bool := do
  let (pp, td) ← extractor.setupExtract
  let (c, _) ← cs.commit pp m
  let m' ← extractor.extract td c
  return decide (m' = m)

end CommitmentScheme
