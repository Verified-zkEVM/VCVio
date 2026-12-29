/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.SymmEncAlg.Defs
public import VCVio.EvalDist.MeasureSemantics

/-!
# Measure and kernel security for symmetric encryption

This file states correctness and perfect secrecy of a symmetric encryption scheme for an explicit
lossless semantics `semantics : ProbabilitySemantics m`, which gives each computation a
probability measure. Correctness (`SymmEncAlg.completeWith`) says that every round trip has the
Dirac measure at `some msg`. Perfect secrecy (`SymmEncAlg.ciphertextRowsEqualWith`) says that
every message gives the same ciphertext measure. When the map from a message to its measure is
measurable, the round trip and the ciphertext rows form Mathlib Markov kernels, and both
predicates restate as equalities of kernel values.

`VCVio.CryptoFoundations.SymmEncAlg` states the same two notions, `SymmEncAlg.Complete` and
`SymmEncAlg.ciphertextRowsEqualAt`, for the `EvalDistSemantics m` instance with discrete
measurable structures. The predicates here are statements about output measures only. They say
nothing about running time, and a bound on the cost of a scheme is a separate statement.

## Main definitions

* `SymmEncAlg.completeWith`: every round trip has the Dirac measure at the input message.
* `SymmEncAlg.ciphertextRowsEqualWith`: every message gives the same ciphertext measure.
* `SymmEncAlg.completeKernel`, `SymmEncAlg.perfectSecrecyCipherKernel`: the round trip and the
  ciphertext rows as Markov kernels from messages.

## Main statements

* `SymmEncAlg.completeWith_iff_completeKernel_eq_dirac`,
  `SymmEncAlg.ciphertextRowsEqualWith_iff_kernel_rows_eq`: the two predicates in kernel form.
* `SymmEncAlg.ciphertextRowsEqualWith_of_constant`: a ciphertext measure that does not depend on
  the message gives perfect secrecy.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

universe v

namespace SymmEncAlg

variable {m : Type → Type v} [Monad m] {M K C : Type}

/-! ## Correctness -/

/-- The round-trip experiment as a Markov kernel from messages to decrypted outputs, given a proof
that its measure depends measurably on the message. It lets Mathlib's kernel API be applied to
correctness. -/
noncomputable def completeKernel [MeasurableSpace M]
    (semantics : ProbabilitySemantics m) (encAlg : SymmEncAlg m M K C)
    (hMeasurable : Measurable fun msg ↦ semantics.denote (encAlg.completenessExperiment msg)) :
    Kernel M (Option M) :=
  ⟨fun msg ↦ semantics.denote (encAlg.completenessExperiment msg), hMeasurable⟩

@[simp]
theorem completeKernel_apply [MeasurableSpace M]
    (semantics : ProbabilitySemantics m) (encAlg : SymmEncAlg m M K C)
    (hMeasurable : Measurable fun msg ↦ semantics.denote (encAlg.completenessExperiment msg))
    (msg : M) :
    encAlg.completeKernel semantics hMeasurable msg =
      semantics.denote (encAlg.completenessExperiment msg) := rfl

instance isMarkovKernel_completeKernel [MeasurableSpace M]
    (semantics : ProbabilitySemantics m) (encAlg : SymmEncAlg m M K C)
    (hMeasurable : Measurable fun msg ↦ semantics.denote (encAlg.completenessExperiment msg)) :
    IsMarkovKernel (encAlg.completeKernel semantics hMeasurable) where
  isProbabilityMeasure msg := semantics.isProbabilityMeasure (encAlg.completenessExperiment msg)

/-- Measure-level perfect correctness: every round trip has the Dirac law at the input message. -/
def completeWith [MeasurableSpace M]
    (encAlg : SymmEncAlg m M K C) (semantics : ProbabilitySemantics m) : Prop :=
  ∀ msg, semantics.denote (encAlg.completenessExperiment msg) = Measure.dirac (some msg)

/-- Kernel form of measure-level perfect correctness. -/
theorem completeWith_iff_completeKernel_eq_dirac [MeasurableSpace M]
    (encAlg : SymmEncAlg m M K C) (semantics : ProbabilitySemantics m)
    (hMeasurable : Measurable fun msg ↦ semantics.denote (encAlg.completenessExperiment msg)) :
    encAlg.completeWith semantics ↔
      ∀ msg, encAlg.completeKernel semantics hMeasurable msg = Measure.dirac (some msg) :=
  Iff.rfl

/-! ## Perfect secrecy -/

/-- The ciphertext rows as a Markov kernel from messages to ciphertexts, given a proof that the
row depends measurably on the message. Perfect secrecy says that this kernel is constant. -/
noncomputable def perfectSecrecyCipherKernel [MeasurableSpace M] [MeasurableSpace C]
    (semantics : ProbabilitySemantics m) (encAlg : SymmEncAlg m M K C)
    (hMeasurable : Measurable fun msg ↦
      semantics.denote (encAlg.perfectSecrecyCipherGivenMsgExperiment msg)) :
    Kernel M C :=
  ⟨fun msg ↦ semantics.denote (encAlg.perfectSecrecyCipherGivenMsgExperiment msg), hMeasurable⟩

@[simp]
theorem perfectSecrecyCipherKernel_apply [MeasurableSpace M] [MeasurableSpace C]
    (semantics : ProbabilitySemantics m) (encAlg : SymmEncAlg m M K C)
    (hMeasurable : Measurable fun msg ↦
      semantics.denote (encAlg.perfectSecrecyCipherGivenMsgExperiment msg))
    (msg : M) :
    encAlg.perfectSecrecyCipherKernel semantics hMeasurable msg =
      semantics.denote (encAlg.perfectSecrecyCipherGivenMsgExperiment msg) := rfl

instance isMarkovKernel_perfectSecrecyCipherKernel
    [MeasurableSpace M] [MeasurableSpace C]
    (semantics : ProbabilitySemantics m) (encAlg : SymmEncAlg m M K C)
    (hMeasurable : Measurable fun msg ↦
      semantics.denote (encAlg.perfectSecrecyCipherGivenMsgExperiment msg)) :
    IsMarkovKernel (encAlg.perfectSecrecyCipherKernel semantics hMeasurable) where
  isProbabilityMeasure msg :=
    semantics.isProbabilityMeasure (encAlg.perfectSecrecyCipherGivenMsgExperiment msg)

/-- Measure-level perfect secrecy: every pair of messages induces the same ciphertext measure. -/
def ciphertextRowsEqualWith [MeasurableSpace C]
    (encAlg : SymmEncAlg m M K C) (semantics : ProbabilitySemantics m) : Prop :=
  ∀ msg₀ msg₁,
    semantics.denote (encAlg.perfectSecrecyCipherGivenMsgExperiment msg₀) =
      semantics.denote (encAlg.perfectSecrecyCipherGivenMsgExperiment msg₁)

/-- Kernel-row form of measure-level perfect secrecy. -/
theorem ciphertextRowsEqualWith_iff_kernel_rows_eq [MeasurableSpace M] [MeasurableSpace C]
    (encAlg : SymmEncAlg m M K C) (semantics : ProbabilitySemantics m)
    (hMeasurable : Measurable fun msg ↦
      semantics.denote (encAlg.perfectSecrecyCipherGivenMsgExperiment msg)) :
    encAlg.ciphertextRowsEqualWith semantics ↔
      ∀ msg₀ msg₁,
        encAlg.perfectSecrecyCipherKernel semantics hMeasurable msg₀ =
          encAlg.perfectSecrecyCipherKernel semantics hMeasurable msg₁ :=
  Iff.rfl

/-- A ciphertext law independent of the message establishes measure-level perfect secrecy. -/
theorem ciphertextRowsEqualWith_of_constant [MeasurableSpace C]
    (encAlg : SymmEncAlg m M K C) (semantics : ProbabilitySemantics m) (law : Measure C)
    (hlaw : ∀ msg, semantics.denote (encAlg.perfectSecrecyCipherGivenMsgExperiment msg) = law) :
    encAlg.ciphertextRowsEqualWith semantics :=
  fun msg₀ msg₁ ↦ (hlaw msg₀).trans (hlaw msg₁).symm

end SymmEncAlg
