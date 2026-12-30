/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module
public import VCVio.CryptoFoundations.GroupModel.DecodingSeparation

/-!
# S2 and the trivial attacks at the identity encoding

The test instance of S2 is a field `F` with uniform sampling as a module over itself, with the
generator `1`, the encoding `id` and the decoding `some`. There both trivial attacks win with
probability `1`. For two handle adversaries without decoding, the two sides of
`GroupModel.recoveryExperiment_toDecoding` evaluate to the same number: `1/|F|` for the adversary
that returns the handle of the generator, and `1` for the adversary that reads the logarithm from
its input and builds the handle with one `smul`, so the statement does not separate the classes.

At the generator `0` the first adversary wins the game with probability `1`, while the reduction
succeeds with probability `1/|F|`, so the hypothesis `g ≠ 0` cannot be dropped. With a constant
encoding and a decoding that always fails, each trivial attack wins with probability `1/|F|`.
The examples on `decImpl` check `decImpl_map` and `decImpl_extends` through an ordinary import.
-/

public section

open OracleComp OracleSpec DiffieHellman
open scoped ENNReal

namespace GroupModel

variable {F : Type} [Field F] [DecidableEq F] [SampleableType F]

/-! ## The decoding oracle through an ordinary import

No library proof uses `decImpl_map` or `decImpl_extends`. These examples check them at their
stated generality. The first transports a decoding that does not depend on the table along the
projection of the tracking model. It is not a tracking instance of the decoding oracle. The second
checks table growth in `ProbComp`. They fail if either lemma gains a hypothesis these instances
do not meet, or if its instance arguments stop resolving for `ProbComp`. -/

example (e : F) (tbl : Tbl fun _ : Unit => Coeffs F × F) :
    let φ := Model.Hom.snd (free.discrete F Unit) (Model.group F)
    Prod.map id (mapTbl fun s => φ.toFun s) <$>
        (decImpl (m := ProbComp) (fun _ (e : F) => some ((0 : Coeffs F), e)) ⟨(), e⟩).run tbl =
      (decImpl (fun _ => some) ⟨(), e⟩).run (mapTbl (fun s => φ.toFun s) tbl) :=
  decImpl_map (Model.Hom.snd (free.discrete F Unit) (Model.group F))
    (fun _ (e : F) => some ((0 : Coeffs F), e)) (fun _ => some)
    (fun s e => congrArg some
      (Model.Hom.snd_apply (free.discrete F Unit) (Model.group F) s ((0 : Coeffs F), e)))
    ⟨(), e⟩ tbl

example (dec : F → Option F) (e : F) (tbl : Tbl fun _ : Unit => F)
    (z : Option Handle × Tbl fun _ : Unit => F)
    (hz : z ∈ support ((decImpl (m := ProbComp) (fun _ => dec) ⟨(), e⟩).run tbl)) :
    Tbl.Extends tbl z.2 :=
  decImpl_extends _ _ tbl z hz

/-! ## The trivial attacks at the test instance

The attack theorems are stated for every encoding and decoding under one hypothesis each. These
tests check that the hypotheses hold at the instance `enc := id`, with `dec := some` or the
decoding by choice, so that the theorems are not vacuous there. They fail if an attack theorem
gains a hypothesis that the instance does not meet. -/

/-- Both trivial attacks win with probability `1` at the identity encoding with decoding `some`,
over every field with uniform sampling. -/
theorem recovery_attacks_id_some :
    Pr{let b ← recoveryExperiment (1 : F) id some (recoveryDecodingAttack F F)}[b = true] = 1 ∧
      Pr{let b ← elementRecoveryExperiment F (1 : F) id (elementRecoveryAttack some)}[b = true] =
        1 :=
  ⟨recoveryExperiment_recoveryDecodingAttack_eq_one 1 id some fun _ => rfl,
    elementRecoveryExperiment_elementRecoveryAttack_eq_one 1 id some fun _ => rfl⟩

/-- The standard attack with the decoding by choice wins with probability `1` at the identity
encoding, which is injective, over every field with uniform sampling. -/
theorem elementRecovery_inverseDecoding_id :
    Pr{let b ← (elementRecoveryExperiment F (1 : F) id
      (elementRecoveryAttack (inverseDecoding F 1 id)))}[b = true] = 1 :=
  elementRecoveryExperiment_elementRecoveryAttack_eq_one_of_injOn 1 id fun _ _ _ _ h => h

/-! ## Both sides of S2 for concrete adversaries

Each test evaluates the game and the discrete-logarithm experiment of `recoveryReduction`
separately, without `recoveryExperiment_toDecoding`. The tests fail if the game stops starting
from the table `[g]`, if the reduction stops reading the coefficient at the handle of `g`, or if
the tracking run stops scaling representations with `smul`. -/

/-- The adversary that reads the logarithm from the identity encoding and builds the handle with
one `smul` wins with probability `1` on both sides of S2. An algebraic adversary without decoding
wins as surely as one with decoding when the encoding carries the element. -/
theorem recovery_smul_input :
    let A : RecoveryAdversary F F := fun e =>
      (spec F groupSig + (encSpec (fun _ : Unit => F) + unifSpec)).query (.inl (.smul () e 0))
    Pr{let b ← recoveryExperiment (1 : F) id some A.toDecoding}[b = true] = 1 ∧
      Pr{let b ← dlogExperiment (1 : F) (recoveryReduction id A)}[b = true] = 1 := by
  intro A
  have hG : recoveryExperiment (1 : F) id some A.toDecoding =
      (do let x ← $ᵗ F; return decide ((x • (1 : F)) • (1 : F) = x • 1)) := rfl
  have hR (X : F) : recoveryReduction id A 1 X =
      pure ((X • (Pi.single 0 1 : Coeffs F)) 0) := rfl
  refine ⟨?_, ?_⟩
  · simp [hG]
  · simp [dlogExperiment, hR]

variable [Fintype F]

/-- The adversary that returns the handle of the generator wins exactly when `x = 1`: both sides
of S2 are `1/|F|`. -/
theorem recovery_generator_handle :
    let A : RecoveryAdversary F F := fun _ => pure 0
    Pr{let b ← recoveryExperiment (1 : F) id some A.toDecoding}[b = true] =
        (Fintype.card F : ℝ≥0∞)⁻¹ ∧
      Pr{let b ← dlogExperiment (1 : F) (recoveryReduction id A)}[b = true] =
        (Fintype.card F : ℝ≥0∞)⁻¹ := by
  intro A
  have hG : recoveryExperiment (1 : F) id some A.toDecoding =
      (do let x ← $ᵗ F; return decide ((1 : F) = x • 1)) := rfl
  have hR (X : F) : recoveryReduction id A 1 X = pure 1 := rfl
  refine ⟨?_, ?_⟩
  · simp only [hG, prEvent_norm, decide_eq_true_eq, smul_eq_mul, mul_one]
    exact SampleableType.prEvent_uniformSample_eq_singleton' 1
  · simp only [dlogExperiment, hR, pure_bind, prEvent_norm, decide_eq_true_eq]
    exact SampleableType.prEvent_uniformSample_eq_singleton' 1

/-! ## Negative cases

The hypothesis `g ≠ 0` of `recoveryExperiment_toDecoding` cannot be dropped, and a constant
encoding defeats both trivial attacks. The tests fail if the game's initial table or its
comparison changes at `g = 0`, if the `none` branch of `decImpl` returns a handle, or if the
decoding attack's default handle changes. -/

/-- At the generator `0`, the adversary that returns the handle of the generator wins the game
with probability `1`, while the reduction succeeds with probability `1/|F|`. -/
theorem recovery_zero_generator :
    let A : RecoveryAdversary F F := fun _ => pure 0
    Pr{let b ← recoveryExperiment (0 : F) id some A.toDecoding}[b = true] = 1 ∧
      Pr{let b ← dlogExperiment (0 : F) (recoveryReduction id A)}[b = true] =
        (Fintype.card F : ℝ≥0∞)⁻¹ := by
  intro A
  have hG : recoveryExperiment (0 : F) id some A.toDecoding =
      (do let x ← $ᵗ F; return decide ((0 : F) = x • 0)) := rfl
  have hR (X : F) : recoveryReduction id A 0 X = pure 1 := rfl
  refine ⟨?_, ?_⟩
  · simp [hG]
  · simp only [dlogExperiment, hR, pure_bind, prEvent_norm, decide_eq_true_eq]
    exact SampleableType.prEvent_uniformSample_eq_singleton' 1

/-- With the constant encoding and the decoding that always fails, the decoding attack returns
the handle of the generator and the standard attack returns `0`: each wins with probability
`1/|F|`. -/
theorem recovery_attacks_constant_encoding :
    Pr{let b ← (recoveryExperiment (1 : F) (fun _ => ()) (fun _ => none)
        (recoveryDecodingAttack F Unit))}[b = true] = (Fintype.card F : ℝ≥0∞)⁻¹ ∧
      Pr{let b ← (elementRecoveryExperiment F (1 : F) (fun _ => ())
        (elementRecoveryAttack fun _ => none))}[b = true] = (Fintype.card F : ℝ≥0∞)⁻¹ := by
  have hG : recoveryExperiment (1 : F) (fun _ => ()) (fun _ => none)
      (recoveryDecodingAttack F Unit) =
        (do let x ← $ᵗ F; return decide ((1 : F) = x • 1)) := rfl
  have hE : elementRecoveryExperiment F (1 : F) (fun _ => ())
      (elementRecoveryAttack fun _ => none) =
        (do let x ← $ᵗ F; return decide ((0 : F) = x • 1)) := rfl
  refine ⟨?_, ?_⟩
  · simp only [hG, prEvent_norm, decide_eq_true_eq, smul_eq_mul, mul_one]
    exact SampleableType.prEvent_uniformSample_eq_singleton' 1
  · simp only [hE, prEvent_norm, decide_eq_true_eq, smul_eq_mul, mul_one]
    exact SampleableType.prEvent_uniformSample_eq_singleton' 0

end GroupModel
