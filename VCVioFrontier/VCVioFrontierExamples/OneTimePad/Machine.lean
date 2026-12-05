/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.Probabilistic.Sampling

public import VCVioFrontierExamples.OneTimePad.Words
public import VCVioFrontier.OracleComp.Realization
public import PolyFunFrontier.IPFunctor.Scoped.PolyTime

/-!
# The one-time pad on uniformly clocked fair-coin machines

The multi-tape machines in this module realize the word programs that encode VCVio's typed
one-time pad. Their output laws and halting proofs use the same machine and clock at every width.

`encryptMachine` and `roundTripMachine` come from derivations that follow their programs, at the
coin's encodings (`coinBoundary`) and over the answers that `fairBits` can give (`fairAnswers`).
The coin request is `isPolyRealizableWithSilentOn_monomialLift` at `fairBits_access`. Drawing one
fair bit per unit of the unary parameter is
`IsPolyRealizableWithSilentOn.sampleBits_multiTapePolyTime`, read at the length of the message by
`IsPolyRealizableWithSilentOn.precomp`. `IsPolyRealizableWithSilentOn.mapWith` applies the scoped
expression to the message and the key. `IsPolyRealizableWithSilentOn.machineRealization` then
chooses the machine against `fairBits`, whose handler is strict PPT at the coin's encodings
(`fairBits_access.isPPTOn`). `xorMachine` makes no coin request and comes from
`isPolyRealizableOn_ofFn` through `IsPolyRealizableOn.machineRealization`. The key scanner in
`keyWords_linear_machine` is built explicitly: it is cslib-frontier's
`Turing.MultiTapePTM.uniformListMachine`.
-/

public section

open MeasureTheory Turing.MultiTapeTM PFunctor PFunctor.FreeM PFunctor.DynSystem.DynComputation

namespace VCVioFrontier.OneTimePad

/-! ## Derivations -/

private theorem fairCoin_liftM :
    PFunctor.FreeM.liftM (P := coinSpec.toPFunctor) (m := Cslib.ProbComp)
      fairBits.toHandler oneTimePad.fairCoin = Cslib.ProbComp.uniform Bool :=
  PFunctor.FreeM.liftM_lift (m := Cslib.ProbComp) (P := coinSpec.toPFunctor) fairBits.toHandler ()

private theorem keyWords_sampleBits (n : ℕ) :
    sampleBits oneTimePad.fairCoin n = keyWords n := by
  induction n with
  | zero => exact keyWords_zero.symm
  | succ n ih => rw [sampleBits, keyWords_succ, ih]

/-- Drawing one fair bit per unit of the unary parameter has a polynomial run with silent calls
on every input, over the answers `fairBits` can give. -/
theorem keyWords_certificate :
    IsPolyRealizableWithSilentOn StepClass.multiTapePolyTime
      (coinBoundary encUnary encBits).withSilent fairAnswers Set.univ keyWords :=
  (IsPolyRealizableWithSilentOn.sampleBits_multiTapePolyTime fairBits_access.position
    (isPolyRealizableWithSilentOn_monomialLift fairBits_access (.const ())) (count := id)
    ComputableInPolyTime.id').congr keyWords_sampleBits

/-- At clock `n + 1`, the scanner on unary input `n` has the law of the encoded keys. -/
theorem keyWords_linear_machine (n : ℕ) :
    Cslib.ProbComp.eval (Turing.MultiTapePTM.uniformListMachine.runClosed (n + 1) (encUnary n)) =
      Cslib.ProbComp.eval (simulateQ fairBits (keyWords n)) := by
  rw [← keyWords_sampleBits]
  change _ = Cslib.ProbComp.eval ((sampleBits oneTimePad.fairCoin n).liftM fairBits.toHandler)
  rw [liftM_sampleBits fairCoin_liftM, Cslib.BitString.eval_sampleList]
  simpa only [encUnary_apply, List.length_replicate] using
    Turing.MultiTapePTM.eval_uniformListMachine (encUnary n)

open IPFunctor.ScopedSignature in
/-- Sample a key, then evaluate the scoped expression `key xor msg` with the sampled bits. -/
theorem encryptWord_certificate :
    IsPolyRealizableWithSilentOn StepClass.multiTapePolyTime
      (coinBoundary encBits encBits).withSilent fairAnswers Set.univ encryptWord := by
  have hxor : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.zipWith Bool.xor p.1)
      (encPair encBits encBits) encBits := by
    simpa only [Binary.denote_app, Binary.denote_fst, Binary.denote_snd] using
      wordTerm_polyTime (Binary.app Bool.xor Binary.snd Binary.fst)
  -- Draw a key as long as the message, then return the key xor the message.
  exact (keyWords_certificate.precomp ComputableInPolyTime.length_bits).mapWith hxor

open IPFunctor.ScopedSignature in
/-- The scoped expression `key xor (key xor msg)` uses the same sampled key in both places. -/
theorem roundTripWord_certificate :
    IsPolyRealizableWithSilentOn StepClass.multiTapePolyTime
      (coinBoundary encBits encBits).withSilent fairAnswers Set.univ roundTripWord := by
  have hxor : ComputableInPolyTime
      (fun p : List Bool × List Bool => p.2.zipWith Bool.xor (p.2.zipWith Bool.xor p.1))
      (encPair encBits encBits) encBits := by
    simpa only [Binary.denote_app, Binary.denote_fst, Binary.denote_snd] using
      wordTerm_polyTime (Binary.app Bool.xor Binary.snd (Binary.app Bool.xor Binary.snd Binary.fst))
  -- Draw a key as long as the message, then apply the key twice.
  exact (keyWords_certificate.precomp ComputableInPolyTime.length_bits).mapWith hxor

/-- A fixed machine realizing a word computation with its coin requests interpreted fairly. -/
abbrev WordMachine {α : Type} (input : α ↪ List Bool)
    (program : α → OracleComp coinSpec (List Bool)) :=
  MachineRealization (P := coinSpec.toPFunctor) fairBits.toHandler input encBits program

/-- Encoded output at the implementation's certified clock. -/
noncomputable abbrev WordMachine.output {α : Type} {input : α ↪ List Bool} {p}
    (M : WordMachine input p) (a : α) : PMF (List Bool) :=
  MachineRealization.output M a

/-- The identity word encoding gives agreement with the unchanged sampled output. -/
theorem WordMachine.agrees {α : Type} {input : α ↪ List Bool} {p}
    (M : WordMachine input p) (a : α) :
    M.output a = Cslib.ProbComp.eval (simulateQ fairBits (p a)) := by
  unfold WordMachine.output MachineRealization.output simulateQ
  have h := M.encoded_law a
  simp only [encBits, Function.Embedding.coe_refl, PMF.map_id] at h
  exact h

/-- The output at the same clock at which the machine halts has the source program's law. -/
theorem WordMachine.output_law {α : Type} {input : α ↪ List Bool} {p}
    (M : WordMachine input p) (a : α)
    (words : MeasurableSpace (List Bool)) :
    let _ := words
    (M.output a).toMeasure = 𝒟[p a] := by
  let _ := words
  dsimp only
  rw [M.output_measure a words, evalDist_eq_toMeasure, Cslib.ProbComp.eval_map]
  have h := (evalDist_fairBits (p a)).symm
  simp only [encBits, Function.Embedding.coe_refl, PMF.map_id, simulateQ] at h ⊢
  exact h

/-- A fixed fair-coin machine realizing encryption at every message width. -/
noncomputable def encryptMachine : WordMachine encBits encryptWord :=
  encryptWord_certificate.machineRealization fairBits.toHandler fairBits_access.isPPTOn

/-- A fixed fair-coin machine realizing the common-key encryption and decryption experiment. -/
noncomputable def roundTripMachine : WordMachine encBits roundTripWord :=
  roundTripWord_certificate.machineRealization fairBits.toHandler fairBits_access.isPPTOn

/-- A machine for encryption and decryption with an externally supplied key and data word. -/
noncomputable def xorMachine :
    WordMachine (encPair encBits encBits)
      (fun p : List Bool × List Bool => pure (p.1.zipWith Bool.xor p.2)) :=
  (isPolyRealizableOn_ofFn (bd := coinBoundary (encPair encBits encBits) encBits)
    (allows := fairAnswers) (s := Set.univ)
    IPFunctor.ScopedSignature.wordXor_polyTime).machineRealization fairBits.toHandler
    fairBits_access.isPPTOn

/-- The machine computes the typed bitwise XOR for each key and message, including keys of
probability zero under any chosen external key distribution. -/
theorem xorMachine_exact {n : ℕ} (k msg : BitVec n) :
    xorMachine.output (word k, word msg) = PMF.pure (word (k ^^^ msg)) := by
  rw [WordMachine.agrees, word_xor]
  rfl

/-- The decryption kernel inverts encryption at the same caller-supplied key. -/
theorem xorMachine_decrypt {n : ℕ} (k msg : BitVec n) :
    xorMachine.output (word k, word (k ^^^ msg)) = PMF.pure (word msg) := by
  rw [xorMachine_exact, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- The machine's ciphertext measure is the encoded uniform measure on the entire message space. -/
theorem encryptMachine_uniform (words : MeasurableSpace (List Bool)) {n : ℕ} (msg : BitVec n) :
    let _ := words
    (encryptMachine.output (word msg)).toMeasure =
      Measure.map word (ProbabilityTheory.uniformOn (Set.univ : Set (BitVec n))) :=
  (encryptMachine.output_law _ words).trans (encryptWord_law words msg)

/-- Every two messages of equal width have the same machine ciphertext distribution. -/
theorem encryptMachine_rows {n : ℕ} (m₀ m₁ : BitVec n) :
    encryptMachine.output (word m₀) = encryptMachine.output (word m₁) := by
  let _ : MeasurableSpace (List Bool) := ⊤
  apply PMF.toMeasure_injective
  exact (encryptMachine.output_law _ ⊤).trans
    ((encryptWord_rows ⊤ m₀ m₁).trans (encryptMachine.output_law _ ⊤).symm)

/-- At its certified clock the round-trip machine outputs the original message with certainty. -/
theorem roundTripMachine_correct {n : ℕ} (msg : BitVec n) :
    roundTripMachine.output (word msg) = PMF.pure (word msg) := by
  let _ : MeasurableSpace (List Bool) := ⊤
  apply PMF.toMeasure_injective
  rw [PMF.toMeasure_pure]
  exact (roundTripMachine.output_law _ ⊤).trans (roundTripWord_law ⊤ msg)

end VCVioFrontier.OneTimePad
