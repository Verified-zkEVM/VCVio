/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.HiddenStep

/-!
# Accumulated squared disagreement on parallel SHAKE-128s histories

Each local discrepancy is evaluated before the corresponding projected
query. Both continuations and signing replies follow the projected run.
The estimate covers only direct calls to the two graph overlays.
-/

public section
open Quantum IPFunctor OracleComp OracleSpec MeasureTheory
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumRuntime QuantumComp SLHDSA.SHAKE128s.CanonicalGraph ForsCoverage

variable {B : ℕ} {D : Finset Bytes} {A : QReg}
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
local notation "DB" => Database D DigestBits
local notation "Addr" => QuantumGame.Address B

/-- Total squared direct-call error along the projected execution. -/
@[expose] noncomputable def errorRun (setup : Setup) (S : Finset Bytes) (p : Program B A) :
    NonceCache → List HashOutput → SubState (A × DB) → ℝ≥0∞ :=
  IFreeM.fold (P := QuantumComp.toIPFunctor operations (ports B))
    (D := fun U => NonceCache → List HashOutput → SubState (U × DB) → ℝ≥0∞)
    (fun _ _ _ _ _ => 0)
    (fun _ cmd next => match cmd with
      | .prim o => fun c h ρ =>
          let op := (LocalSig.Interp.instruments o.val).frame DB
          ∑' z, next (.up z) c h (op.post ρ z)
      | .query (.inl k) E e => fun c h ρ =>
          let input := ((SubInstrument.relabel e).frame DB).post ρ ()
          batchError inside setup h k E input +
            next (.up ()) c h (overlayPost inside setup h k E input)
      | .query (.inr m) E e => fun c h ρ =>
          withSigningNonce S c m.frame fun c' => ∑' z : SigningResult,
            next (.up z.2) c' (referenceLedger Addr (.inr m) z h)
              (deferredPortPost inside setup (.inr m) E e c' h ρ z)) p

/-- The projection and hidden weights use exactly the same incoming states
as the accumulated operator discrepancy. -/
theorem errorRun_le (setup : Setup) (S : Finset Bytes) (p : Program B A)
    (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × DB)) :
    errorRun inside setup S p c h ρ ≤ exitMass inside setup S p .projection c h ρ +
      4 * hiddenRun inside setup S p c h ρ := by
  classical
  induction p using QuantumComp.inductionOn generalizing c h with
  | pure => exact zero_le
  | primBind A o next ih =>
    let op := (LocalSig.Interp.instruments o.val).frame DB
    have b := tsum_le_tsum fun z => ih z c h (op.post ρ z)
    rw [tsum_add, ENNReal.tsum_mul_left] at b
    change _ ≤ (0 + ∑' z, exitMass inside setup S (next z) .projection c h (op.post ρ z)) + _
    rw [zero_add]
    exact b
  | queryBind A i E e next ih =>
    cases i with
    | inl k =>
      let input := ((SubInstrument.relabel e).frame DB).post ρ ()
      let post := overlayPost inside setup h k E input
      have b := add_le_add (batchError_le inside setup h k E input) (ih () c h post)
      rw [add_add_add_comm, ← mul_add] at b
      change batchError inside setup h k E input + errorRun inside setup S (next ()) c h post ≤
        (potential (1 - goodProjector (projectedTargets D setup h)) input.matrix +
          exitMass inside setup S (next ()) .projection c h post) +
          4 * (rowWeight (hiddenBatch (B := B) (k := k) (E := E) setup h) input.matrix +
            hiddenRun inside setup S (next ()) c h post)
      have switch (U : Type) [dec : DecidableEq U] :
          (fun a b : U => Classical.propDecidable (a = b)) = dec := Subsingleton.elim _ _
      set_option synthInstance.maxSize 4096 in
        rw [switch ((Fin k → Addr × DigestBits) × E)]
      exact b
    | inr m =>
      let post := fun c' z => deferredPortPost inside setup (.inr m) E e c' h ρ z
      let hist := fun z => referenceLedger Addr (.inr m) z h
      have b := withSigningNonce_mono S c m.frame fun c' =>
        tsum_le_tsum fun z : SigningResult => ih z.2 c' (hist z) (post c' z)
      simp only [tsum_add, ENNReal.tsum_mul_left, withSigningNonce_add,
        withSigningNonce_mul_left] at b
      exact b

local notation "Draw" => (Digest × Digest) × (Cells × Padding)
variable (p : PublicKey → Program B A) (initial : SubState A)

/-- Expected sum of squared batch errors over the canonical draw. -/
@[expose] noncomputable def meanBatchError : ℝ≥0∞ :=
  letI : MeasurableSpace Draw := ⊤
  ∫⁻ z, let setup : Setup := ⟨z.1.1, z.1.2, z.2⟩
        let prog := p setup.pk
        errorRun (Wire.inside setup.pk prog) setup (frames prog) prog (fun _ => none) []
          (initial.prod (SubState.basis Database.empty)) ∂𝒟[$ᵗ Draw]

/-- A direct point bound suffices even with adaptive batches and signing. -/
theorem meanBatchError_le {Q : ℕ} (work : ∀ pk, (p pk).IsQueryChargeBound points Q) :
    meanBatchError p initial ≤ 6000000000000000001 / 10 ^ 18 / 2 ^ 128 * Q + 1 / 2 ^ 165 := by
  let : MeasurableSpace Draw := ⊤
  have b : meanBatchError p initial ≤ meanProjection p initial + 4 * meanHidden p initial := by
    unfold meanBatchError meanProjection meanHidden
    rw [← lintegral_const_mul _ measurable_from_top,
      ← lintegral_add_left measurable_from_top]
    refine lintegral_mono fun z => ?_
    let setup : Setup := ⟨z.1.1, z.1.2, z.2⟩
    let prog := p setup.pk
    exact errorRun_le (Wire.inside setup.pk prog) setup (frames prog) prog (fun _ => none) []
      (initial.prod (SubState.basis Database.empty))
  refine (b.trans (meanProjection_add_four_meanHidden_le p initial work)).trans ?_
  refine add_le_add
    (mul_le_mul_left ((add_le_add projectionRate_le_sharp le_rfl).trans ?_) _) le_rfl
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
