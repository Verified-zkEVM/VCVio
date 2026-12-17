/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ProjectionHistory
import HashSig.SLHDSA.SHAKE128s.Quantum.Serial.Constants

/-!
# Direct projection cost for parallel SHAKE-128s

The rejected component survives public routing with its full weight. The
direct charge controls the whole projection deficit for signing-free programs.
-/

public section
open Quantum Matrix
open scoped ENNReal Kronecker ComplexOrder
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open AdditiveOracle.Parallel QuantumRuntime ForsCoverage QuantumComp

variable {B : ℕ} {D : Finset Bytes} {A : QReg}
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D) (setup : Setup)
local notation "DB" => Database D DigestBits

open Classical in
/-- Weight of the amplitude difference from inserting the good projection
before the same routed operation, including decoding. -/
theorem routed_projection_error (h : List HashOutput) (k : ℕ) (E : QReg)
    (ρ : SubState (((Fin k → QuantumGame.Address B × DigestBits) × E) × DB))
    (total : CompressedTotalTable ρ.matrix) :
    let T := projectedTargets D setup h
    let Reg := (Fin k → QuantumGame.Address B × DigestBits) × E
    ENNReal.ofReal (routed (baseAddress inside) (offsets setup h) k E
      (compressedRuntime D DigestBits).batch
      (MatrixMap.conj ((1 : Matrix Reg Reg ℂ) ⊗ₖ (1 - goodProjector T)) ρ.matrix)).trace.re =
        potential (1 - goodProjector T) ρ.matrix := by
  intro T Reg
  have keep := total.conj_of_commute_uniformAt (1 - goodProjector T)
    (fun x => (Commute.one_left _).sub_left (commute_goodProjector_uniformAt T x))
  erw [trace_routed (baseAddress inside) (offsets setup h) k E keep]
  rw [potential, MatrixMap.amplifyLeft_conj]

/-- Combined transition and reserve charge per direct evaluation. -/
theorem projectionRate_le_sharp :
    projectionRate ≤ (2000000000000000001 : ℝ≥0∞) / 10^18 / 2^128 := by
  apply max_le
  · apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_ofReal transitionConstant_nonneg]
    unfold transitionConstant
    rw [Serial.sqrt_density_eq]
    have h : √2 ≤ 14142135623730950489 / 10^19 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have pos : 0 ≤ 1 - (2 : ℝ)⁻¹ ^ 128 := by norm_num
    calc
      _ ≤ (14142135623730950489 / 10^19 + 2 * (2:ℝ)⁻¹ ^ 64)^2 *
          (2:ℝ)⁻¹ ^ 128 / (1 - (2:ℝ)⁻¹ ^ 128) := by gcongr
      _ ≤ _ := by norm_num
  · apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_ofReal releaseConstant_nonneg]
    norm_num [releaseConstant]

/-- Both release statistics vanish in the absence of signing. -/
theorem releaseRun_zero (S : Finset Bytes) (p : Program B A)
    (none : p.IsQueryChargeBound requests 0) (kind : Release)
    (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × DB)) :
    releaseRun inside setup S p kind c h ρ = 0 := by
  induction p using QuantumComp.inductionOn with
  | pure => rfl
  | primBind A o next ih =>
    rw [isQueryChargeBound_primBind_iff] at none
    let op := (LocalSig.Interp.instruments o.val).frame DB
    change (∑' z, releaseRun inside setup S (next z) kind c h (op.post ρ z)) = 0
    simp only [fun z => ih z (none z) (op.post ρ z), tsum_zero]
  | queryBind A i E e next ih =>
    rw [isQueryChargeBound_queryBind_iff] at none
    cases i with
    | inl k =>
      let input := ((SubInstrument.relabel e).frame DB).post ρ ()
      exact ih () (none.2 ()) (overlayPost inside setup h k E input)
    | inr m => exact (Nat.not_succ_le_zero 0 none.1).elim

/-- A direct bound on the entire projection deficit when no signature is requested. -/
theorem exits_projection_le_of_no_requests
    (sep : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (p : Program B A) (initial : SubState A) {Q : ℕ} (work : p.IsQueryChargeBound points Q)
    (none : p.IsQueryChargeBound requests 0) :
    exits setup p initial .projection ≤ projectionRate * Q := by
  have b := exits_projection_le setup sep p initial work
  unfold releases at b
  rwa [releaseRun_zero _ _ _ _ none, releaseRun_zero _ _ _ _ none, add_zero, add_zero] at b

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
