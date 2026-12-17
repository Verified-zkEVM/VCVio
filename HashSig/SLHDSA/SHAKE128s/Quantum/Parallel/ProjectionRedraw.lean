/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ProjectionCost
public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointRelease
public import VCVio.Quantum.Oracle.Compressed.TotalTablePotential

/-!
# Averaged projection potential at signing

A change to an unavailable graph label is invisible to the public overlay.
At a signing reply the relevant test is availability in the extended ledger.
This permits charging new targets against the occupancy reserve separately
at each arrival, before averaging over the deferred nonce.
-/

public section
open Quantum Matrix
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumRuntime SLHDSA.SHAKE128s.CanonicalGraph ForsCoverage

variable {B : ℕ} {D : Finset Bytes} {A : QReg}
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
local notation "DB" => Database D DigestBits
local notation "Addr" => QuantumGame.Address B

/-- Both routing offsets and the projector are invariant at an unavailable coordinate. -/
theorem overlayPost_redraw (setup : Setup) (h : List HashOutput) (k : ℕ) (E : QReg)
    (ρ : SubState (((Fin k → Addr × DigestBits) × E) × DB))
    (i : Node) (v : Digest) (hi : ¬ available setup h i) :
    overlayPost inside (redraw setup i v) h k E ρ = overlayPost inside setup h k E ρ := by
  classical
  have off : offsets (B := B) (redraw setup i v) h = offsets setup h := by
    unfold offsets
    rw [openAt_redraw setup h i v hi]
  apply SubState.ext
  rw [overlayPost_matrix, overlayPost_matrix, off, projectedTargets_redraw D setup h i v hi]

private theorem projectedPost_redraw (D : Finset Bytes) {X : Type} [Fintype X] [DecidableEq X]
    (addr : X → D) (setup : Setup) (memo : Bytes → Digest) (h : List HashOutput)
    (k : (referenceSpec X).Port) (E : QReg) (e : A ≃ (referenceSpec X).In k × E)
    (ρ : SubState (A × Database D DigestBits)) (z : (referenceSpec X).Result k)
    (i : Node) (v : Digest) (hi : ¬ available setup (referenceLedger X k z h) i) :
    projectedPost D addr (redraw setup i v) memo h k E e ρ z =
      projectedPost D addr setup memo h k E e ρ z := by
  apply SubState.ext
  rw [matrix_projectedPost, matrix_projectedPost, queryStep_branch_apply, queryStep_branch_apply,
    DSubInstrument.branch_frame_apply, DSubInstrument.branch_frame_apply]
  rw [projectedSteps_branch_redraw D addr setup memo h i v k z hi]

/-- The entire signing post-state is unchanged if the reply leaves the label hidden. -/
theorem signPost_redraw (setup : Setup) (m : Message) (E : QReg) (e : A ≃ Unit × E)
    (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × DB)) (z : SigningResult)
    (i : Node) (v : Digest) (hi : ¬ available setup (referenceLedger Addr (.inr m) z h) i) :
    deferredPortPost inside (redraw setup i v) (.inr m) E e c h ρ z =
      deferredPortPost inside setup (.inr m) E e c h ρ z := by
  let addr := baseAddress inside
  refine (projectedPost_inr_eq_deferredPortPost D inside addr (redraw setup i v)
    c h m E e ρ z).symm.trans (Eq.trans ?_
      (projectedPost_inr_eq_deferredPortPost D inside addr setup c h m E e ρ z))
  exact projectedPost_redraw D addr setup c.installed h (.inr m) E e ρ z i v hi

variable (prf seed : Digest) (padding : Padding)
local notation "env" => (fun x : Cells => Setup.mk prf seed (x, padding))

open Classical in
/-- Over any redraw-stable set of separated setups, one signing request does
not increase the sum of the projection potentials of total-table states. -/
theorem sum_projected_sign_le (s : Finset Cells)
    (sep : ∀ x ∈ s, ¬ HashSeparation.Possible (seed, (env x).pk.root))
    (m : Message) (E : QReg) (e : A ≃ Unit × E) (c : NonceCache) (h : List HashOutput)
    (ρ : Cells → SubState (A × DB)) (total : ∀ x, CompressedTotalTable (ρ x).matrix)
    (stable : ∀ x i v, ¬ available (env x) h i → (Function.update x i v ∈ s ↔ x ∈ s))
    (same : ∀ x i v, ¬ available (env x) h i → ρ (Function.update x i v) = ρ x) :
    ∑ x ∈ s, ∑' z : SigningResult, potential
        (projectedPotential D (env x) (referenceLedger Addr (.inr m) z h))
        (deferredPortPost inside (env x) (.inr m) E e c h (ρ x) z).matrix ≤
      ∑ x ∈ s, potential (projectedPotential D (env x) h) (ρ x).matrix := by
  let σ := fun x => signingInput E e (ρ x)
  let g := fun x => if x ∈ s then (1 : ℝ) else 0
  let a := fun x => releaseCharge D Addr (env x) c.installed h (.inr m) (σ x)
  let w := fun x => releaseWeight D Addr (env x) c.installed h (.inr m) (σ x)
  have b : ∑ x ∈ s, a x ≤ ∑ x ∈ s, w x := by
    have avg := sum_releaseCharge_le_of_redraw D (X := Addr) prf seed padding c.installed h m σ g
      (fun x => by unfold g; split <;> norm_num)
      (fun x => posSemidef_callInput e (ρ x).posSemidef)
      (fun x j => by
        unfold σ signingInput
        erw [potential_callInput]
        exact (total x).potential_uniformAt_eq_zero j)
      (fun x i v hi => by simp only [g, stable x i v hi, σ, same x i v hi, and_self])
    have eq (f : Cells → ℝ≥0∞) : ∑ x, ENNReal.ofReal (g x) * f x = ∑ x ∈ s, f x := by
      simp [g, apply_ite ENNReal.ofReal, ite_mul]
    exact (eq a).symm.le.trans (avg.trans (eq w).le)
  have fin : ∑ x ∈ s, w x ≠ ∞ := by
    unfold w
    simp_rw [releaseWeight_inr_eq_sum]
    exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (potential_ne_top _ _)
  have step := Finset.sum_le_sum fun x hx =>
    projected_sign_step inside (env x) (sep x hx) m E e c h (ρ x)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at step
  apply (ENNReal.add_le_add_iff_left fin).mp
  exact step.trans ((add_le_add le_rfl b).trans_eq (add_comm _ _))

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
