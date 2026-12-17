/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ProjectionStep

/-!
# Projection loss across adaptive public programs

The deferred signer installs a randomizer before evaluating the release
terms. Direct batches spend their lane count out of the initial point
reserve. The release charge and released occupancy are kept separate for
averaging over graph labels.
-/

public section
open Quantum IPFunctor Matrix
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumRuntime QuantumComp ForsCoverage

variable {B : ℕ} {D : Finset Bytes} {A : QReg}
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D) (setup : Setup) (S : Finset Bytes)
local notation "DB" => Database D DigestBits
local notation "Addr" => QuantumGame.Address B

/-- The two signing contributions to the projection comparison. -/
inductive Release where
  /-- Weight outside the projector of the released targets. -/
  | charge
  /-- Previously reserved occupancy of the newly released rows. -/
  | weight

/-- Evaluate one release statistic on the same history as the projection losses. -/
@[expose] noncomputable def releaseRun (p : Program B A) :
    Release → NonceCache → List HashOutput → SubState (A × DB) → ℝ≥0∞ :=
  IFreeM.fold (P := QuantumComp.toIPFunctor operations (ports B))
    (D := fun U => Release → NonceCache → List HashOutput → SubState (U × DB) → ℝ≥0∞)
    (fun _ _ _ _ _ _ => 0)
    (fun _ cmd next => match cmd with
      | .prim o => fun kind c h ρ =>
          let op := (LocalSig.Interp.instruments o.val).frame DB
          ∑' z, next (.up z) kind c h (op.post ρ z)
      | .query (.inl k) E e => fun kind c h ρ =>
          let input := ((SubInstrument.relabel e).frame DB).post ρ ()
          next (.up ()) kind c h (overlayPost inside setup h k E input)
      | .query (.inr m) E e => fun kind c h ρ =>
          withSigningNonce S c m.frame fun c' =>
            (match kind with
             | .charge => releaseCharge D Addr setup c'.installed h (.inr m) (signingInput E e ρ)
             | .weight => releaseWeight D Addr setup c'.installed h (.inr m) (signingInput E e ρ)) +
            ∑' z : SigningResult, next (.up z.2) kind c' (referenceLedger Addr (.inr m) z h)
              (deferredPortPost inside setup (.inr m) E e c' h ρ z)) p

/-- Every unit of lost mass is paid by the initial potential, direct points,
or signing releases. All weights are evaluated on the projected history. -/
theorem projection_amortized
    (sep : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (p : Program B A) {Q : ℕ} (work : p.IsQueryChargeBound points Q)
    (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × DB)) :
    exitMass inside setup S p .projection c h ρ + releaseRun inside setup S p .weight c h ρ ≤
      potential (projectedPotential D setup h) ρ.matrix +
        projectionRate * (Q * ENNReal.ofReal ρ.matrix.trace.re) +
        releaseRun inside setup S p .charge c h ρ := by
  classical
  induction p using QuantumComp.inductionOn generalizing Q c h with
  | pure A y =>
    change (0 : ℝ≥0∞) + 0 ≤ _
    rw [zero_add]
    exact zero_le
  | primBind A o next ih =>
    rw [isQueryChargeBound_primBind_iff] at work
    let op := (LocalSig.Interp.instruments o.val).frame DB
    have b := tsum_le_tsum fun z => ih z (work z) c h (op.post ρ z)
    simp only [tsum_add, ENNReal.tsum_mul_left, DSubInstrument.matrix_post] at b
    have tr := tsum_ofReal_trace_post_le op ρ
    simp only [DSubInstrument.matrix_post] at tr
    change (0 + ∑' z, exitMass inside setup S (next z) .projection c h (op.post ρ z)) +
      (∑' z, releaseRun inside setup S (next z) .weight c h (op.post ρ z)) ≤ _
    rw [zero_add]
    exact b.trans (add_le_add (add_le_add
      (tsum_potential_frame_le _ (LocalSig.Interp.instruments o.val) ρ.posSemidef)
      (mul_le_mul_right (mul_le_mul_right tr _) _)) le_rfl)
  | queryBind A i E e next ih =>
    rw [isQueryChargeBound_queryBind_iff] at work
    cases i with
    | inl k =>
      have hk : k ≤ Q := work.1
      let input := ((SubInstrument.relabel e).frame DB).post ρ ()
      let post := overlayPost inside setup h k E input
      let loss := potential (1 - goodProjector (projectedTargets D setup h)) input.matrix
      have b := ih () (work.2 ()) c h post
      have step := projected_overlay_step inside setup h k E input
      have tr : ENNReal.ofReal post.matrix.trace.re ≤ ENNReal.ofReal input.matrix.trace.re :=
        ENNReal.ofReal_le_ofReal (overlayPost_trace_le inside setup h k E input)
      have before : ENNReal.ofReal input.matrix.trace.re ≤ ENNReal.ofReal ρ.matrix.trace.re :=
        ENNReal.ofReal_le_ofReal (DSubInstrument.trace_re_branch_apply_le
          ((SubInstrument.relabel e).frame DB) () ρ.posSemidef)
      have pot : potential (projectedPotential D setup h) input.matrix ≤
          potential (projectedPotential D setup h) ρ.matrix := by
        simpa only [input, tsum_fintype, Finset.univ_unique, Finset.sum_singleton,
          DSubInstrument.matrix_post] using tsum_potential_frame_le (projectedPotential D setup h)
            (SubInstrument.relabel e) ρ.posSemidef
      change (loss + exitMass inside setup S (next ()) .projection c h post) +
          releaseRun inside setup S (next ()) .weight c h post ≤ _
      rw [add_assoc]
      refine (add_le_add le_rfl b).trans ?_
      rw [← add_assoc, ← add_assoc]
      refine add_le_add ((add_le_add step (mul_le_mul_right
        (mul_le_mul_right tr _) _)).trans ?_) le_rfl
      change _ + (projectionRate * ((Q - k : ℕ) * _)) ≤ _
      have sum : (k : ℝ≥0∞) + (Q - k : ℕ) = Q := by exact_mod_cast Nat.add_sub_of_le hk
      erw [add_assoc, ← mul_add, ← add_mul, sum]
      exact add_le_add pot (mul_le_mul_right (mul_le_mul_right before _) _)
    | inr m =>
      let post := fun c' (z : SigningResult) => deferredPortPost inside setup (.inr m) E e c' h ρ z
      let hist := fun z => referenceLedger Addr (.inr m) z h
      let loss := fun c' z => exitMass inside setup S (next z.2) .projection c' (hist z) (post c' z)
      let rem := fun kind c' z => releaseRun inside setup S (next z.2) kind c' (hist z) (post c' z)
      let w := fun c' : NonceCache => releaseWeight D Addr setup c'.installed h (.inr m)
        (signingInput E e ρ)
      let a := fun c' : NonceCache => releaseCharge D Addr setup c'.installed h (.inr m)
        (signingInput E e ρ)
      let init := potential (projectedPotential D setup h) ρ.matrix +
        projectionRate * (Q * ENNReal.ofReal ρ.matrix.trace.re)
      change (withSigningNonce S c m.frame fun c' => ∑' z, loss c' z) +
        (withSigningNonce S c m.frame fun c' => w c' + ∑' z, rem .weight c' z) ≤
        init + (withSigningNonce S c m.frame fun c' => a c' + ∑' z, rem .charge c' z)
      rw [← withSigningNonce_const S c m.frame init, ← withSigningNonce_add,
        ← withSigningNonce_add]
      refine withSigningNonce_mono _ _ _ fun c' => ?_
      have b := tsum_le_tsum fun z : SigningResult =>
        ih z.2 (work.2 z.2) c' (hist z) (post c' z)
      simp only [tsum_add, ENNReal.tsum_mul_left] at b
      rw [add_left_comm]
      refine (add_le_add le_rfl b).trans ?_
      rw [← add_assoc, ← add_assoc]
      have step := projected_sign_step inside setup sep m E e c' h ρ
      have tr := sign_trace inside setup m E e c' h ρ
      change _ + (projectionRate * ((Q : ℝ≥0∞) * _)) + _ ≤ _
      refine (add_le_add (add_le_add step (mul_le_mul_right (mul_le_mul_right tr.le _) _))
        le_rfl).trans_eq ?_
      unfold init a rem
      ac_rfl

/-- Signing release statistic at the public program's initial state. -/
@[expose]
noncomputable def releases (p : Program B A) (initial : SubState A) (kind : Release) : ℝ≥0∞ :=
  releaseRun (Wire.inside setup.pk p) setup (frames p) p kind (fun _ => none) []
    (initial.prod (SubState.basis Database.empty))

/-- A point cap pays for the direct steps even with adaptive batch widths,
trace-decreasing local operations and classical signing. -/
theorem exits_projection_le (sep : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (p : Program B A) (initial : SubState A) {Q : ℕ} (work : p.IsQueryChargeBound points Q) :
    exits setup p initial .projection + releases setup p initial .weight ≤
      projectionRate * Q + releases setup p initial .charge := by
  let D := domain setup.pk p
  let start := initial.prod (SubState.basis (Database.empty : Database D DigestBits))
  have b := projection_amortized (Wire.inside setup.pk p) setup (frames p) sep p work
    (fun _ => none) [] start
  rw [show potential (projectedPotential D setup []) start.matrix = 0 from
    potential_projectedPotential_kronecker_single_empty D setup [] initial.matrix, zero_add] at b
  exact b.trans (add_le_add (mul_le_mul_right
    (mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr start.trace_re_le_one)) _) le_rfl)

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
