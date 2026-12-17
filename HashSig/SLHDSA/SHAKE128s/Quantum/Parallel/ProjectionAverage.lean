/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ProjectionRedraw

/-!
# Projection loss across adaptive signing histories

Each continuation is run on a family of total-table states, indexed by the
graph cells. On a fixed classical branch the state depends only on labels
available at that branch. The signing potential therefore contracts in sum,
including when the program chooses a new batch width after each reply.
-/

public section
open Quantum IPFunctor
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumRuntime QuantumComp SLHDSA.SHAKE128s.CanonicalGraph ForsCoverage

variable {B : ℕ} {D : Finset Bytes} {A : QReg}
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
local notation "DB" => Database D DigestBits
local notation "Addr" => QuantumGame.Address B

private noncomputable def budget (setup : Setup) (h : List HashOutput) (Q : ℕ)
    (ρ : SubState (A × DB)) :=
  potential (projectedPotential D setup h) ρ.matrix +
    projectionRate * (Q * ENNReal.ofReal ρ.matrix.trace.re)

open Classical in
private theorem batch_budget (setup : Setup) (h : List HashOutput) {k Q : ℕ} (hk : k ≤ Q)
    (E : QReg) (e : A ≃ (ports B).In (.inl k) × E) (ρ : SubState (A × DB)) :
    let input := ((SubInstrument.relabel e).frame DB).post ρ ()
    potential (1 - goodProjector (projectedTargets D setup h)) input.matrix +
      budget (A := QReg.of ((ports B).Out (.inl k) × E)) setup h (Q - k)
        (overlayPost inside setup h k E input) ≤ budget setup h Q ρ := by
  intro input
  let post := overlayPost inside setup h k E input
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
  unfold budget
  rw [← add_assoc]
  refine (add_le_add step (mul_le_mul_right (mul_le_mul_right tr _) _)).trans ?_
  have sum : (k : ℝ≥0∞) + (Q - k : ℕ) = Q := by exact_mod_cast Nat.add_sub_of_le hk
  erw [add_assoc, ← mul_add, ← add_mul, sum]
  exact add_le_add pot (mul_le_mul_right (mul_le_mul_right before _) _)

private theorem nonce_sum (S : Finset Bytes) (c : NonceCache) (frame : Option Bytes)
    (s : Finset Cells) (f : Cells → NonceCache → ℝ≥0∞) :
    ∑ x ∈ s, withSigningNonce S c frame (f x) =
      withSigningNonce S c frame (fun c' => ∑ x ∈ s, f x c') := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, withSigningNonce_const]
  | insert a s ha ih => simp only [Finset.sum_insert ha, withSigningNonce_add, ih]

private theorem swap {ι : Type} (s : Finset Cells) (f : Cells → ι → ℝ≥0∞) :
    ∑ x ∈ s, ∑' j, f x j = ∑' j, ∑ x ∈ s, f x j :=
  (Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable).symm

variable (prf seed : Digest) (padding : Padding)
local notation "env" => (fun x : Cells => Setup.mk prf seed (x, padding))

open Classical in
/-- A point budget controls the total projection deficit over a redraw-stable
family of histories, with no restriction on signing depth or nonce reuse. -/
theorem sum_exitMass_projection_le (s : Finset Cells)
    (sep : ∀ x ∈ s, ¬ HashSeparation.Possible (seed, (env x).pk.root))
    (stable : ∀ h x i v, ¬ available (env x) h i → (Function.update x i v ∈ s ↔ x ∈ s))
    (S : Finset Bytes) (p : Program B A) {Q : ℕ} (work : p.IsQueryChargeBound points Q)
    (c : NonceCache) (h : List HashOutput) (ρ : Cells → SubState (A × DB))
    (total : ∀ x, CompressedTotalTable (ρ x).matrix)
    (same : ∀ x i v, ¬ available (env x) h i → ρ (Function.update x i v) = ρ x) :
    ∑ x ∈ s, exitMass inside (env x) S p .projection c h (ρ x) ≤
      ∑ x ∈ s, (potential (projectedPotential D (env x) h) (ρ x).matrix +
        projectionRate * (Q * ENNReal.ofReal (ρ x).matrix.trace.re)) := by
  change _ ≤ ∑ x ∈ s, budget (env x) h Q (ρ x)
  induction p using QuantumComp.inductionOn generalizing Q c h with
  | pure A y => exact Finset.sum_le_sum fun _ _ => zero_le
  | primBind A o next ih =>
    rw [isQueryChargeBound_primBind_iff] at work
    let op := (LocalSig.Interp.instruments o.val).frame DB
    let post := fun x z => op.post (ρ x) z
    change ∑ x ∈ s, (0 + ∑' z, exitMass inside (env x) S (next z) .projection c h (post x z)) ≤ _
    simp only [zero_add]
    rw [swap]
    refine (tsum_le_tsum fun z => ih z (work z) c h (fun x => post x z)
      (fun x => total_frame _ _ (total x) z)
      (fun x i v hi => by unfold post; rw [same x i v hi])).trans ?_
    rw [← swap]
    refine Finset.sum_le_sum fun x _ => ?_
    unfold budget post
    rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    exact add_le_add (tsum_potential_frame_le _ (LocalSig.Interp.instruments o.val)
      (ρ x).posSemidef)
      (mul_le_mul_right (mul_le_mul_right (tsum_ofReal_trace_post_le op (ρ x)) _) _)
  | queryBind A i E e next ih =>
    rw [isQueryChargeBound_queryBind_iff] at work
    cases i with
    | inl k =>
      let input := fun x => ((SubInstrument.relabel e).frame DB).post (ρ x) ()
      let post := fun x => overlayPost inside (env x) h k E (input x)
      let loss := fun x => potential (1 - goodProjector (projectedTargets D (env x) h))
        (input x).matrix
      have b := ih () (work.2 ()) c h post
        (fun x => total_overlay inside (env x) h k E (input x)
          (total_frame (SubInstrument.relabel e) (ρ x) (total x) ()))
        (fun x i v hi => by
          unfold post input
          rw [same x i v hi]
          exact overlayPost_redraw inside (env x) h k E _ i v hi)
      change ∑ x ∈ s, (loss x + exitMass inside (env x) S (next ()) .projection c h (post x)) ≤ _
      rw [Finset.sum_add_distrib]
      refine (add_le_add le_rfl b).trans ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x _ =>
        batch_budget inside (env x) h (k := k) (Q := Q) work.1 E e (ρ x)
    | inr m =>
      let hist := fun z => referenceLedger Addr (.inr m) z h
      let post := fun c' x z => deferredPortPost inside (env x) (.inr m) E e c' h (ρ x) z
      let cost := fun x c' => ∑' z : SigningResult, exitMass inside (env x) S (next z.2)
        .projection c' (hist z) (post c' x z)
      change ∑ x ∈ s, withSigningNonce S c m.frame (cost x) ≤ _
      rw [nonce_sum, ← withSigningNonce_const S c m.frame (∑ x ∈ s, budget (env x) h Q (ρ x))]
      refine withSigningNonce_mono _ _ _ fun c' => ?_
      unfold cost
      rw [swap]
      refine (tsum_le_tsum fun z : SigningResult => ih z.2 (work.2 z.2) c' (hist z)
        (fun x => post c' x z) (fun x => total_sign inside (env x) m E e c' h (ρ x) (total x) z)
        (fun x i v hi => by
          unfold post
          rw [same x i v (fun ha => hi (referenceLedger_available Addr (env x) i (.inr m) z h ha))]
          exact signPost_redraw inside (env x) m E e c' h _ z i v hi)).trans ?_
      rw [← swap]
      simp only [budget, tsum_add, ENNReal.tsum_mul_left, Finset.sum_add_distrib]
      refine add_le_add (sum_projected_sign_le inside prf seed padding s sep m E e c' h ρ
        total (stable h) same) (Finset.sum_le_sum fun x _ => ?_)
      exact (congrArg (fun t => projectionRate * ((Q : ℝ≥0∞) * t))
        (sign_trace inside (env x) m E e c' h (ρ x))).le

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
