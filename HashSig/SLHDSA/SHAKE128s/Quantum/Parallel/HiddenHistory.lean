/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.HiddenBatch
import all HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ProjectionAverage

/-!
# Adaptive hidden-row weight

Every direct batch contributes its incoming weight on the union of hidden
matches. Local operations and deferred signing only transport the remaining
point allowance. No public-key separation condition is needed.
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

open Classical in
/-- Total incoming hidden-match weight along the projected execution. -/
@[expose] noncomputable def hiddenRun (setup : Setup) (S : Finset Bytes) (p : Program B A) :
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
          rowWeight (hiddenBatch (B := B) (k := k) (E := E) setup h) input.matrix +
            next (.up ()) c h (overlayPost inside setup h k E input)
      | .query (.inr m) E e => fun c h ρ =>
          withSigningNonce S c m.frame fun c' => ∑' z : SigningResult,
            next (.up z.2) c' (referenceLedger Addr (.inr m) z h)
              (deferredPortPost inside setup (.inr m) E e c' h ρ z)) p

variable (prf seed : Digest) (padding : Padding)
local notation "env" => (fun x : Cells => Setup.mk prf seed (x, padding))

private noncomputable def allowance (Q : ℕ) (ρ : SubState (A × DB)) : ℝ≥0∞ :=
  1 / 2 ^ 128 * (Q * ENNReal.ofReal ρ.matrix.trace.re)

open Classical in
/-- The total projected weight of batches containing hidden matches
averages to at most the point budget times the inverse digest space. -/
theorem sum_hiddenRun_le (s : Finset Cells)
    (stable : ∀ h x i v, ¬ available (env x) h i → (Function.update x i v ∈ s ↔ x ∈ s))
    (S : Finset Bytes) (p : Program B A) {Q : ℕ} (work : p.IsQueryChargeBound points Q)
    (c : NonceCache) (h : List HashOutput) (ρ : Cells → SubState (A × DB))
    (total : ∀ x, CompressedTotalTable (ρ x).matrix)
    (same : ∀ x i v, ¬ available (env x) h i → ρ (Function.update x i v) = ρ x) :
    ∑ x ∈ s, hiddenRun inside (env x) S p c h (ρ x) ≤
      ∑ x ∈ s, (1 / 2 ^ 128 * (Q * ENNReal.ofReal (ρ x).matrix.trace.re)) := by
  change _ ≤ ∑ x ∈ s, allowance (A := A) Q (ρ x)
  induction p using QuantumComp.inductionOn generalizing Q c h with
  | pure A y => exact Finset.sum_le_sum fun _ _ => zero_le
  | primBind A o next ih =>
    rw [isQueryChargeBound_primBind_iff] at work
    let op := (LocalSig.Interp.instruments o.val).frame DB
    let post := fun x z => op.post (ρ x) z
    change ∑ x ∈ s, (∑' z, hiddenRun inside (env x) S (next z) c h (post x z)) ≤ _
    rw [swap]
    refine (tsum_le_tsum fun z => ih z (work z) c h (fun x => post x z)
      (fun x => total_frame _ _ (total x) z)
      (fun x i v hi => by unfold post; rw [same x i v hi])).trans ?_
    rw [← swap]
    refine Finset.sum_le_sum fun x _ => ?_
    unfold allowance post
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    exact mul_le_mul_right (mul_le_mul_right (tsum_ofReal_trace_post_le op (ρ x)) _) _
  | queryBind A i E e next ih =>
    rw [isQueryChargeBound_queryBind_iff] at work
    cases i with
    | inl k =>
      let input := fun x => ((SubInstrument.relabel e).frame DB).post (ρ x) ()
      let post := fun x => overlayPost inside (env x) h k E (input x)
      let loss := fun x =>
        rowWeight (hiddenBatch (B := B) (k := k) (E := E) (env x) h) (input x).matrix
      have b := ih () (work.2 ()) c h post
        (fun x => total_overlay inside (env x) h k E (input x)
          (total_frame (SubInstrument.relabel e) (ρ x) (total x) ()))
        (fun x i v hi => by
          unfold post input
          rw [same x i v hi]
          exact overlayPost_redraw inside (env x) h k E _ i v hi)
      change ∑ x ∈ s, (loss x + hiddenRun inside (env x) S (next ()) c h (post x)) ≤ _
      rw [Finset.sum_add_distrib]
      have hb := sum_hiddenBatch_le (E := E) prf seed padding s h (stable h) input
        (fun x i v hi => by unfold input; rw [same x i v hi])
      refine (add_le_add hb b).trans ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have tr : ENNReal.ofReal (post x).matrix.trace.re ≤
          ENNReal.ofReal (input x).matrix.trace.re :=
        ENNReal.ofReal_le_ofReal (overlayPost_trace_le inside (env x) h k E (input x))
      have before : ENNReal.ofReal (input x).matrix.trace.re ≤
          ENNReal.ofReal (ρ x).matrix.trace.re :=
        ENNReal.ofReal_le_ofReal (DSubInstrument.trace_re_branch_apply_le
          ((SubInstrument.relabel e).frame DB) () (ρ x).posSemidef)
      unfold allowance
      refine (add_le_add le_rfl (mul_le_mul_right (mul_le_mul_right tr _) _)).trans ?_
      have hk : k ≤ Q := work.1
      have sum : (k : ℝ≥0∞) + (Q - k : ℕ) = Q := by exact_mod_cast Nat.add_sub_of_le hk
      erw [← mul_add, ← add_mul, sum]
      exact mul_le_mul_right (mul_le_mul_right before _) _
    | inr m =>
      let hist := fun z => referenceLedger Addr (.inr m) z h
      let post := fun c' x z => deferredPortPost inside (env x) (.inr m) E e c' h (ρ x) z
      let cost := fun x c' => ∑' z : SigningResult, hiddenRun inside (env x) S (next z.2)
        c' (hist z) (post c' x z)
      change ∑ x ∈ s, withSigningNonce S c m.frame (cost x) ≤ _
      rw [nonce_sum, ← withSigningNonce_const S c m.frame (∑ x ∈ s, allowance (A := A) Q (ρ x))]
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
      simp only [allowance, ENNReal.tsum_mul_left]
      refine Finset.sum_le_sum fun x _ => ?_
      exact (congrArg (fun t => 1 / 2 ^ 128 * ((Q : ℝ≥0∞) * t))
        (sign_trace inside (env x) m E e c' h (ρ x))).le

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
