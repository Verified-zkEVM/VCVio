/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.TargetLeaf
import all HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ProjectionAverage
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.RunBudget

/-!
# Structural target charges through adaptive parallel histories

A fixed public root determines the program and the finite table type.
The ledger determines which cells may be redrawn at a continuation.
The projection budget pays for the complementary weight at termination.
-/

public section
open Quantum IPFunctor
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumRuntime QuantumComp SLHDSA.SHAKE128s.CanonicalGraph ForsCoverage

variable {B : ℕ} {D : Finset Bytes} {A : QReg}
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
    (prf seed : Digest) (padding : Padding)
local notation "DB" => Database D DigestBits
local notation "Addr" => QuantumGame.Address B
local notation "env" => (fun x : Cells => Setup.mk prf seed (x, padding))

private noncomputable def reserve (setup : Setup) (h : List HashOutput) (Q : ℕ)
    (ρ : SubState (A × DB)) : ℝ≥0∞ :=
  2 * (budget setup h Q ρ + 3824 / 2 ^ 128 * ENNReal.ofReal ρ.matrix.trace.re)

/-- The incoming projection budget and the unused direct work pay for all
first reads in the terminal verifier on a separated public fibre. -/
theorem sum_projectedTarget_le (cover : canonicalDomain ⊆ D) (s : Finset Cells)
    (sep : ∀ x ∈ s, ¬ HashSeparation.Possible (seed, (env x).pk.root))
    (stable : ∀ h x i v, ¬ available (env x) h i → (Function.update x i v ∈ s ↔ x ∈ s))
    (S : Finset Bytes) (p : Program B A) {Q : ℕ} (work : p.IsQueryChargeBound points Q)
    (c : NonceCache) (h : List HashOutput) (log : Game.SigningLog)
    (ρ : Cells → SubState (A × DB))
    (total : ∀ x, CompressedTotalTable (ρ x).matrix)
    (same : ∀ x i v, ¬ available (env x) h i → ρ (Function.update x i v) = ρ x) :
    ∑ x ∈ s, graphRun inside (env x) S .projected (projectedTarget (env x) D)
        p c h log (ρ x).matrix ≤
      ∑ x ∈ s, 2 * ((potential (projectedPotential D (env x) h) (ρ x).matrix +
        projectionRate * (Q * ENNReal.ofReal (ρ x).matrix.trace.re)) +
        3824 / 2 ^ 128 * ENNReal.ofReal (ρ x).matrix.trace.re) := by
  change _ ≤ ∑ x ∈ s, reserve (env x) h Q (ρ x)
  induction p using QuantumComp.inductionOn generalizing Q c h log with
  | pure A y =>
    exact Finset.sum_le_sum fun x _ => (projectedTarget_le cover (env x) y c h log (ρ x)).trans
      (mul_le_mul_right (add_le_add le_self_add le_rfl) _)
  | primBind A o next ih =>
    rw [isQueryChargeBound_primBind_iff] at work
    let op := (LocalSig.Interp.instruments o.val).frame DB
    let post := fun x z => op.post (ρ x) z
    change ∑ x ∈ s, ∑' z, graphRun inside (env x) S .projected (projectedTarget (env x) D)
      (next z) c h log (post x z).matrix ≤ _
    rw [swap]
    refine (tsum_le_tsum fun z => ih z (work z) c h log (fun x => post x z)
      (fun x => total_frame _ _ (total x) z)
      (fun x i v hi => by unfold post; rw [same x i v hi])).trans ?_
    rw [← swap]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [reserve, budget, post, tsum_add, ENNReal.tsum_mul_left]
    have tr := tsum_ofReal_trace_post_le op (ρ x)
    exact mul_le_mul_right (add_le_add
      (add_le_add (tsum_potential_frame_le _ (LocalSig.Interp.instruments o.val)
        (ρ x).posSemidef) (mul_le_mul_right (mul_le_mul_right tr _) _))
      (mul_le_mul_right tr _)) _
  | queryBind A i E e next ih =>
    rw [isQueryChargeBound_queryBind_iff] at work
    cases i with
    | inl k =>
      let input := fun x => ((SubInstrument.relabel e).frame DB).post (ρ x) ()
      let post := fun x => overlayPost inside (env x) h k E (input x)
      have b := ih () (work.2 ()) c h log post
        (fun x => total_overlay inside (env x) h k E (input x)
          (total_frame (SubInstrument.relabel e) (ρ x) (total x) ()))
        (fun x i v hi => by
          unfold post input
          rw [same x i v hi]
          exact overlayPost_redraw inside (env x) h k E _ i v hi)
      refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (b.trans ?_)
      · intro x _
        unfold post
        erw [overlayPost_eq_conj inside (env x) h k E (input x)]
        rfl
      refine Finset.sum_le_sum fun x _ => ?_
      have step := batch_budget inside (env x) h (k := k) (Q := Q) work.1 E e (ρ x)
      have tr := (overlayPost_trace_le inside (env x) h k E (input x)).trans
        (DSubInstrument.trace_re_branch_apply_le ((SubInstrument.relabel e).frame DB) ()
          (ρ x).posSemidef)
      exact mul_le_mul_right (add_le_add (le_add_self.trans step)
        (mul_le_mul_right (ENNReal.ofReal_le_ofReal tr) _)) _
    | inr m =>
      let hist := fun z => referenceLedger Addr (.inr m) z h
      let post := fun c' x z => deferredPortPost inside (env x) (.inr m) E e c' h (ρ x) z
      let cost := fun x c' => ∑' z : SigningResult,
        graphRun inside (env x) S .projected (projectedTarget (env x) D) (next z.2) c' (hist z)
          (log ++ [⟨m, z.2⟩]) (post c' x z).matrix
      change ∑ x ∈ s, withSigningNonce S c m.frame (cost x) ≤ _
      rw [nonce_sum, ← withSigningNonce_const S c m.frame (∑ x ∈ s, reserve (env x) h Q (ρ x))]
      refine withSigningNonce_mono _ _ _ fun c' => ?_
      unfold cost
      rw [swap]
      refine (tsum_le_tsum fun z : SigningResult => ih z.2 (work.2 z.2) c' (hist z)
        (log ++ [⟨m, z.2⟩])
        (fun x => post c' x z) (fun x => total_sign inside (env x) m E e c' h (ρ x) (total x) z)
        (fun x i v hi => by
          unfold post
          rw [same x i v (fun ha => hi (referenceLedger_available Addr (env x) i (.inr m) z h ha))]
          exact signPost_redraw inside (env x) m E e c' h _ z i v hi)).trans ?_
      rw [← swap]
      simp only [reserve, budget, tsum_add, ENNReal.tsum_mul_left]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      simp only [Finset.sum_add_distrib]
      refine mul_le_mul_right (add_le_add (add_le_add
        (sum_projected_sign_le inside prf seed padding s sep m E e c' h ρ
          total (stable h) same) ?_) ?_) _
      · exact Finset.sum_le_sum fun x _ => mul_le_mul_right (mul_le_mul_right
          (sign_trace inside (env x) m E e c' h (ρ x)).le _) _
      · exact Finset.sum_le_sum fun x _ => mul_le_mul_right
          (sign_trace inside (env x) m E e c' h (ρ x)).le _

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
