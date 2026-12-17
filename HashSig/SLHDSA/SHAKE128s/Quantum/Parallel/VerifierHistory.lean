/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.VerifierLeaf
import all HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ProjectionAverage
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.RunBudget

/-!
# Verifier charges through adaptive parallel histories

A fixed public root determines the program and the finite table type.
The ledger determines which cells may be redrawn at a continuation.
The terminal allowance contracts with the trace independently of the
number of classical replies and coherent batches.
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

/-- The verifier charge is paid once on a family stable under redraw of hidden labels. -/
theorem sum_uncovered_le (s : Finset Cells)
    (stable : ∀ h x i v, ¬ available (env x) h i → (Function.update x i v ∈ s ↔ x ∈ s))
    (S : Finset Bytes) (p : Program B A)
    (c : NonceCache) (h : List HashOutput) (log : Game.SigningLog)
    (ρ : Cells → SubState (A × DB))
    (same : ∀ x i v, ¬ available (env x) h i → ρ (Function.update x i v) = ρ x) :
    ∑ x ∈ s, graphRun inside (env x) S .projected (uncoveredTest (env x) D)
        p c h log (ρ x).matrix ≤
      ∑ x ∈ s, (graphRun inside (env x) S .projected (projectedTarget (env x) D)
        p c h log (ρ x).matrix + verifierRate (env x) * ENNReal.ofReal (ρ x).matrix.trace.re) := by
  induction p using QuantumComp.inductionOn generalizing c h log with
  | pure A y => exact sum_uncovered_leaf_le prf seed padding s h (stable h) y c log ρ same
  | primBind A o next ih =>
    let op := (LocalSig.Interp.instruments o.val).frame DB
    let post := fun x z => op.post (ρ x) z
    let cost := fun (t : Setup → ∀ D, Terminal D) x => ∑' z,
      graphRun inside (env x) S .projected (t (env x) D) (next z) c h log (post x z).matrix
    change ∑ x ∈ s, cost uncoveredTest x ≤ ∑ x ∈ s, (cost projectedTarget x +
      verifierRate (env x) * ENNReal.ofReal (ρ x).matrix.trace.re)
    unfold cost
    rw [swap]
    refine (tsum_le_tsum fun z => ih z c h log (fun x => post x z)
      (fun x i v hi => by unfold post; rw [same x i v hi])).trans ?_
    rw [← swap]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [tsum_add, ENNReal.tsum_mul_left]
    exact add_le_add le_rfl (mul_le_mul_right (tsum_ofReal_trace_post_le op (ρ x)) _)
  | queryBind A i E e next ih =>
    cases i with
    | inl k =>
      let input := fun x => ((SubInstrument.relabel e).frame DB).post (ρ x) ()
      let post := fun x => overlayPost inside (env x) h k E (input x)
      have b := ih () c h log post (fun x i v hi => by
        unfold post input
        rw [same x i v hi]
        exact overlayPost_redraw inside (env x) h k E _ i v hi)
      refine le_trans (le_of_eq (Finset.sum_congr rfl ?_))
        (b.trans (Finset.sum_le_sum fun x _ => add_le_add ?_ ?_))
      · intro x _
        unfold post
        erw [overlayPost_eq_conj inside (env x) h k E (input x)]
        rfl
      · unfold post
        erw [overlayPost_eq_conj inside (env x) h k E (input x)]
        exact le_rfl
      · exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
          ((overlayPost_trace_le inside (env x) h k E (input x)).trans
            (DSubInstrument.trace_re_branch_apply_le ((SubInstrument.relabel e).frame DB) ()
              (ρ x).posSemidef))) _
    | inr m =>
      let hist := fun z => referenceLedger Addr (.inr m) z h
      let post := fun c' x z => deferredPortPost inside (env x) (.inr m) E e c' h (ρ x) z
      let cost := fun (t : Setup → ∀ D, Terminal D) x c' => ∑' z : SigningResult,
        graphRun inside (env x) S .projected (t (env x) D) (next z.2) c' (hist z)
          (log ++ [⟨m, z.2⟩]) (post c' x z).matrix
      change ∑ x ∈ s, withSigningNonce S c m.frame (cost uncoveredTest x) ≤
        ∑ x ∈ s, (withSigningNonce S c m.frame (cost projectedTarget x) +
          verifierRate (env x) * ENNReal.ofReal (ρ x).matrix.trace.re)
      rw [Finset.sum_add_distrib, nonce_sum, nonce_sum,
        ← withSigningNonce_const S c m.frame
          (∑ x ∈ s, verifierRate (env x) * ENNReal.ofReal (ρ x).matrix.trace.re),
        ← withSigningNonce_add]
      refine withSigningNonce_mono _ _ _ fun c' => ?_
      unfold cost
      rw [swap]
      refine (tsum_le_tsum fun z : SigningResult =>
        ih z.2 c' (hist z) (log ++ [⟨m, z.2⟩]) (fun x => post c' x z)
          (fun x i v hi => by
            unfold post
            rw [same x i v (fun ha => hi
              (referenceLedger_available Addr (env x) i (.inr m) z h ha))]
            exact signPost_redraw inside (env x) m E e c' h _ z i v hi)).trans ?_
      rw [← swap, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [tsum_add, ENNReal.tsum_mul_left]
      exact add_le_add le_rfl (mul_le_mul_right (sign_trace inside (env x) m E e c' h (ρ x)).le _)

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
