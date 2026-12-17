/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.TerminalRun
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.RunBudget

/-!
# Work and depth in a terminal graph comparison

A hybrid at a direct call keeps the canonical continuation and changes
its input. All further error charges are then evaluated on the projected
state. The depth multiplier counts direct calls on each path, including
empty batches. A signing operation consumes no direct round.
-/

public section
open Quantum IPFunctor
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumRuntime QuantumComp ForsCoverage

variable {B : ℕ} {D : Finset Bytes} {A : QReg}
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D) (setup : Setup)
    (S : Finset Bytes) (test : Terminal D)
    (valid : ∀ U y c h log, RootComparison (test U y c h log))
local notation "DB" => Database D DigestBits
local notation "Addr" => QuantumGame.Address B

private theorem root_step {p u v a b : ℝ≥0∞} {d : ℕ} (hd : 1 ≤ d)
    (step : p ^ (2⁻¹ : ℝ) ≤ u ^ (2⁻¹ : ℝ) + a ^ (2⁻¹ : ℝ))
    (tail : u ^ (2⁻¹ : ℝ) ≤ v ^ (2⁻¹ : ℝ) + ((↑(d - 1 : ℕ) : ℝ≥0∞) * b) ^ (2⁻¹ : ℝ)) :
    p ^ (2⁻¹ : ℝ) ≤ v ^ (2⁻¹ : ℝ) + (d * (a + b)) ^ (2⁻¹ : ℝ) := by
  refine (step.trans (add_le_add tail le_rfl)).trans ?_
  rw [add_assoc]
  have eq : (↑(d - 1 : ℕ) : ℝ≥0∞) + 1 = d := by exact_mod_cast Nat.sub_add_cancel hd
  exact add_le_add le_rfl ((root_step_le _ _ _).trans_eq (by rw [eq]))

include valid in
/-- A comparison of the terminal masses for an arbitrary common test at a
fixed setup. Its squared charge is depth times the reference error sum. -/
theorem graphRun_root_le (p : Program B A) {d : ℕ} (depth : p.IsQueryChargeBound rounds d)
    (c : NonceCache) (h : List HashOutput) (log : Game.SigningLog)
    (ρ : SubState (A × DB)) :
    graphRun inside setup S .canonical test p c h log ρ.matrix ^ (2⁻¹ : ℝ) ≤
      graphRun inside setup S .projected test p c h log ρ.matrix ^ (2⁻¹ : ℝ) +
        (d * errorRun inside setup S p c h ρ) ^ (2⁻¹ : ℝ) := by
  induction p using QuantumComp.inductionOn generalizing d c h log with
  | pure A y => exact le_self_add
  | primBind A o next ih =>
    rw [isQueryChargeBound_primBind_iff] at depth
    let op := (LocalSig.Interp.instruments o.val).frame DB
    have b := rpow_inv_two_tsum_le_of_le_add fun z =>
      ih z (depth z) c h log (op.post ρ z)
    rw [ENNReal.tsum_mul_left] at b
    exact b
  | queryBind A i E e next ih =>
    rw [isQueryChargeBound_queryBind_iff] at depth
    cases i with
    | inl k =>
      let input := ((SubInstrument.relabel e).frame DB).post ρ ()
      let post := overlayPost inside setup h k E input
      have b := RootComparison.apply
        (graphRun_comparison inside setup S test valid (next ()) c h log)
        input.posSemidef (fullOp inside setup k E) (projectedOp inside setup h k E)
      have tail := ih () (depth.2 ()) c h log post
      unfold post at tail
      erw [overlayPost_eq_conj inside setup h k E input] at tail
      exact root_step (d := d) depth.1 b tail
    | inr m =>
      let hist := fun z => referenceLedger Addr (.inr m) z h
      let post := fun c' z => deferredPortPost inside setup (.inr m) E e c' h ρ z
      have b := nonce_root_le S c m.frame fun c' =>
        rpow_inv_two_tsum_le_of_le_add fun z : SigningResult =>
          ih z.2 (depth.2 z.2) c' (hist z) (log ++ [⟨m, z.2⟩]) (post c' z)
      simp only [ENNReal.tsum_mul_left, withSigningNonce_mul_left] at b
      exact b

/-- With no direct rounds the two executions agree on every terminal observable,
regardless of the number of local operations or signing calls. -/
theorem graphRun_eq_of_no_rounds (p : Program B A) (depth : p.IsQueryChargeBound rounds 0)
    (c : NonceCache) (h : List HashOutput) (log : Game.SigningLog)
    (ρ : Matrix (A × DB) (A × DB) ℂ) :
    graphRun inside setup S .canonical test p c h log ρ =
      graphRun inside setup S .projected test p c h log ρ := by
  induction p using QuantumComp.inductionOn generalizing c h log with
  | pure => rfl
  | primBind A o next ih =>
    rw [isQueryChargeBound_primBind_iff] at depth
    let op := (LocalSig.Interp.instruments o.val).frame DB
    exact tsum_congr fun z => ih z (depth z) c h log (op.branch z ρ)
  | queryBind A i E e next ih =>
    rw [isQueryChargeBound_queryBind_iff] at depth
    cases i with
    | inl k => exact (Nat.not_succ_le_zero 0 depth.1).elim
    | inr m =>
      have b (c' : NonceCache) := tsum_congr (L := SummationFilter.unconditional _)
        fun z : SigningResult =>
          ih z.2 (depth.2 z.2) c' (referenceLedger Addr (.inr m) z h) (log ++ [⟨m, z.2⟩])
            (((compressedRuntime D DigestBits).run₂ .instruments
              (coveragePort D inside setup c'.installed (.inr m) E e h)).branch z ρ)
      exact congrArg (withSigningNonce S c m.frame) (funext b)

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
