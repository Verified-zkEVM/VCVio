/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Serial.Survival
public import VCVio.Quantum.Foundations.FinCompletion
import all HashSig.SLHDSA.SHAKE128s.Quantum.Game
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Adversary

/-!
# Curved comparison for arbitrary local instruments

A missing outcome ends the program with a fixed candidate. All original branches
retain their substates, logs and budgets. Since observations are nonnegative,
the extra terminal branches can only increase the observation. This transfers
the comparison to an arbitrary strategy using the projected quantities of its
explicit lossless completion. The initial substate stays unchanged.
-/

public section

open Quantum OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace SLHDSA.SHAKE128s.QuantumGame

variable {B : ℕ} {E : Type} [Fintype E] {PK SK : Type}

/-- Complete each local instrument. Index zero terminates without another
adversary query or signature request. -/
@[expose] noncomputable def Program.complete : Program B E → Program B E
  | .finish g => .finish g
  | .block p h k => .block p h fun i => (k i).complete
  | .hash k => .hash k.complete
  | .act op k => .act op.completeFin (Fin.cases (.finish ⟨⟨[], []⟩, []⟩)
      fun i => (k i).complete)

/-- Completion preserves both pathwise caps, including when an instrument
had no original outcomes. -/
theorem Program.Within.complete {p : Program B E} {q s : ℕ} (h : p.Within q s) :
    p.complete.Within q s := by
  induction p generalizing q s with
  | finish => trivial
  | block calls fits k ih =>
    obtain ⟨u, hu, v, hv, hc, hd, hk⟩ := h
    exact ⟨u, hu, v, hv, hc, hd, fun i => ih i (hk i)⟩
  | hash k ih => exact ⟨h.1, ih h.2⟩
  | act op k ih =>
    intro i
    cases i using Fin.cases with
    | zero => trivial
    | succ i => exact ih i (h i)

private theorem observe_mono {α : Type} (c : Cache)
    (p : OracleComp (Game.World FIPS205.Answer) α) {f g : α → Cache → ℝ≥0∞}
    (h : ∀ x d, f x d ≤ g x d) : observe c p f ≤ observe c p g := by
  unfold observe
  exact tsum_le_tsum fun z => mul_le_mul le_rfl (h z.1 z.2) bot_le bot_le

/-- Completion dominates every nonnegative observation at every intermediate
state of the byte game. No assumption about verification of the extra candidate
is needed. -/
theorem Program.eval_le_complete [DecidableEq E]
    (scheme : Game.ExternalScheme FIPS205.Answer PK SK) (keys : SK × PK) (kg : ℕ)
    (f : Result → ℝ≥0∞) (p : Program B E) (c : Cache) (log : Game.SigningLog)
    (q : Game.Counts) (t : ℕ) (ρ : SubState (Workspace B E)) :
    p.eval scheme keys kg f c log q t ρ ≤ p.complete.eval scheme keys kg f c log q t ρ := by
  induction p generalizing c log q t ρ with
  | finish => exact le_rfl
  | block calls fits k ih =>
    rw [complete, eval, eval]
    exact observe_mono _ _ fun z d => ih z.1.1.1 d _ _ _ ρ
  | hash k ih =>
    rw [complete, eval, eval]
    exact observe_mono _ _ fun _ d => ih d _ _ _ _
  | act op k ih =>
    rw [complete, eval, eval, Fin.sum_univ_succ]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) le_add_self
    rw [SubInstrument.completeFin_post_succ]
    exact ih i c log q t _

/-- Preserve the initial state and complete the program chosen at each key. -/
@[expose] noncomputable def Adversary.complete (a : Adversary B E PK) : Adversary B E PK :=
  ⟨a.initial, fun pk => (a.main pk).complete⟩

/-- Completing the local instruments dominates the original forgery advantage. -/
theorem advantage_le_complete [DecidableEq E] (a : Adversary B E (PublicKeyCore FIPS205.core)) :
    advantage a ≤ advantage a.complete := by
  unfold advantage experiment
  exact observe_mono _ _ fun z _ => Program.eval_le_complete _ _ _ _ (a.main z.1.2) _ _ _ _ _

end SLHDSA.SHAKE128s.QuantumGame

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumGame
open SLHDSA.SHAKE128s.CanonicalGraph (Padding)

variable {B : ℕ} {E : QReg}

private theorem block_lossless (E : QReg) {α : Type}
    (p : OracleComp (Game.World FIPS205.Answer + Game.SigningSpec) α)
    (fits : Fits B p) (log : Game.SigningLog) :
    (block E p fits log).Lossless LocalSig.Interp.instruments := by
  induction p using OracleComp.inductionOn generalizing log with
  | pure a => exact QuantumComp₂.lossless_pure _
  | query_bind t k ih =>
    rcases t with (n | raw) | msg
    · rw [block, OracleComp.construct_query_bind]
      exact QuantumComp₂.lossless_bind (QComp.lossless_coinImpl n) fun y => ih y _ _
    · rw [block, OracleComp.construct_query_bind]
      exact QuantumComp₂.lossless_bind (QComp.lossless_callBasis _ _ _ _) fun y => ih y _ _
    · rw [block, OracleComp.construct_query_bind]
      exact QuantumComp₂.lossless_bind (QComp.lossless_callBasis _ _ _ _) fun y => ih y _ _

/-- The wire compiler is lossless after completion, including on continuations
of classical blocks and coherent reads. -/
theorem wireProgram_complete_lossless (p : Program B E) (log : Game.SigningLog) :
    (wireProgram p.complete log).Lossless LocalSig.Interp.instruments := by
  induction p generalizing log with
  | finish => exact QuantumComp₂.lossless_pure _
  | block p h k ih =>
    rw [Program.complete, wireProgram]
    exact QuantumComp₂.lossless_bind (block_lossless E p h log) fun z => ih z.1 z.2
  | hash k ih =>
    rw [Program.complete, wireProgram]
    exact QuantumComp₂.lossless_bind (QuantumComp₂.lossless_query _ _ _) fun _ =>
      QuantumComp₂.lossless_bind (QComp.lossless_act (SubInstrument.lossless_relabel _))
        fun _ => ih log
  | act op k ih =>
    rw [Program.complete, wireProgram]
    refine QuantumComp₂.lossless_bind (QComp.lossless_act op.completeFin_lossless) ?_
    intro i
    cases i using Fin.cases with
    | zero => exact QuantumComp₂.lossless_pure _
    | succ i => exact ih i log

namespace Serial

/-- The serial curve for any adversary within the two caps. The quantities
inside the integral are evaluated on its explicit completion. -/
theorem advantage_le_mean_curve_complete (a : Adversary B E (PublicKeyCore FIPS205.core))
    {q s : ℕ} (cap : ∀ pk, (a.main pk).Within q s) :
    let : MeasurableSpace Digest := ⊤
    let : MeasurableSpace Padding := ⊤
    advantage a ≤ (∫⁻ seed, ∫⁻ pad, ENNReal.ofReal (curvedCost a.complete seed pad q)
      ∂𝒟[$ᵗ Padding] ∂𝒟[$ᵗ Digest]) +
      (1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) + 1 / ((2 ^ 165 : ℕ) : ℝ≥0∞)) := by
  exact (advantage_le_complete a).trans
    (advantage_le_mean_curve a.complete (fun pk => (cap pk).complete)
      (fun pk => wireProgram_complete_lossless (a.main (Bridge.pkMap pk)) []))

end Serial

end SLHDSA.SHAKE128s.CanonicalOverlay
