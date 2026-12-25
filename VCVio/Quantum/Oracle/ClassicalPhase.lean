/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.DomainEmbedding
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation

/-!
# Classical random-oracle phases inside a quantum program

Uniform coins and adaptive basis reads run beside a held quantum register. On any fixed
table the resulting branch map is the classical output probability times the identity.
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace Quantum.AdditiveOracle

variable {S X Y α : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

/-- Compile independent coins as local instruments and each classical hash as one basis call. -/
noncomputable def phase (address : S → X) (B : QReg)
    (p : OracleComp (unifSpec + (S →ₒ Y)) α) :
    QComp (qromSpec X Y) B B α :=
  p.toQuantumAt (QComp.coinImpl (qromSpec X Y) B +
    (⟨fun (x : S) => QComp.callBasis (spec := qromSpec X Y) () B (address x, 0) (fun o _ => o.2)⟩ :
      QueryImpl (S →ₒ Y) (QComp (qromSpec X Y) B B)))

/-- A fixed oracle reduces a classical phase to its coin instrument. -/
theorem run_phase (address : S → X) (H : X → Y) (B : QReg)
    (p : OracleComp (unifSpec + (S →ₒ Y)) α) :
    (additiveOracleRuntime H).run₂ .instruments (phase address B p) =
      (additiveOracleRuntime H).run₂ .instruments
        ((simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (H ∘ address))) p).toQuantumAt
          (QComp.coinImpl _ B)) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [phase]
  | query_bind t k ih =>
    rw [phase, toQuantumAt_query_bind, simulateQ_bind, simulateQ_spec_query,
      QuantumRuntime.run₂_bind]
    cases t with
    | inl n =>
      change _ = (additiveOracleRuntime H).run₂ .instruments
        ((liftM (unifSpec.query n) >>= _ : ProbComp α).toQuantumAt _)
      rw [toQuantumAt_query_bind, QuantumRuntime.run₂_bind]
      exact congrArg _ (funext ih)
    | inr x =>
      have read : (additiveOracleRuntime H).run₂ .instruments
          (QComp.callBasis (spec := qromSpec X Y) () B (address x, 0) fun p _ ↦ p.2) =
          SubInstrument.pure (H (address x)) := by
        refine DSubInstrument.ext (funext fun y ↦ ?_)
        rw [branch_read, SubInstrument.branch_pure, Pi.single_apply]
        simp only [eq_comm]
      exact (congrArg (SubInstrument.bind · _) read).trans
        ((SubInstrument.pure_bind _ _).trans (ih _))

/-- The full substate on each classical outcome is scaled by its fixed-table probability.
The held register may contain arbitrary private memory and need not be normalized. -/
theorem branch_phase (address : S → X) (H : X → Y) (B : QReg)
    (p : OracleComp (unifSpec + (S →ₒ Y)) α) (a : α) :
    ((additiveOracleRuntime H).run₂ .instruments (phase address B p)).branch a =
      ((Pr{let z ← (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (H ∘ address)))
        p)}[z = a]).toReal : ℂ) •
        LinearMap.id := by
  rw [run_phase, branch_run₂_toQuantumAt_coinImpl]

/-- A syntactic upper bound on hash queries transfers to the quantum port; coins cost zero. -/
theorem isQueryBound_phase (address : S → X) (B : QReg)
    (p : OracleComp (unifSpec + (S →ₒ Y)) α) {q : ℕ}
    (hp : IsQueryBoundP p (fun i => i.isRight) q) :
    (phase address B p).IsQueryBound fun _ => q := by
  induction p using OracleComp.inductionOn generalizing q with
  | pure a => simp [phase]
  | query_bind t k ih =>
    obtain ⟨hn, hk⟩ := (isQueryBoundP_query_bind_iff ..).mp hp
    rw [phase, toQuantumAt_query_bind]
    cases t with
    | inl n => exact (QComp.isQueryBound_act_bind_iff _ _ _).mpr fun y ↦ ih y (hk y)
    | inr x =>
      have hq : 0 < q := by simpa using hn
      exact (QuantumComp₂.isQueryBound_bind (QComp.isQueryBound_callBasis
        (spec := qromSpec X Y) (p := ()) (b := fun _ ↦ 1) Nat.one_pos B (address x, 0)
        fun o _ ↦ o.2) fun y ↦ ih y (hk y)).mono fun _ ↦ (Nat.add_sub_of_le hq).le

end Quantum.AdditiveOracle
