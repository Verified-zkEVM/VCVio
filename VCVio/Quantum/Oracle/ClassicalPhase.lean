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
    cases t with
    | inl n =>
      simp only [phase, toQuantumAt_query_bind, simulateQ_bind, simulateQ_spec_query,
        QuantumRuntime.run₂_bind] at *
      change _ = (additiveOracleRuntime H).run₂ .instruments
        ((liftM (unifSpec.query n) >>= _ : ProbComp α).toQuantumAt _)
      rw [toQuantumAt_query_bind, QuantumRuntime.run₂_bind]
      exact congrArg _ (funext ih)
    | inr x =>
      rw [phase, toQuantumAt_query_bind, QuantumRuntime.run₂_bind, simulateQ_bind,
        simulateQ_spec_query]
      change _ = (additiveOracleRuntime H).run₂ .instruments
        ((pure (H (address x)) >>= _ : ProbComp α).toQuantumAt _)
      rw [pure_bind, ← ih]
      have read : (additiveOracleRuntime H).run₂ .instruments
          (QComp.callBasis (spec := qromSpec X Y) () B (address x, 0) (fun p _ => p.2)) =
          SubInstrument.pure (H (address x)) := by
        apply DSubInstrument.ext
        funext y
        rw [branch_read]
        split_ifs with h
        · subst y; exact (SubInstrument.branch_pure_self _).symm
        · exact (SubInstrument.branch_pure_of_ne (Ne.symm h)).symm
      change ((additiveOracleRuntime H).run₂ .instruments (QComp.callBasis ..)).bind _ = _
      rw [read, SubInstrument.pure_bind]
      rfl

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
  classical
  induction p using OracleComp.inductionOn generalizing q with
  | pure a => simp [phase]
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hp
    rw [phase, toQuantumAt_query_bind]
    cases t with
    | inl n =>
      refine (QuantumComp₂.isQueryBound_bind (QComp.isQueryBound_coinImpl n (fun _ => 0))
        (fun y => ih y (q := q) ?_)).mono (fun _ => by change 0 + q ≤ q; omega)
      simpa using hp.2 y
    | inr x =>
      have hq : 0 < q := by simpa using hp.1
      refine (QuantumComp₂.isQueryBound_bind (QComp.isQueryBound_callBasis
        (spec := qromSpec X Y) (p := ()) (b := fun _ => 1) Nat.one_pos B (address x, 0)
          (fun o _ => o.2))
        (fun y => ih y (q := q - 1) ?_)).mono ?_
      · simpa using hp.2 y
      · intro i; change 1 + (q - 1) ≤ q; omega

end Quantum.AdditiveOracle
