/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.ClassicalCalls

/-!
# Additive oracle calls on an embedded domain

An injective address encoding lets a program call a larger oracle on its original register.
A classical basis read of the same port returns the fixed table entry and preserves the held
register, including its off-diagonal matrix entries.
-/

public section

open Matrix
open scoped Kronecker

namespace Quantum

variable {X Z Y : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype Y] [DecidableEq Y]

namespace AdditiveOracle

/-- Embed only the address. Every basis state of the response register is preserved. -/
def addressEmbedding (ι : X ↪ Z) (Y : Type) [Fintype Y] [DecidableEq Y] :
    PortEmbedding (fun _ : Unit => QReg.of (X × Y)) (QReg.of (Z × Y)) where
  G _ := QReg.of Unit
  toFun _ p := ((ι p.1, p.2), ())
  injective _ := fun _ _ h =>
    Prod.ext (ι.injective (congrArg (fun p => p.1.1) h)) (congrArg (fun p => p.1.2) h)

variable [AddCommGroup Y]

/-- The additive oracle instrument is a relabelling of the joint basis. -/
theorem oracleQuery_eq_relabel (h : X → Y) :
    oracleQuery h = SubInstrument.relabel (oracleEquiv h) := by
  apply DSubInstrument.ext
  funext r
  rw [branch_oracleQuery_apply, SubInstrument.branch_relabel]
  rfl

private noncomputable def emulated (H : X → Y) :
    EmulatedOracle Unit (fun _ => QReg.of (X × Y)) where
  S := QReg.of Unit
  init := SubState.basis ()
  U _ := basisMatrix ((oracleEquiv H).prodCongr (Equiv.refl Unit))
  unitary _ := basisMatrix_perm_mem_unitaryGroup _

private theorem emulated_step (H : X → Y) :
    (emulated H).toRuntime.step = (additiveOracleRuntime H).step := by
  funext i
  apply DSubInstrument.ext
  funext r
  cases r
  rw [EmulatedOracle.toRuntime_step_branch, additiveOracleRuntime_step,
    DSubInstrument.branch_frame_apply, branch_oracleQuery_apply, MatrixMap.amplify_conj]
  exact congrArg MatrixMap.conj (basisMatrix_kronecker_one (oracleEquiv H)).symm

/-- Every program runs identically on the emulated table and on the additive oracle. -/
private theorem run_emulated (H : X → Y) {A : QReg} {W : QReg → Type*}
    (x : QuantumComp LocalSig.instruments (qromSpec X Y) W A) :
    (emulated H).toRuntime.run .instruments x = (additiveOracleRuntime H).run .instruments x :=
  @congrArg _ (DSubInstrument (A × Unit) (Σ u, W u) (fun p => p.1 × Unit)) _ _
    (fun (f : Unit → SubInstrument ((X × Y) × Unit) ((X × Y) × Unit) Unit) =>
    (⟨QReg.of Unit, SubState.basis (), f⟩ :
    QuantumRuntime (qromSpec X Y)).run .instruments x) (emulated_step H)

/-- All branches of the translated program run exactly as on the restricted table, for
arbitrary local instruments, remainders at calls and output registers. -/
theorem run_embed (ι : X ↪ Z) (H : Z → Y) {A : QReg} {W : QReg → Type*}
    (x : QuantumComp LocalSig.instruments (qromSpec X Y) W A) :
    (additiveOracleRuntime H).run .instruments (x.embedCalls (addressEmbedding ι Y)) =
      (additiveOracleRuntime (H ∘ ι)).run .instruments x := by
  let e := addressEmbedding ι Y
  let small := emulated (H ∘ ι)
  let big := emulated H
  have agree (q : Unit) : ((big.U () ⊗ₖ (1 : Matrix (e.G q) (e.G q) ℂ)).submatrix
      (e.withPrivate q small.S) (e.withPrivate q small.S)) = small.U q := by
    ext ⟨⟨x, y⟩, u⟩ ⟨⟨x', y'⟩, v⟩
    cases u; cases v
    change ((basisMatrix ((oracleEquiv H).prodCongr (Equiv.refl Unit)) ⊗ₖ
      (1 : Matrix Unit Unit ℂ)) (((ι x, y), ()), ()) (((ι x', y'), ()), ())) = _
    rw [Matrix.kroneckerMap_apply]
    simp [small, emulated, basisMatrix_apply, ι.injective.eq_iff]
  have h := small.run_embedCalls e (big.unitary ()) agree x
  change big.toRuntime.run _ _ = small.toRuntime.run _ _ at h
  exact (run_emulated H _).symm.trans (h.trans (run_emulated (H ∘ ι) x))

/-- Fixed-register programs have the same branch subinstruments after address embedding. -/
theorem run₂_embed (ι : X ↪ Z) (H : Z → Y) {A B : QReg} {α : Type}
    (x : QComp (qromSpec X Y) A B α) :
    (additiveOracleRuntime H).run₂ .instruments (x.embedCalls (addressEmbedding ι Y)) =
      (additiveOracleRuntime (H ∘ ι)).run₂ .instruments x :=
  congrArg (DSubInstrument.comap (QuantumComp₂.leafEquiv B α)
    (QuantumComp₂.leafEquiv B α).injective) (run_embed ι H x)

/-- The single-port call on a register with a spectator is the additive permutation on
the address and answer, tensored with the identity on both remaining registers. -/
theorem run₂_query (H : X → Y) (E : QReg) :
    (additiveOracleRuntime H).run₂ .instruments
      (QuantumComp₂.query (A := QReg.of ((X × Y) × E)) () E (Equiv.refl _)) =
      ((SubInstrument.relabel (oracleEquiv H)).frame E).frame Unit := by
  rw [QuantumRuntime.run₂_query, SubInstrument.bind_pure]
  apply DSubInstrument.ext
  funext r
  cases r
  apply LinearMap.ext
  intro ρ
  refine ((additiveOracleRuntime H).queryStep_branch_apply (A := QReg.of ((X × Y) × E))
    () E (Equiv.refl _) () ρ).trans ?_
  simp_rw [additiveOracleRuntime_step, oracleQuery_eq_relabel, SubInstrument.frame_relabel]
  change ((SubInstrument.relabel (QuantumRuntime.queryEquivOut (X × Y) Unit E)).branch ()
    ((((SubInstrument.relabel ((oracleEquiv H).prodCongr (Equiv.refl Unit))).frame E).branch ())
      (((SubInstrument.relabel (QuantumRuntime.queryEquivIn (Equiv.refl ((X × Y) × E)) Unit)).branch
        ()) ρ))) = _
  rw [SubInstrument.frame_relabel]
  change Matrix (((X × Y) × E) × Unit) (((X × Y) × E) × Unit) ℂ at ρ
  erw [SubInstrument.relabel_branch_apply, SubInstrument.relabel_branch_apply,
    SubInstrument.relabel_branch_apply, SubInstrument.relabel_branch_apply]
  rfl

omit [AddCommGroup Y] in
/-- The embedding uses one larger-domain call for each restricted-domain call. -/
theorem isQueryBound_embed (ι : X ↪ Z) {A : QReg} {W : QReg → Type*}
    (x : QuantumComp LocalSig.instruments (qromSpec X Y) W A) {q : ℕ}
    (h : x.IsQueryBound (fun _ => q)) :
    (x.embedCalls (addressEmbedding ι Y)).IsQueryBound fun _ => q := by
  simpa using QuantumComp.isQueryBound_embedCalls (addressEmbedding ι Y) h

/-- On a fixed table, a basis read using the additive port returns its entry. Its branch map
is the identity on the full held register at that answer and zero at every other answer. -/
theorem branch_read (H : X → Y) (B : QReg) (x : X) (y : Y) :
    ((additiveOracleRuntime H).run₂ .instruments
      (QComp.callBasis (spec := qromSpec X Y) () B (x, 0) (fun p _ => p.2))).branch y =
      if H x = y then LinearMap.id else 0 := by
  let E := emulated H
  have block (o : X × Y) : E.block () o (x, 0) =
      if (x, H x) = o then (1 : Matrix Unit Unit ℂ) else 0 := by
    ext i j
    cases i; cases j
    by_cases he : o = (x, H x) <;>
      simp [E, EmulatedOracle.block, emulated, basisMatrix_apply, he, eq_comm]
  have h := E.branch_run₂_callBasis () B (x, 0) (fun p _ => p.2) y
  let p := QComp.callBasis (spec := qromSpec X Y) () B (x, 0) (fun p _ => p.2)
  have same : E.toRuntime.run₂ .instruments p = (additiveOracleRuntime H).run₂ .instruments p :=
    congrArg (DSubInstrument.comap (QuantumComp₂.leafEquiv B Y)
      (QuantumComp₂.leafEquiv B Y).injective) (run_emulated H p)
  change ((additiveOracleRuntime H).run₂ .instruments p).branch y = _
  rw [← same, h, Finset.sum_eq_single (x, H x)]
  · rw [block, ite_eq_left rfl]
    change (if H x = y then MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ))
      else 0) = _
    rw [one_kronecker_one, MatrixMap.conj_one]
    rfl
  · intro b _ hb
    rw [block, ite_eq_right (Ne.symm hb)]
    change (if b.2 = y then MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ (0 : Matrix Unit Unit ℂ))
      else 0) = _
    simp
    rfl
  · simp

end AdditiveOracle

end Quantum
