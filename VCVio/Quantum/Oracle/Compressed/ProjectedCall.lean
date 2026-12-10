/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Compressed.TotalTableProjector

/-!
# Calls that project the database before a compressed program

Consider a runtime over the compressed database whose step at a port, on one of its outcomes,
first conjugates the database by an operator `K` and then runs a fixed program on the compressed
oracle. A call of that port, with any spectator register, preserves the two compressed-table
invariants on that outcome:

* the total-table form, when `K` commutes with every `|φ₀⟩` projector
  (`Quantum.CompressedTotalTable.queryStep_conj`);
* a recorded answer at `x`, when `K` is the good projector of a target assignment without a
  target at `x` (`Quantum.CompressedRecordedAnswer.queryStep_conj_goodProjector`).

The operator `K` passes through the relabelling before the call to act beside the whole program
register, where `Quantum.CompressedTotalTable.conj_of_commute_uniformAt` and
`Quantum.CompressedRecordedAnswer.conj_goodProjector` apply. The compressed program then
intertwines with its purified run through the relabellings of the call.
-/

public section

open Matrix
open scoped Kronecker

namespace Quantum

open SubInstrument QuantumRuntime

/-! ## The relabellings of a call -/

section call

variable {A I O E S : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype E] [DecidableEq E] [Fintype S] [DecidableEq S]

/-- A step that intertwines through `id ⊗ V` gives a call, with its relabellings, that intertwines
through `id ⊗ V`. -/
private theorem call_amplifyLeft [Fintype O] [DecidableEq O] {T : Type} [Fintype T]
    [DecidableEq T] (V : MatrixMap T S) (Φ : MatrixMap (I × S) (O × S))
    (Ψ : MatrixMap (I × T) (O × T)) (h : Φ ∘ₗ V.amplifyLeft I = V.amplifyLeft O ∘ₗ Ψ)
    (ℓ : A ≃ I × E) (σ : Matrix (A × T) (A × T) ℂ) :
    (relabel (queryEquivOut O S E)).branch ()
        (Φ.amplify E ((relabel (queryEquivIn ℓ S)).branch () (V.amplifyLeft A σ))) =
      V.amplifyLeft (O × E) ((relabel (queryEquivOut O T E)).branch ()
        (Ψ.amplify E ((relabel (queryEquivIn ℓ T)).branch () σ))) := by
  have hin := LinearMap.congr_fun (intertwines_relabel_queryEquivIn V ℓ ()) σ
  have hout := LinearMap.congr_fun (intertwines_relabel_queryEquivOut V O E ())
    (Ψ.amplify E ((relabel (queryEquivIn ℓ T)).branch () σ))
  have hstep := LinearMap.congr_fun (congrArg (fun F => MatrixMap.amplify F E) h)
    ((relabel (queryEquivIn ℓ T)).branch () σ)
  simp only [LinearMap.comp_apply, MatrixMap.amplify_comp] at hin hout hstep
  rw [hin, hstep, hout]

/-- An operator applied to the runtime register at the start of a step is applied beside the
whole program register before the relabelling of the call. -/
private theorem call_conj_one_kronecker (K : Matrix S S ℂ) (Φ : MatrixMap (I × S) (O × S))
    (ℓ : A ≃ I × E) (ρ : Matrix (A × S) (A × S) ℂ) :
    MatrixMap.amplify (Φ ∘ₗ MatrixMap.conj ((1 : Matrix I I ℂ) ⊗ₖ K)) E
        ((relabel (queryEquivIn ℓ S)).branch () ρ) =
      Φ.amplify E ((relabel (queryEquivIn ℓ S)).branch ()
        (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ K) ρ)) := by
  have hin := LinearMap.congr_fun (intertwines_relabel_queryEquivIn (MatrixMap.conj K) ℓ ()) ρ
  simp only [LinearMap.comp_apply, MatrixMap.amplifyLeft_conj] at hin
  rw [MatrixMap.amplify_comp, LinearMap.comp_apply, hin]

end call

/-! ## Calls of a projected compressed program -/

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  {spec : QuantumOracleSpec.{0, 0}} (init : SubState (QReg.of (Database X Y)))
  (steps : ∀ i, SubInstrument (spec.In i × Database X Y) (spec.Out i × Database X Y)
    (spec.Result i))

/-- The compressed run of a program intertwines with its purified run through the compression
of total tables. -/
private theorem run₂_compressTotalTable {B C : QReg} {α : Type} (p : QComp (qromSpec X Y) B C α)
    (z : α) :
    ((compressedRuntime X Y).run₂ .instruments p).branch z ∘ₗ
        (compressTotalTable X Y).amplifyLeft B =
      (compressTotalTable X Y).amplifyLeft C ∘ₗ
        ((purifiedRuntime X Y).run₂ .instruments p).branch z :=
  simulation₂ (R₁ := purifiedRuntime X Y) (R₂ := compressedRuntime X Y)
    (V := compressTotalTable X Y) .instruments intertwines_compressTotalTable_step p z

/-- A call whose step first applies `K` to the database and then runs a compressed program
preserves the total-table form on that outcome, when `K` commutes with every `|φ₀⟩`
projector. -/
theorem CompressedTotalTable.queryStep_conj [Nonempty Y] (i : spec.Port) (r : spec.Result i)
    {α : Type} (p : QComp (qromSpec X Y) (spec.In i) (spec.Out i) α) (z : α)
    (K : Matrix (Database X Y) (Database X Y) ℂ) (hK : ∀ x, Commute K (uniformAt Y x))
    (hstep : (steps i).branch r = ((compressedRuntime X Y).run₂ .instruments p).branch z ∘ₗ
      MatrixMap.conj ((1 : Matrix (spec.In i) (spec.In i) ℂ) ⊗ₖ K))
    (E : QReg) {A : QReg} (ℓ : A ≃ spec.In i × E)
    {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ} (h : CompressedTotalTable ρ) :
    CompressedTotalTable
      (((QuantumRuntime.mk (QReg.of (Database X Y)) init steps).queryStep i E ℓ).branch r ρ) := by
  rw [queryStep_branch_apply, DSubInstrument.branch_frame_apply]
  dsimp only
  rw [hstep, call_conj_one_kronecker]
  obtain ⟨σ, hσ⟩ := compressedTotalTable_iff.mp (h.conj_of_commute_uniformAt K hK)
  rw [hσ, call_amplifyLeft _ _ _ (run₂_compressTotalTable p z)]
  exact compressedTotalTable_iff.mpr ⟨_, rfl⟩

/-- A call whose step first applies the good projector of a target assignment without a target
at `x` and then runs a compressed program preserves a recorded answer at `x` on that outcome. -/
theorem CompressedRecordedAnswer.queryStep_conj_goodProjector [Nonempty Y] (i : spec.Port)
    (r : spec.Result i) {α : Type} (p : QComp (qromSpec X Y) (spec.In i) (spec.Out i) α) (z : α)
    (T : X → Option (Finset Y)) {x : X} {y : Y} (hx : T x = none)
    (hstep : (steps i).branch r = ((compressedRuntime X Y).run₂ .instruments p).branch z ∘ₗ
      MatrixMap.conj ((1 : Matrix (spec.In i) (spec.In i) ℂ) ⊗ₖ goodProjector T))
    (E : QReg) {A : QReg} (ℓ : A ≃ spec.In i × E)
    {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ} (h : CompressedRecordedAnswer x y ρ) :
    CompressedRecordedAnswer x y
      (((QuantumRuntime.mk (QReg.of (Database X Y)) init steps).queryStep i E ℓ).branch r ρ) := by
  rw [queryStep_branch_apply, DSubInstrument.branch_frame_apply]
  dsimp only
  rw [hstep, call_conj_one_kronecker]
  obtain ⟨σ, hσ⟩ := compressedRecordedAnswer_iff.mp (h.conj_goodProjector T hx)
  have hP : ((purifiedRuntime X Y).run₂ .instruments p).branch z ∘ₗ
      (projectAnswer x y).amplifyLeft (spec.In i) =
      (projectAnswer x y).amplifyLeft (spec.Out i) ∘ₗ
        ((purifiedRuntime X Y).run₂ .instruments p).branch z :=
    intertwines_projectAnswer_run .instruments p ⟨_, rfl, z⟩ x y
  rw [hσ, call_amplifyLeft _ _ _ (run₂_compressTotalTable p z),
    call_amplifyLeft (S := X → Y) (T := X → Y) _ _ _ hP]
  exact compressedRecordedAnswer_iff.mpr ⟨_, rfl⟩

end Quantum
