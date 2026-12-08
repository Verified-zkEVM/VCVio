/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Comp.HistoryRun
import VCVio.Quantum.Comp.StopBeforeQuery

/-!
# Simulation of terminal instruments with a history

Two terminal instruments with a classical history (`Quantum.QuantumComp.runWithHistory`) over
runtime registers `D₁` and `D₂` are related by a linear map `V : MatrixMap D₁ D₂` when, at every
history, each local step and each port step over `D₂` after `id ⊗ V` is `id ⊗ V` after the matching
step over `D₁`. Then the whole terminal instruments intertwine through `id ⊗ V`, with `id ⊗ V` on
the register of each terminal leaf (`Quantum.QuantumComp.intertwines_runWithHistory`). The
history-free form is `Quantum.QuantumRuntime.intertwines_run`.
-/

public section

namespace Quantum.QuantumComp

universe u v u₁ v₁ w z

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {Z : QReg → Type w}
  {H : Type z} {A : QReg}
  (localHistory : ∀ {A : QReg} (o : L.Op A), L.Outcome o → H → H)
  (queryHistory : ∀ i, spec.Result i → H → H)

/-- **Simulation of terminal instruments with a history.** If at every history the local and port
steps over `D₁` and over `D₂` intertwine through `id ⊗ V`, then so do the two terminal
instruments of every program, with `id ⊗ V` on the register of each terminal leaf. -/
theorem intertwines_runWithHistory {D₁ D₂ : QReg} (V : MatrixMap D₁ D₂)
    {localStep₁ : ∀ {A : QReg} (o : L.Op A), H →
      DSubInstrument (A × D₁) (L.Outcome o) (fun b => L.next o b × D₁)}
    {localStep₂ : ∀ {A : QReg} (o : L.Op A), H →
      DSubInstrument (A × D₂) (L.Outcome o) (fun b => L.next o b × D₂)}
    {queryStep₁ : ∀ {A : QReg} (i : spec.Port) (E : QReg), (A ≃ spec.In i × E) → H →
      SubInstrument (A × D₁) ((spec.Out i × E) × D₁) (spec.Result i)}
    {queryStep₂ : ∀ {A : QReg} (i : spec.Port) (E : QReg), (A ≃ spec.In i × E) → H →
      SubInstrument (A × D₂) ((spec.Out i × E) × D₂) (spec.Result i)}
    (hlocal : ∀ {A : QReg} (o : L.Op A) (h : H),
      DSubInstrument.Intertwines (V.amplifyLeft A) (fun b => V.amplifyLeft (L.next o b))
        (localStep₁ o h) (localStep₂ o h))
    (hquery : ∀ {A : QReg} (i : spec.Port) (E : QReg) (e : A ≃ spec.In i × E) (h : H),
      DSubInstrument.Intertwines (V.amplifyLeft A) (fun _ => V.amplifyLeft (spec.Out i × E))
        (queryStep₁ i E e h) (queryStep₂ i E e h))
    (x : QuantumComp L spec Z A) (h : H) :
    DSubInstrument.Intertwines (V.amplifyLeft A) (fun b : H × (Σ u, Z u) => V.amplifyLeft b.2.1)
      (runWithHistory D₁ localHistory queryHistory localStep₁ queryStep₁ x h)
      (runWithHistory D₂ localHistory queryHistory localStep₂ queryStep₂ x h) := by
  induction x using QuantumComp.inductionOn generalizing h with
  | pure A y =>
    rw [runWithHistory_pure_eq, runWithHistory_pure_eq]
    exact DSubInstrument.Intertwines.ret (B := fun b : H × (Σ u, Z u) => b.2.1 × D₁)
      (B' := fun b : H × (Σ u, Z u) => b.2.1 × D₂) (fun b => V.amplifyLeft b.2.1) (h, ⟨A, y⟩)
  | primBind A o k ih =>
    rw [runWithHistory_primBind, runWithHistory_primBind]
    exact (hlocal o h).bind fun b => ih b _
  | queryBind A i E e k ih =>
    rw [runWithHistory_queryBind, runWithHistory_queryBind]
    exact (hquery i E e h).bind fun r => ih r _

end Quantum.QuantumComp
