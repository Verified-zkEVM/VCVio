/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.Quantum.Comp.Runtime

/-!
# Terminal instruments with a classical history

An adaptive run updates its classical history after each outcome. At termination its
instrument reports that history with the returned leaf and retains the residual matrix.
-/

public section

open IPFunctor

namespace Quantum.QuantumComp

universe u v u₁ v₁ w z

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {Z : QReg → Type w}
  {H : Type z} {A : QReg} (D : QReg)
  (localHistory : ∀ {A : QReg} (o : L.Op A), L.Outcome o → H → H)
  (queryHistory : ∀ i, spec.Result i → H → H)
  (localStep : ∀ {A : QReg} (o : L.Op A), H →
    DSubInstrument (A × D) (L.Outcome o) (fun b => L.next o b × D))
  (queryStep : ∀ {A : QReg} (i : spec.Port) (E : QReg), (A ≃ spec.In i × E) → H →
    SubInstrument (A × D) ((spec.Out i × E) × D) (spec.Result i))

/-- Joint terminal instrument on the final history, output register, and returned value. -/
noncomputable def runWithHistory (x : QuantumComp L spec Z A) :
    H → DSubInstrument (A × D) (H × (Σ u, Z u)) (fun b => b.2.1 × D) :=
  IFreeM.fold (P := QuantumComp.toIPFunctor L spec)
    (D := fun A => H → DSubInstrument (A × D) (H × (Σ u, Z u)) (fun b => b.2.1 × D))
    (fun A y h => DSubInstrument.ret (fun b : H × (Σ u, Z u) => b.2.1 × D) (h, ⟨A, y⟩))
    (fun _ cmd next => match cmd with
      | .prim o => fun h => (localStep o h).bind fun b => next (ULift.up b) (localHistory o b h)
      | .query i E e => fun h => DSubInstrument.bind (queryStep i E e h) fun r =>
          next (ULift.up r) (queryHistory i r h)) x

/-- A returned leaf keeps the current matrix and the accumulated history. -/
theorem runWithHistory_pure_eq (y : Z A) (h : H) :
    runWithHistory D localHistory queryHistory localStep queryStep (QuantumComp.pure y) h =
      DSubInstrument.ret (fun b : H × (Σ B : QReg, Z B) => b.2.1 × D) (h, ⟨A, y⟩) := by
  unfold runWithHistory
  rfl

/-- A local outcome updates the terminal interpreter's history before its continuation. -/
theorem runWithHistory_primBind (o : L.Op A)
    (k : (b : L.Outcome o) → QuantumComp L spec Z (L.next o b)) (h : H) :
    runWithHistory D localHistory queryHistory localStep queryStep (primBind o k) h =
      (localStep o h).bind fun b =>
        runWithHistory D localHistory queryHistory localStep queryStep (k b)
          (localHistory o b h) := by
  unfold runWithHistory
  rfl

/-- A port outcome updates the history using the response that selected the continuation. -/
theorem runWithHistory_queryBind (i : spec.Port) (E : QReg) (e : A ≃ spec.In i × E)
    (k : spec.Result i → QuantumComp L spec Z (QReg.of (spec.Out i × E))) (h : H) :
    runWithHistory D localHistory queryHistory localStep queryStep (queryBind i E e k) h =
      DSubInstrument.bind (queryStep i E e h) fun r =>
        runWithHistory D localHistory queryHistory localStep queryStep (k r)
          (queryHistory i r h) := by
  unfold runWithHistory
  rfl

private theorem runWithHistory_branch_eq_zero (live : H → Prop)
    (hl : ∀ {A : QReg} (o : L.Op A) b h, live (localHistory o b h) → live h)
    (hq : ∀ i r h, live (queryHistory i r h) → live h)
    (x : QuantumComp L spec Z A) (h : H) (b : H × (Σ u, Z u)) (hd : ¬ live h) (hb : live b.1) :
    (runWithHistory D localHistory queryHistory localStep queryStep x h).branch b = 0 := by
  induction x using QuantumComp.inductionOn generalizing h with
  | pure A y =>
    rw [runWithHistory_pure_eq]
    apply DSubInstrument.branch_ret_of_ne
    intro he
    subst b
    exact hd hb
  | primBind A o k ih =>
    apply LinearMap.ext
    intro M
    rw [runWithHistory_primBind, DSubInstrument.branch_bind_apply]
    simp only [ih _ _ (fun h' => hd (hl _ _ _ h')), LinearMap.zero_apply, tsum_zero]
  | queryBind A i E e k ih =>
    apply LinearMap.ext
    intro M
    rw [runWithHistory_queryBind, DSubInstrument.branch_bind_apply]
    simp only [ih _ _ (fun h' => hd (hq _ _ _ h')), LinearMap.zero_apply, tsum_zero]

/-- On every live terminal history the whole branch map depends only on live transitions,
provided a released history can never become live again. -/
theorem runWithHistory_branch_eq_of_hidden
    (localStep' : ∀ {A : QReg} (o : L.Op A), H →
      DSubInstrument (A × D) (L.Outcome o) (fun b => L.next o b × D))
    (queryStep' : ∀ {A : QReg} (i : spec.Port) (E : QReg), (A ≃ spec.In i × E) → H →
      SubInstrument (A × D) ((spec.Out i × E) × D) (spec.Result i))
    (live : H → Prop)
    (hl : ∀ {A : QReg} (o : L.Op A) b h, live (localHistory o b h) → live h)
    (hq : ∀ i r h, live (queryHistory i r h) → live h)
    (sl : ∀ {A : QReg} (o : L.Op A) b h, live (localHistory o b h) →
      (localStep o h).branch b = (localStep' o h).branch b)
    (sq : ∀ {A : QReg} (i : spec.Port) (E : QReg) (e : A ≃ spec.In i × E) r h,
      live (queryHistory i r h) → (queryStep i E e h).branch r = (queryStep' i E e h).branch r)
    (x : QuantumComp L spec Z A) (h : H) (b : H × (Σ u, Z u)) (hb : live b.1) :
    (runWithHistory D localHistory queryHistory localStep queryStep x h).branch b =
      (runWithHistory D localHistory queryHistory localStep' queryStep' x h).branch b := by
  induction x using QuantumComp.inductionOn generalizing h with
  | pure A y => rfl
  | primBind A o k ih =>
    apply LinearMap.ext
    intro M
    rw [runWithHistory_primBind, runWithHistory_primBind, DSubInstrument.branch_bind_apply,
      DSubInstrument.branch_bind_apply]
    apply tsum_congr
    intro r
    by_cases hr : live (localHistory o r h)
    · rw [ih, sl _ _ _ hr]
    · rw [runWithHistory_branch_eq_zero _ _ _ localStep queryStep live hl hq _ _ _ hr hb,
        runWithHistory_branch_eq_zero _ _ _ localStep' queryStep' live hl hq _ _ _ hr hb]
      simp
  | queryBind A i E e k ih =>
    apply LinearMap.ext
    intro M
    rw [runWithHistory_queryBind, runWithHistory_queryBind, DSubInstrument.branch_bind_apply,
      DSubInstrument.branch_bind_apply]
    apply tsum_congr
    intro r
    by_cases hr : live (queryHistory i r h)
    · rw [ih, sq _ _ _ _ _ hr]
    · rw [runWithHistory_branch_eq_zero _ _ _ localStep queryStep live hl hq _ _ _ hr hb,
        runWithHistory_branch_eq_zero _ _ _ localStep' queryStep' live hl hq _ _ _ hr hb]
      simp

/-- If the steps run against one fixed runtime, erasing their recorded history recovers the
whole terminal instrument. The erased history may depend on both local outcomes and oracle
responses. -/
theorem bind_runWithHistory_ret_eq_run (R : QuantumRuntime spec) (I : L.Interp)
    (x : QuantumComp L spec Z A) (h : H) :
    (runWithHistory R.D localHistory queryHistory
      (fun o _ => (I o).frame R.D) (fun p E e _ => R.queryStep p E e) x h).bind
        (fun b => DSubInstrument.ret (fun p : Σ u, Z u => p.1 × R.D) b.2) = R.run I x := by
  induction x using QuantumComp.inductionOn generalizing h with
  | pure A y =>
    rw [QuantumRuntime.run_pure, runWithHistory_pure_eq]
    exact DSubInstrument.ret_bind (B := fun b : H × (Σ u, Z u) => b.2.1 × R.D)
      (h, ⟨A, y⟩) _
  | primBind A o k ih =>
    simp only [runWithHistory_primBind, DSubInstrument.bind_assoc, ih, QuantumRuntime.run_primBind]
  | queryBind A p E e k ih =>
    simp only [runWithHistory_queryBind, DSubInstrument.bind_assoc, ih,
      QuantumRuntime.run_queryBind]

end Quantum.QuantumComp
