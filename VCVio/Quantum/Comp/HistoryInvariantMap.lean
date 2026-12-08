/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Comp.HistoryInvariant
public import VCVio.Quantum.Comp.StopBeforeQuery

/-!
# History invariants after a runtime map

`runWithHistory_branch_eq_zero_of_historyValid` needs every disallowed response to have a zero
branch map. Some disallowed responses vanish only on part of the runtime register: on the range of
a fixed map `V` of the runtime register that every step preserves. When each local and query step
intertwines with `id ⊗ V`, and each disallowed response vanishes after `id ⊗ V`, an outcome that
violates a valid postcondition has zero branch map after `id ⊗ V`
(`runWithHistory_branch_comp_eq_zero_of_historyValid`).

A valid postcondition survives stopping before a query: the stopped program satisfies it on its
ordinary leaves and nothing on its stop leaves (`historyValid_stopBeforeQuery`).
-/

public section

open IPFunctor

namespace Quantum.QuantumComp

universe u v u₁ v₁ w z

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}}
  {Z : QReg → Type w} {H : Type z} {A : QReg}
  (localHistory : ∀ {A : QReg} (o : L.Op A), L.Outcome o → H → H)
  (queryHistory : ∀ i, spec.Result i → H → H)
  (localAllowed : ∀ {A : QReg} (o : L.Op A), L.Outcome o → H → Prop)
  (queryAllowed : ∀ i, spec.Result i → H → Prop)

/-- **History invariants after a runtime map.** If every local and query step intertwines with
`id ⊗ V`, and every disallowed response vanishes after `id ⊗ V`, then an outcome that violates a
valid postcondition has zero branch map after `id ⊗ V`. -/
theorem runWithHistory_branch_comp_eq_zero_of_historyValid (D : QReg) (V : MatrixMap D D)
    (localStep : ∀ {A : QReg} (o : L.Op A), H →
      DSubInstrument (A × D) (L.Outcome o) (fun b => L.next o b × D))
    (queryStep : ∀ {A : QReg} (i : spec.Port) (E : QReg), (A ≃ spec.In i × E) → H →
      SubInstrument (A × D) ((spec.Out i × E) × D) (spec.Result i))
    (hlocal : ∀ {A : QReg} (o : L.Op A) (h : H),
      DSubInstrument.Intertwines (V.amplifyLeft A) (fun b => V.amplifyLeft (L.next o b))
        (localStep o h) (localStep o h))
    (hquery : ∀ {A : QReg} (i : spec.Port) (E : QReg) (e : A ≃ spec.In i × E) (h : H),
      DSubInstrument.Intertwines (V.amplifyLeft A) (fun _ => V.amplifyLeft (spec.Out i × E))
        (queryStep i E e h) (queryStep i E e h))
    (localZero : ∀ {A : QReg} (o : L.Op A) (b : L.Outcome o) h,
      ¬ localAllowed o b h → (localStep o h).branch b ∘ₗ V.amplifyLeft A = 0)
    (queryZero : ∀ {A : QReg} (i : spec.Port) (E : QReg) (e : A ≃ spec.In i × E) r h,
      ¬ queryAllowed i r h → (queryStep i E e h).branch r ∘ₗ V.amplifyLeft A = 0)
    (P : H → ∀ B, Z B → Prop) (x : QuantumComp L spec Z A) (h : H)
    (hx : HistoryValid localHistory queryHistory localAllowed queryAllowed P x h)
    (b : H × (Σ u, Z u)) (hb : ¬ P b.1 b.2.1 b.2.2) :
    (runWithHistory D localHistory queryHistory localStep queryStep x h).branch b ∘ₗ
      V.amplifyLeft A = 0 := by
  classical
  induction x using QuantumComp.inductionOn generalizing h with
  | pure A y =>
    have hz : (runWithHistory D localHistory queryHistory localStep queryStep
        (QuantumComp.pure y) h).branch b = 0 := by
      rw [runWithHistory_pure_eq]
      apply DSubInstrument.branch_ret_of_ne
      intro he
      subst b
      exact hb hx
    rw [hz, LinearMap.zero_comp]
  | primBind A o k ih =>
    apply LinearMap.ext
    intro M
    rw [LinearMap.comp_apply, runWithHistory_primBind, DSubInstrument.branch_bind_apply]
    refine (tsum_congr (g := fun _ => 0) ?_).trans tsum_zero
    intro r
    by_cases hr : localAllowed o r h
    · have hi := LinearMap.congr_fun (hlocal o h r) M
      simp only [LinearMap.comp_apply] at hi
      rw [hi]
      exact LinearMap.congr_fun (ih r (localHistory o r h) (hx r hr)) _
    · have hz := LinearMap.congr_fun (localZero o r h hr) M
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hz
      rw [hz, map_zero]
  | queryBind A i E e k ih =>
    apply LinearMap.ext
    intro M
    rw [LinearMap.comp_apply, runWithHistory_queryBind, DSubInstrument.branch_bind_apply]
    refine (tsum_congr (g := fun _ => 0) ?_).trans tsum_zero
    intro r
    by_cases hr : queryAllowed i r h
    · have hi := LinearMap.congr_fun (hquery i E e h r) M
      simp only [LinearMap.comp_apply] at hi
      rw [hi]
      exact LinearMap.congr_fun (ih r _ (hx r hr)) _
    · have hz := LinearMap.congr_fun (queryZero i E e r h hr) M
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hz
      rw [hz, map_zero]

/-- **Stopping keeps a valid postcondition.** If a program satisfies a history postcondition,
then stopping it before the queries selected by `stop` satisfies the same postcondition on its
ordinary leaves, and nothing on its stop leaves. -/
theorem historyValid_stopBeforeQuery (stop : spec.Port → H → Bool)
    (P : H → ∀ B, Z B → Prop) (x : QuantumComp L spec Z A) (h : H)
    (hx : HistoryValid localHistory queryHistory localAllowed queryAllowed P x h) :
    HistoryValid localHistory queryHistory localAllowed queryAllowed
      (fun h B y => Sum.elim (P h B) (fun _ => True) y)
      (x.stopBeforeQuery localHistory queryHistory stop h) h := by
  induction x using QuantumComp.inductionOn generalizing h with
  | pure A y =>
    rw [stopBeforeQuery_pure]
    exact hx
  | primBind A o k ih =>
    rw [stopBeforeQuery_primBind]
    exact fun b hb => ih b (localHistory o b h) (hx b hb)
  | queryBind A i E e k ih =>
    rw [stopBeforeQuery_queryBind]
    split
    · trivial
    · exact fun r hr => ih r _ (hx r hr)

end Quantum.QuantumComp
