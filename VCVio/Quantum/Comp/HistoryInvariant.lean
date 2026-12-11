/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.Quantum.Comp.HistoryRun

/-!
# Invariants of quantum runs with a classical history

A postcondition follows by checking allowed local and query responses. An outcome
that violates the postcondition has a zero branch map when every disallowed response
has a zero map. Local outcomes and query responses update the classical history exactly
as in `runWithHistory`.
-/

public section

open IPFunctor

namespace Quantum.QuantumComp

universe u v u₁ v₁ w w' z

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}}
  {Z : QReg → Type w} {T : QReg → Type w'} {H : Type z} {A : QReg}
  (localHistory : ∀ {A : QReg} (o : L.Op A), L.Outcome o → H → H)
  (queryHistory : ∀ i, spec.Result i → H → H)
  (localAllowed : ∀ {A : QReg} (o : L.Op A), L.Outcome o → H → Prop)
  (queryAllowed : ∀ i, spec.Result i → H → Prop)

/-- A postcondition holds along every path consistent with the allowed responses. -/
@[expose]
def HistoryValid (P : H → ∀ B, Z B → Prop) (x : QuantumComp L spec Z A) : H → Prop :=
  IFreeM.fold (P := QuantumComp.toIPFunctor L spec) (D := fun _ => H → Prop)
    (fun A y h => P h A y)
    (fun _ cmd next => match cmd with
      | .prim o => fun h => ∀ b, localAllowed o b h →
          next (ULift.up b) (localHistory o b h)
      | .query i _ _ => fun h => ∀ r, queryAllowed i r h →
          next (ULift.up r) (queryHistory i r h)) x

/-- Sequence history postconditions through the intermediate history and returned leaf. -/
theorem historyValid_bind (P : H → ∀ B, Z B → Prop) (Q : H → ∀ B, T B → Prop)
    (x : QuantumComp L spec Z A) (k : ∀ B, Z B → QuantumComp L spec T B) (h : H)
    (hx : HistoryValid localHistory queryHistory localAllowed queryAllowed P x h)
    (hk : ∀ h B y, P h B y →
      HistoryValid localHistory queryHistory localAllowed queryAllowed Q (k B y) h) :
    HistoryValid localHistory queryHistory localAllowed queryAllowed Q (x.bind k) h := by
  induction x using QuantumComp.inductionOn generalizing h with
  | pure A y => exact hk h A y hx
  | primBind A o cont ih =>
    rw [QuantumComp.primBind_bind]
    change ∀ b, localAllowed o b h →
      HistoryValid localHistory queryHistory localAllowed queryAllowed Q ((cont b).bind k)
        (localHistory o b h)
    intro b allow
    exact ih b _ (hx b allow)
  | queryBind A i E e cont ih =>
    rw [QuantumComp.queryBind_bind]
    change ∀ r, queryAllowed i r h →
      HistoryValid localHistory queryHistory localAllowed queryAllowed Q ((cont r).bind k)
        (queryHistory i r h)
    intro r allow
    exact ih r _ (hx r allow)

/-- A weaker postcondition holds along every path on which a stronger one holds. -/
theorem historyValid_mono (P Q : H → ∀ B, Z B → Prop) (imp : ∀ h B y, P h B y → Q h B y)
    (x : QuantumComp L spec Z A) (h : H)
    (hx : HistoryValid localHistory queryHistory localAllowed queryAllowed P x h) :
    HistoryValid localHistory queryHistory localAllowed queryAllowed Q x h := by
  simpa only [QuantumComp.bind_pure] using
    historyValid_bind localHistory queryHistory localAllowed queryAllowed P Q
      x (fun _ y => QuantumComp.pure y) h hx (fun h' B y hy => imp h' B y hy)

/-- If disallowed responses have zero branch maps, a failed postcondition has zero
terminal branch map, even in the presence of adaptive measurements and lost trace. -/
theorem runWithHistory_branch_eq_zero_of_historyValid (D : QReg)
    (localStep : ∀ {A : QReg} (o : L.Op A), H →
      DSubInstrument (A × D) (L.Outcome o) (fun b => L.next o b × D))
    (queryStep : ∀ {A : QReg} (i : spec.Port) (E : QReg), (A ≃ spec.In i × E) → H →
      SubInstrument (A × D) ((spec.Out i × E) × D) (spec.Result i))
    (localZero : ∀ {A : QReg} (o : L.Op A) (b : L.Outcome o) h,
      ¬ localAllowed o b h → (localStep o h).branch b = 0)
    (queryZero : ∀ {A : QReg} (i : spec.Port) (E : QReg) (e : A ≃ spec.In i × E) r h,
      ¬ queryAllowed i r h → (queryStep i E e h).branch r = 0)
    (P : H → ∀ B, Z B → Prop) (x : QuantumComp L spec Z A) (h : H)
    (hx : HistoryValid localHistory queryHistory localAllowed queryAllowed P x h)
    (b : H × (Σ u, Z u)) (hb : ¬ P b.1 b.2.1 b.2.2) :
    (runWithHistory D localHistory queryHistory localStep queryStep x h).branch b = 0 := by
  classical
  induction x using QuantumComp.inductionOn generalizing h with
  | pure A y =>
    rw [runWithHistory_pure_eq]
    apply DSubInstrument.branch_ret_of_ne
    intro he
    subst b
    exact hb hx
  | primBind A o k ih =>
    apply LinearMap.ext
    intro M
    rw [runWithHistory_primBind, DSubInstrument.branch_bind_apply]
    refine (tsum_congr (g := fun _ => 0) ?_).trans tsum_zero
    intro r
    by_cases hr : localAllowed o r h
    · simp only [ih r _ (hx r hr), LinearMap.zero_apply]
    · simp only [localZero o r h hr, LinearMap.zero_apply, map_zero]
  | queryBind A i E e k ih =>
    apply LinearMap.ext
    intro M
    rw [runWithHistory_queryBind, DSubInstrument.branch_bind_apply]
    refine (tsum_congr (g := fun _ => 0) ?_).trans tsum_zero
    intro r
    by_cases hr : queryAllowed i r h
    · simp only [ih r _ (hx r hr), LinearMap.zero_apply]
    · simp only [queryZero i E e r h hr, LinearMap.zero_apply, map_zero]

end Quantum.QuantumComp
