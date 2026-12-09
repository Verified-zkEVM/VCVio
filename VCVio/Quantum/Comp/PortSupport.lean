/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Comp.HistoryInvariant
public import VCVio.Quantum.Comp.StopBeforeQuery
import all VCVio.Quantum.Comp.StopBeforeQuery
import all VCVio.Quantum.Comp.HistoryEventHybrid

/-!
# Port support up to admissible classical outcomes

A certificate checks the port at arrival and follows continuations for admissible
local and oracle results. If a runtime assigns zero branch maps to the excluded
results, stopping before the first unsupported port has zero mass.

`PortSupportCheck` is the same certificate as a fold over the program. A check of a bound
program yields a `HistoryValid` postcondition on the first program whose leaves carry the
checks of their continuations.
-/

public section

open IPFunctor Matrix
open scoped ENNReal ComplexOrder

namespace Quantum.QuantumComp

universe u v u₁ v₁ w w' z

variable {L : LocalSig.{u, v}} {spec : QuantumOracleSpec.{u₁, v₁}} {Z : QReg → Type w}
  {T : QReg → Type w'}
variable (localOK : ∀ {A : QReg} (o : L.Op A), L.Outcome o → Prop)
  (replyOK : ∀ i, spec.Result i → Prop)

/-- Every query port along a path of admissible outcomes satisfies `allowed`. -/
inductive PortSupport (allowed : spec.Port → Prop) :
    {A : QReg} → QuantumComp L spec Z A → Prop where
  | pure {A : QReg} (y : Z A) : PortSupport allowed (QuantumComp.pure y)
  | primBind {A : QReg} (o : L.Op A)
      (k : (b : L.Outcome o) → QuantumComp L spec Z (L.next o b))
      (next : ∀ b, localOK o b → PortSupport allowed (k b)) :
      PortSupport allowed (QuantumComp.primBind o k)
  | queryBind {A : QReg} (i : spec.Port) (E : QReg) (e : A ≃ spec.In i × E)
      (k : spec.Result i → QuantumComp L spec Z (QReg.of (spec.Out i × E)))
      (port : allowed i) (next : ∀ r, replyOK i r → PortSupport allowed (k r)) :
      PortSupport allowed (QuantumComp.queryBind i E e k)

/-- Every query port along a path of admissible outcomes satisfies `allowed`, computed by
folding over the program. -/
@[expose]
def PortSupportCheck (allowed : spec.Port → Prop) {A : QReg} (x : QuantumComp L spec Z A) :
    Prop :=
  IFreeM.fold (P := QuantumComp.toIPFunctor L spec) (D := fun _ => Prop)
    (fun _ _ => True) (fun _ cmd next => match cmd with
      | .prim o => ∀ b, localOK o b → next (ULift.up b)
      | .query i _ _ => allowed i ∧ ∀ r, replyOK i r → next (ULift.up r)) x

/-- A checked bound program checks each continuation on the leaves reached by its first
program. The history update is arbitrary because the check does not read it. -/
theorem historyValid_of_portSupportCheck_bind {H : Type z}
    (localHistory : ∀ {A : QReg} (o : L.Op A), L.Outcome o → H → H)
    (queryHistory : ∀ i, spec.Result i → H → H) (allowed : spec.Port → Prop)
    {A : QReg} (x : QuantumComp L spec Z A) (k : ∀ C, Z C → QuantumComp L spec T C) (h : H)
    (cert : PortSupportCheck localOK replyOK allowed (x.bind k)) :
    HistoryValid localHistory queryHistory (fun o b _ => localOK o b)
      (fun i r _ => replyOK i r)
      (fun _ C y => PortSupportCheck localOK replyOK allowed (k C y)) x h := by
  induction x using QuantumComp.inductionOn generalizing h with
  | pure A y => exact cert
  | primBind A o cont ih =>
    rw [QuantumComp.primBind_bind] at cert
    change ∀ b, localOK o b → _ at cert
    exact fun b hb => ih b _ (cert b hb)
  | queryBind A i E e cont ih =>
    rw [QuantumComp.queryBind_bind] at cert
    change allowed i ∧ ∀ r, replyOK i r → _ at cert
    exact fun r hr => ih r _ (cert.2 r hr)

variable {localOK replyOK} {allowed allowed' : spec.Port → Prop} {A : QReg}
  {x : QuantumComp L spec Z A}

/-- A support certificate passes its fold check. -/
theorem PortSupport.portSupportCheck (hx : PortSupport localOK replyOK allowed x) :
    PortSupportCheck localOK replyOK allowed x := by
  induction hx with
  | pure _ => trivial
  | primBind o k next ih => exact ih
  | queryBind i E e k hi next ih => exact ⟨hi, ih⟩

/-- A larger set of allowed ports preserves a support certificate. -/
theorem PortSupport.mono (hx : PortSupport localOK replyOK allowed x)
    (h : ∀ i, allowed i → allowed' i) : PortSupport localOK replyOK allowed' x := by
  induction hx with
  | pure y => exact .pure y
  | primBind o k _ ih => exact .primBind o k ih
  | queryBind i E e k hi _ ih => exact .queryBind i E e k (h i hi) ih

/-- Stopping before a forbidden port has zero mass for every positive input matrix.
The hypotheses allow history-dependent runtime maps, including loss of trace. -/
theorem PortSupport.stopMass_eq_zero (hx : PortSupport localOK replyOK allowed x)
    {H : Type z} (D : QReg)
    (lh : ∀ {A : QReg} (o : L.Op A), L.Outcome o → H → H)
    (qh : ∀ i, spec.Result i → H → H) (stop : spec.Port → H → Bool)
    (ls : ∀ {A : QReg} (o : L.Op A), H →
      DSubInstrument (A × D) (L.Outcome o) (fun b => L.next o b × D))
    (qs : ∀ {A : QReg} (i : spec.Port) (E : QReg), (A ≃ spec.In i × E) → H →
      SubInstrument (A × D) ((spec.Out i × E) × D) (spec.Result i))
    (hl : ∀ {A : QReg} (o : L.Op A) b h, ¬ localOK o b → (ls o h).branch b = 0)
    (hq : ∀ {A : QReg} i (E : QReg) (e : A ≃ spec.In i × E) r h,
      ¬ replyOK i r → (qs i E e h).branch r = 0)
    (hs : ∀ i h, allowed i → stop i h = false) (h : H)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) :
    stopMass lh qh stop D ls qs x h ρ = 0 := by
  classical
  induction hx generalizing h with
  | pure y =>
    rw [stopMass, historyEventMass, stopBeforeQuery_pure, runWithHistory_pure_eq,
      DSubInstrument.branchWeight_ret _ _ (fun b : H × (Σ B, Z B ⊕ Unit) =>
        acceptedTrace_zero b.2.2.isRight)]
    rfl
  | primBind o k _ ih =>
    rw [stopMass, historyEventMass, stopBeforeQuery_primBind, runWithHistory_primBind,
      DSubInstrument.branchWeight_bind _ _ _ (fun b => acceptedTrace_tsum b.2.2.isRight) hρ]
    apply tsum_eq_zero_iff.mpr
    intro b
    by_cases hb : localOK o b
    · exact ih b hb _ ((ls o h).posSemidef_branch_apply b hρ)
    · simp [hl o b h hb, DSubInstrument.branchWeight_eq_tsum, acceptedTrace]
  | queryBind i E e k hi _ ih =>
    rw [stopMass, historyEventMass, runWithHistory_stopBeforeQuery_queryBind,
      ite_eq_right (by simp only [hs i h hi, Bool.false_eq_true, not_false_eq_true]),
      DSubInstrument.branchWeight_bind _ _ _
        (fun b => acceptedTrace_tsum b.2.2.isRight) hρ]
    apply tsum_eq_zero_iff.mpr
    intro r
    by_cases hr : replyOK i r
    · exact ih r hr _ ((qs i E e h).posSemidef_branch_apply r hρ)
    · simp [hq i E e r h hr, DSubInstrument.branchWeight_eq_tsum, acceptedTrace]

end Quantum.QuantumComp
