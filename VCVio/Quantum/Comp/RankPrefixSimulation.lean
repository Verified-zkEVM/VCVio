/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Comp.HistoryHybrid

/-!
# Simulation up to a selected query

A map on the runtime register that commutes with each branch also commutes with
the instrument that stops just before a selected query. The output keeps the
history, the input register and the exposed port. This allows a local estimate
proved on a smaller register to bound the cost of a hybrid on an encoded register.
-/

public section

open Matrix

namespace Quantum

universe u v u₁ v₁ w z

namespace DSubInstrument

variable {X X' : Type*} [Fintype X] [Fintype X'] {ι : Type*} {B B' : ι → Type*}
  [∀ i, Fintype (B i)] [∀ i, Fintype (B' i)]

/-- The failing instrument intertwines with itself through any maps. -/
theorem Intertwines.fail (L₁ : MatrixMap X X') (L₂ : ∀ i, MatrixMap (B i) (B' i)) :
    Intertwines L₁ L₂ (DSubInstrument.fail : DSubInstrument X ι B) DSubInstrument.fail :=
  fun i ↦ by rw [branch_fail, branch_fail, Pi.zero_apply, Pi.zero_apply, LinearMap.zero_comp,
    LinearMap.comp_zero]

end DSubInstrument

/-! ## Rank prefixes under a simulation -/

namespace QuantumComp

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {Z : QReg → Type w}
  {H : Type z} {D D' : QReg}
  (select : spec.Port → Bool)
  (localHistory : ∀ {B : QReg} (o : L.Op B), L.Outcome o → H → H)
  (queryHistory : ∀ i, spec.Result i → H → H)

/-- **Rank-prefix simulation.** If `id ⊗ V` intertwines every local step and every call of two
interpretations on the runtime registers `D` and `D'`, then it intertwines their rank prefixes at
every rank: on every arrival `a`, the prefix on `D'` after `id_A ⊗ V` is `id_{a.input} ⊗ V` after
the prefix on `D`. -/
theorem rankPrefix_intertwines (V : MatrixMap D D')
    (localStep : ∀ {B : QReg} (o : L.Op B), H →
      DSubInstrument (B × D) (L.Outcome o) (fun b => L.next o b × D))
    (queryStep : ∀ {B : QReg} (i : spec.Port) (E : QReg), (B ≃ spec.In i × E) → H →
      SubInstrument (B × D) ((spec.Out i × E) × D) (spec.Result i))
    (localStep' : ∀ {B : QReg} (o : L.Op B), H →
      DSubInstrument (B × D') (L.Outcome o) (fun b => L.next o b × D'))
    (queryStep' : ∀ {B : QReg} (i : spec.Port) (E : QReg), (B ≃ spec.In i × E) → H →
      SubInstrument (B × D') ((spec.Out i × E) × D') (spec.Result i))
    (hlocal : ∀ {B : QReg} (o : L.Op B) h,
      DSubInstrument.Intertwines (V.amplifyLeft B) (fun b => V.amplifyLeft (L.next o b))
        (localStep o h) (localStep' o h))
    (hquery : ∀ {B : QReg} (i : spec.Port) (E : QReg) (e : B ≃ spec.In i × E) h,
      DSubInstrument.Intertwines (V.amplifyLeft B)
        (fun _ => V.amplifyLeft (QReg.of (spec.Out i × E))) (queryStep i E e h)
        (queryStep' i E e h))
    {A : QReg} (x : QuantumComp L spec Z A) (h : H) (n : ℕ) :
    DSubInstrument.Intertwines (V.amplifyLeft A)
      (fun a : QueryArrival spec H => V.amplifyLeft a.input)
      (rankPrefix D select localHistory queryHistory localStep queryStep x h n)
      (rankPrefix D' select localHistory queryHistory localStep' queryStep' x h n) := by
  induction x using QuantumComp.inductionOn generalizing h n with
  | pure A y =>
    rw [rankPrefix_pure, rankPrefix_pure]
    exact DSubInstrument.Intertwines.fail _ _
  | primBind A o k ih =>
    rw [rankPrefix_primBind, rankPrefix_primBind]
    exact (hlocal o h).bind fun b => ih b _ n
  | queryBind A i E e k ih =>
    rw [rankPrefix_queryBind, rankPrefix_queryBind]
    cases select i && n == 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (hquery i E e h).bind fun r => ih r _ _
    · simp only [↓reduceIte]
      exact DSubInstrument.Intertwines.ret (B := fun a : QueryArrival spec H => a.input × D)
        (B' := fun a : QueryArrival spec H => a.input × D')
        (fun a => V.amplifyLeft a.input) ⟨h, A, i, E, e⟩

end QuantumComp

/-! ## Runtimes indexed by the history -/

namespace QuantumRuntime

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {Z : QReg → Type w}
  {H : Type z} {A D D' : QReg}
  (I : L.Interp) (select : spec.Port → Bool)
  (localHistory : ∀ {B : QReg} (o : L.Op B), L.Outcome o → H → H)
  (queryHistory : ∀ i, spec.Result i → H → H)

/-- **Rank-prefix simulation for runtimes.** If `id ⊗ V` intertwines every branch of the steps
`s h` on `D` with the matching branch of the steps `s' h` on `D'`, for every history `h`, then it
intertwines the rank prefixes of every program against the two families of runtimes. The local
instruments act on the program register only, so they commute with `id ⊗ V`. -/
theorem rankPrefix_simulation (σ : SubState D) (σ' : SubState D') (V : MatrixMap D D')
    {s : ∀ (_ : H) i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
    {s' : ∀ (_ : H) i, SubInstrument (spec.In i × D') (spec.Out i × D') (spec.Result i)}
    (hs : ∀ h i r, (s' h i).branch r ∘ₗ V.amplifyLeft (spec.In i) =
      V.amplifyLeft (spec.Out i) ∘ₗ (s h i).branch r)
    (x : QuantumComp L spec Z A) (h : H) (n : ℕ) :
    DSubInstrument.Intertwines (V.amplifyLeft A)
      (fun a : QueryArrival spec H => V.amplifyLeft a.input)
      (QuantumComp.rankPrefix D select localHistory queryHistory (fun o _ => (I o).frame D)
        (fun i E e h => (QuantumRuntime.mk D σ (s h)).queryStep i E e) x h n)
      (QuantumComp.rankPrefix D' select localHistory queryHistory (fun o _ => (I o).frame D')
        (fun i E e h => (QuantumRuntime.mk D' σ' (s' h)).queryStep i E e) x h n) :=
  QuantumComp.rankPrefix_intertwines select localHistory queryHistory V _ _ _ _
    (fun o _ => DSubInstrument.Intertwines.frame_amplifyLeft (I o) V)
    (fun i E e h => intertwines_queryStep (R₁ := QuantumRuntime.mk D σ (s h))
      (R₂ := QuantumRuntime.mk D' σ' (s' h)) (V := V) (fun r => hs h i r) E e) x h n

/-- The input of a call commutes with a map `id ⊗ V` on the runtime register. -/
theorem callInput_comp_amplifyLeft {B J E R S : Type*} [Fintype B] [Fintype J] [Fintype E]
    [DecidableEq B] [DecidableEq J] [DecidableEq E] [Fintype R] [DecidableEq R] [Fintype S]
    [DecidableEq S] (ℓ : B ≃ J × E) (V : MatrixMap R S) :
    callInput ℓ S ∘ₗ V.amplifyLeft B = V.amplifyLeft J ∘ₗ callInput ℓ R := by
  rw [callInput, callInput, LinearMap.comp_assoc, intertwines_relabel_queryEquivIn V ℓ (),
    ← LinearMap.comp_assoc, MatrixMap.traceRight_comp_amplify, LinearMap.comp_assoc]

end QuantumRuntime

end Quantum
