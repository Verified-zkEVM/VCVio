/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.Quantum.Comp.Runtime
public import VCVio.Quantum.Comp.QueryBound

/-!
# Adaptive prefixes before selected oracle calls

The prefix instrument reports the incoming register and classical history of the
selected call. Its branch maps retain the full unnormalized state. Local steps
and unselected calls do not advance the selected-call rank.

If release is monotone in the classical history, local equality on surviving
transitions suffices for equality at every history where a value is still hidden.
-/

public section

open IPFunctor

namespace Quantum

universe u v u₁ v₁ w z

/-- An arrival at a query, with the history, the input register and its exposed port. -/
structure QueryArrival (spec : QuantumOracleSpec.{u₁, v₁}) (H : Type z) where
  /-- The history before the query. -/
  history : H
  /-- The whole program register at this point. -/
  input : QReg
  /-- The selected query port. -/
  port : spec.Port
  /-- The part of the program register carried through the call. -/
  rest : QReg
  /-- The factor of the register exposed to the call. -/
  expose : input ≃ spec.In port × rest

namespace QuantumComp

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {X : QReg → Type w}
  {H : Type z} {A : QReg} (D : QReg)

/-- A prefix instrument reporting the full incoming state at each query arrival. -/
abbrev ArrivalInstrument (A D : QReg) :=
  DSubInstrument (A × D) (QueryArrival spec H) (fun a => a.input × D)

variable (selected : spec.Port → Bool)
  (localHistory : ∀ {A : QReg} (o : L.Op A), L.Outcome o → H → H)
  (queryHistory : ∀ i, spec.Result i → H → H)

variable (localStep : ∀ {A : QReg} (o : L.Op A), H →
    DSubInstrument (A × D) (L.Outcome o) (fun b => L.next o b × D))
  (queryStep : ∀ {A : QReg} (i : spec.Port) (E : QReg), (A ≃ spec.In i × E) → H →
    SubInstrument (A × D) ((spec.Out i × E) × D) (spec.Result i))

/-- Stop immediately before the call of the given rank among selected ports, with rank
zero denoting the first such call. A path ending earlier contributes no mass. -/
noncomputable def rankPrefix (x : QuantumComp L spec X A) :
    H → ℕ → ArrivalInstrument (spec := spec) (H := H) A D :=
  IFreeM.fold (P := QuantumComp.toIPFunctor L spec)
    (D := fun A => H → ℕ → ArrivalInstrument (spec := spec) (H := H) A D)
    (fun _ _ _ _ => DSubInstrument.fail)
    (fun A cmd next => match cmd with
      | .prim o => fun h n =>
        (localStep o h).bind fun b => next (ULift.up b) (localHistory o b h) n
      | .query i E e => fun h n =>
        if selected i && n == 0 then
          DSubInstrument.ret (fun a : QueryArrival spec H => a.input × D) ⟨h, A, i, E, e⟩
        else
          DSubInstrument.bind (queryStep i E e h) fun r =>
            next (ULift.up r) (queryHistory i r h) (n - (selected i).toNat)) x

/-- A bind has a zero branch when all its continuations do. -/
private theorem branch_bind_eq_zero {ι κ : Type*} {S : Type*} [Fintype S] {B : ι → Type*}
    [∀ b, Fintype (B b)] {C : κ → Type*} [∀ c, Fintype (C c)] (p : DSubInstrument S ι B)
    {q : ∀ b, DSubInstrument (B b) κ C} {c : κ} (h : ∀ b, (q b).branch c = 0) :
    (p.bind q).branch c = 0 :=
  LinearMap.ext fun M ↦ by simp [DSubInstrument.branch_bind_apply, h]

/-- Two binds have the same branch when their steps agree outcome by outcome. -/
private theorem branch_bind_congr {ι κ : Type*} {S : Type*} [Fintype S] {B : ι → Type*}
    [∀ b, Fintype (B b)] {C : κ → Type*} [∀ c, Fintype (C c)] {p p' : DSubInstrument S ι B}
    {q q' : ∀ b, DSubInstrument (B b) κ C} {c : κ}
    (h : ∀ b, (q b).branch c ∘ₗ p.branch b = (q' b).branch c ∘ₗ p'.branch b) :
    (p.bind q).branch c = (p'.bind q').branch c := by
  ext1 M
  rw [DSubInstrument.branch_bind_apply, DSubInstrument.branch_bind_apply]
  exact tsum_congr fun b ↦ LinearMap.congr_fun (h b) M

/-- A finished path makes no further arrival. -/
theorem rankPrefix_pure (y : X A) (h : H) (n : ℕ) :
    rankPrefix D selected localHistory queryHistory localStep queryStep
      (QuantumComp.pure y) h n = DSubInstrument.fail := by
  unfold rankPrefix
  rfl

/-- A local outcome extends the history without spending selected-call rank. -/
theorem rankPrefix_primBind (o : L.Op A)
    (k : (b : L.Outcome o) → QuantumComp L spec X (L.next o b)) (h : H) (n : ℕ) :
    rankPrefix D selected localHistory queryHistory localStep queryStep
        (QuantumComp.primBind o k) h n =
      (localStep o h).bind fun b =>
        rankPrefix D selected localHistory queryHistory localStep queryStep
          (k b) (localHistory o b h) n := by
  unfold rankPrefix
  rfl

/-- The selected call at rank zero reports its incoming state. Other queries advance
the history, lowering the rank only for selected calls. -/
theorem rankPrefix_queryBind (i : spec.Port) (E : QReg) (e : A ≃ spec.In i × E)
    (k : spec.Result i → QuantumComp L spec X (QReg.of (spec.Out i × E))) (h : H) (n : ℕ) :
    rankPrefix D selected localHistory queryHistory localStep queryStep
        (QuantumComp.queryBind i E e k) h n =
      if selected i && n == 0 then
        DSubInstrument.ret (fun a : QueryArrival spec H => a.input × D) ⟨h, A, i, E, e⟩
      else
        DSubInstrument.bind (queryStep i E e h) fun r =>
          rankPrefix D selected localHistory queryHistory localStep queryStep
            (k r) (queryHistory i r h) (n - (selected i).toNat) := by
  unfold rankPrefix
  rfl

/-- The complete first-arrival instrument depends only on the steps executed before
the first selected call. The selected call itself may have different semantics. -/
theorem rankPrefix_zero_eq_of_agree
    (other : ∀ {A : QReg} (i : spec.Port) (E : QReg), (A ≃ spec.In i × E) → H →
      SubInstrument (A × D) ((spec.Out i × E) × D) (spec.Result i))
    (agree : ∀ {A : QReg} i (E : QReg) (e : A ≃ spec.In i × E) h, selected i = false →
      queryStep i E e h = other i E e h)
    (x : QuantumComp L spec X A) (h : H) :
    rankPrefix D selected localHistory queryHistory localStep queryStep x h 0 =
      rankPrefix D selected localHistory queryHistory localStep other x h 0 := by
  induction x using QuantumComp.inductionOn generalizing h with
  | pure _ y => rw [rankPrefix_pure, rankPrefix_pure]
  | primBind A o k ih =>
    rw [rankPrefix_primBind, rankPrefix_primBind]
    simp_rw [ih]
  | queryBind A i E e k ih =>
    rw [rankPrefix_queryBind, rankPrefix_queryBind]
    cases hi : selected i with
    | false => simp only [Bool.false_and, Bool.false_eq_true, ite_false, Nat.zero_sub, ih,
        agree i E e h hi]
    | true => simp

/-- A rank at or beyond a syntactic single-port budget has an empty arrival instrument,
including on paths whose intervening local steps or other ports have arbitrary outcomes. -/
theorem rankPrefix_eq_fail_of_queryBoundAt (port : spec.Port)
    (selects : ∀ i, selected i = true ↔ i = port)
    (x : QuantumComp L spec X A) (h : H) {q n : ℕ} (bound : x.IsQueryBoundAt port q)
    (past : q ≤ n) :
    rankPrefix D selected localHistory queryHistory localStep queryStep x h n =
      DSubInstrument.fail := by
  induction x using QuantumComp.inductionOn generalizing h q n with
  | pure _ _ => exact rankPrefix_pure ..
  | primBind A o k ih =>
    rw [isQueryBoundAt_primBind_iff] at bound
    rw [rankPrefix_primBind]
    simp_rw [ih _ _ (bound _) past]
    exact DSubInstrument.bind_fail _
  | queryBind A i E e k ih =>
    rw [isQueryBoundAt_queryBind_iff] at bound
    rw [rankPrefix_queryBind]
    by_cases hi : i = port
    · obtain ⟨hq, hk⟩ := bound.1 hi
      have hn : n ≠ 0 := by omega
      simp only [(selects i).2 hi, Bool.true_and, beq_iff_eq, hn, Bool.toNat_true, ite_false]
      simp_rw [ih _ _ (hk _) (Nat.sub_le_sub_right past 1)]
      exact DSubInstrument.bind_fail _
    · have hsel : selected i = false := Bool.eq_false_iff.mpr fun ht => hi ((selects i).1 ht)
      simp only [hsel, Bool.false_and, Bool.false_eq_true, ite_false, Bool.toNat_false,
        Nat.sub_zero]
      simp_rw [ih _ _ (bound.2 hi _) past]
      exact DSubInstrument.bind_fail _

/-- A prefix from a released history has zero branch map at every still-hidden
arrival, when extending a released history preserves release. -/
theorem rankPrefix_branch_eq_zero_of_released
    (live : H → Prop)
    (hlocal : ∀ {A : QReg} (o : L.Op A) b h, live (localHistory o b h) → live h)
    (hquery : ∀ i r h, live (queryHistory i r h) → live h)
    (x : QuantumComp L spec X A) (h : H) (n : ℕ) (a : QueryArrival spec H)
    (hdead : ¬ live h) (halive : live a.history) :
    (rankPrefix D selected localHistory queryHistory localStep queryStep x h n).branch a = 0 := by
  classical
  induction x using QuantumComp.inductionOn generalizing h n with
  | pure _ y => simp only [rankPrefix_pure, DSubInstrument.branch_fail, Pi.zero_apply]
  | primBind A o k ih =>
    rw [rankPrefix_primBind]
    exact branch_bind_eq_zero _ fun b ↦ ih b _ _ fun hb ↦ hdead (hlocal o b h hb)
  | queryBind A i E e k ih =>
    rw [rankPrefix_queryBind]
    split
    · refine DSubInstrument.branch_ret_of_ne _ ?_
      rintro rfl
      exact hdead halive
    · exact branch_bind_eq_zero _ fun r ↦ ih r _ _ fun hr ↦ hdead (hquery i r h hr)

/-- Two interpretations that agree on still-hidden transitions have equal full branch
maps at each unopened arrival. Steps that first release the coordinate may differ. -/
theorem rankPrefix_branch_eq_of_hidden
    (localStep' : ∀ {A : QReg} (o : L.Op A), H →
      DSubInstrument (A × D) (L.Outcome o) (fun b => L.next o b × D))
    (queryStep' : ∀ {A : QReg} (i : spec.Port) (E : QReg), (A ≃ spec.In i × E) → H →
      SubInstrument (A × D) ((spec.Out i × E) × D) (spec.Result i))
    (live : H → Prop)
    (hlocal : ∀ {A : QReg} (o : L.Op A) b h, live (localHistory o b h) → live h)
    (hquery : ∀ i r h, live (queryHistory i r h) → live h)
    (hl : ∀ {A : QReg} (o : L.Op A) b h, live (localHistory o b h) →
      (localStep o h).branch b = (localStep' o h).branch b)
    (hq : ∀ {A : QReg} (i : spec.Port) (E : QReg) (e : A ≃ spec.In i × E) r h,
      live (queryHistory i r h) → (queryStep i E e h).branch r = (queryStep' i E e h).branch r)
    (x : QuantumComp L spec X A) (h : H) (n : ℕ) (a : QueryArrival spec H)
    (ha : live a.history) :
    (rankPrefix D selected localHistory queryHistory localStep queryStep x h n).branch a =
      (rankPrefix D selected localHistory queryHistory localStep' queryStep' x h n).branch a := by
  classical
  induction x using QuantumComp.inductionOn generalizing h n with
  | pure _ y => rw [rankPrefix_pure, rankPrefix_pure]
  | primBind A o k ih =>
    rw [rankPrefix_primBind, rankPrefix_primBind]
    refine branch_bind_congr fun b ↦ ?_
    by_cases hb : live (localHistory o b h)
    · rw [ih, hl _ _ _ hb]
    · simp only [rankPrefix_branch_eq_zero_of_released (live := live) (hlocal := hlocal)
        (hquery := hquery) (hdead := hb) (halive := ha), LinearMap.zero_comp]
  | queryBind A i E e k ih =>
    rw [rankPrefix_queryBind, rankPrefix_queryBind]
    split
    · rfl
    · refine branch_bind_congr fun r ↦ ?_
      by_cases hr : live (queryHistory i r h)
      · rw [ih, hq _ _ _ _ _ hr]
      · simp only [rankPrefix_branch_eq_zero_of_released (live := live) (hlocal := hlocal)
          (hquery := hquery) (hdead := hr) (halive := ha), LinearMap.zero_comp]

end QuantumComp
end Quantum
