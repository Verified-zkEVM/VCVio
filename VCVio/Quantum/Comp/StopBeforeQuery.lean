/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.Quantum.Comp.ChargeWeight
public import VCVio.Quantum.Comp.HistoryEventHybrid
import all VCVio.Quantum.Comp.HistoryEventHybrid

/-!
# Stopping before a query

A history-dependent stopping rule returns a distinguished leaf before a selected
query. Its branch retains the incoming state, including the mass of paths whose
original continuations would lose trace. The surviving prefixes use the original
steps and history updates.
-/

public section

open IPFunctor Matrix
open scoped ENNReal ComplexOrder

namespace Quantum.QuantumComp

universe u v u₁ v₁ w z

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {Z : QReg → Type w}
  {H : Type z} {A : QReg}
  (localHistory : ∀ {A : QReg} (o : L.Op A), L.Outcome o → H → H)
  (queryHistory : ∀ i, spec.Result i → H → H)
  (stop : spec.Port → H → Bool)

/-- Stop before the first query whose port and incoming history satisfy `stop`. -/
def stopBeforeQuery (x : QuantumComp L spec Z A) (h : H) :
    QuantumComp L spec (fun B => Z B ⊕ Unit) A :=
  IFreeM.fold (P := toIPFunctor L spec)
    (D := fun B => H → QuantumComp L spec (fun C => Z C ⊕ Unit) B)
    (fun _ y _ => QuantumComp.pure (Sum.inl y))
    (fun _ cmd next h => match cmd with
      | .prim o => QuantumComp.primBind o fun b => next (ULift.up b) (localHistory o b h)
      | .query i E e =>
        if stop i h then QuantumComp.pure (Sum.inr ())
        else QuantumComp.queryBind i E e fun r => next (ULift.up r) (queryHistory i r h)) x h

/-- Returning produces an ordinary leaf. -/
@[simp]
theorem stopBeforeQuery_pure (y : Z A) (h : H) :
    stopBeforeQuery localHistory queryHistory stop (QuantumComp.pure y) h =
      QuantumComp.pure (Sum.inl y) := by
  unfold stopBeforeQuery
  rfl

/-- Local operations preserve the stopping rule and thread the history. -/
@[simp]
theorem stopBeforeQuery_primBind (o : L.Op A)
    (k : (b : L.Outcome o) → QuantumComp L spec Z (L.next o b)) (h : H) :
    stopBeforeQuery localHistory queryHistory stop (QuantumComp.primBind o k) h =
      QuantumComp.primBind o fun b =>
        stopBeforeQuery localHistory queryHistory stop (k b) (localHistory o b h) := by
  unfold stopBeforeQuery
  rfl

/-- A triggering query is skipped. The other queries retain their continuations. -/
@[simp]
theorem stopBeforeQuery_queryBind (i : spec.Port) (E : QReg) (e : A ≃ spec.In i × E)
    (k : spec.Result i → QuantumComp L spec Z (QReg.of (spec.Out i × E))) (h : H) :
    stopBeforeQuery localHistory queryHistory stop (QuantumComp.queryBind i E e k) h =
      if stop i h then QuantumComp.pure (Sum.inr ())
      else QuantumComp.queryBind i E e fun r =>
        stopBeforeQuery localHistory queryHistory stop (k r) (queryHistory i r h) := by
  unfold stopBeforeQuery
  rfl

/-- Stopping before a query preserves every syntactic per-port query bound. -/
theorem IsQueryBoundAt.stopBeforeQuery {x : QuantumComp L spec Z A} {i : spec.Port} {n : ℕ}
    (hx : x.IsQueryBoundAt i n) (h : H) :
    (x.stopBeforeQuery localHistory queryHistory stop h).IsQueryBoundAt i n := by
  induction x using QuantumComp.inductionOn generalizing h n with
  | pure A y => exact isQueryBoundAt_pure ..
  | primBind A o k ih =>
    rw [stopBeforeQuery_primBind, isQueryBoundAt_primBind_iff]
    exact fun b => ih b ((isQueryBoundAt_primBind_iff ..).mp hx b) _
  | queryBind A j E e k ih =>
    rw [stopBeforeQuery_queryBind]
    split
    · exact isQueryBoundAt_pure ..
    · rw [isQueryBoundAt_queryBind_iff] at hx ⊢
      exact ⟨fun he => ⟨(hx.1 he).1, fun r => ih r ((hx.1 he).2 r) _⟩,
        fun hn r => ih r (hx.2 hn r) _⟩

variable (D : QReg)
  (localStep : ∀ {A : QReg} (o : L.Op A), H →
    DSubInstrument (A × D) (L.Outcome o) (fun b => L.next o b × D))
  (queryStep : ∀ {A : QReg} (i : spec.Port) (E : QReg), (A ≃ spec.In i × E) → H →
    SubInstrument (A × D) ((spec.Out i × E) × D) (spec.Result i))

/-- A triggering port returns the incoming state without executing the call. -/
theorem runWithHistory_stopBeforeQuery_queryBind (i : spec.Port) (E : QReg)
    (e : A ≃ spec.In i × E)
    (k : spec.Result i → QuantumComp L spec Z (QReg.of (spec.Out i × E))) (h : H) :
    runWithHistory D localHistory queryHistory localStep queryStep
        ((QuantumComp.queryBind i E e k).stopBeforeQuery localHistory queryHistory stop h) h =
      if stop i h then
        DSubInstrument.ret (fun b : H × (Σ B : QReg, Z B ⊕ Unit) => b.2.1 × D)
          (h, ⟨A, Sum.inr ()⟩)
      else DSubInstrument.bind (queryStep i E e h) fun r =>
        runWithHistory D localHistory queryHistory localStep queryStep
          ((k r).stopBeforeQuery localHistory queryHistory stop (queryHistory i r h))
            (queryHistory i r h) := by
  rw [stopBeforeQuery_queryBind]
  split
  · exact runWithHistory_pure_eq ..
  · exact runWithHistory_queryBind ..

/-- With common local steps and history updates, two stopped runs have the same
terminal instrument when their query steps agree wherever the stop predicate is false. -/
theorem runWithHistory_stopBeforeQuery_eq_of_agree
    {queryStep₀ queryStep₁ : ∀ {A : QReg} (i : spec.Port) (E : QReg),
      (A ≃ spec.In i × E) → H →
        SubInstrument (A × D) ((spec.Out i × E) × D) (spec.Result i)}
    (agree : ∀ {B : QReg} (i : spec.Port) (E : QReg) (e : B ≃ spec.In i × E) h,
      stop i h = false → queryStep₀ i E e h = queryStep₁ i E e h)
    (x : QuantumComp L spec Z A) (h : H) :
    let y := x.stopBeforeQuery localHistory queryHistory stop h
    runWithHistory D localHistory queryHistory localStep queryStep₀ y h =
      runWithHistory D localHistory queryHistory localStep queryStep₁ y h := by
  induction x using QuantumComp.inductionOn generalizing h with
  | pure B y =>
    simp only [stopBeforeQuery_pure, runWithHistory_pure_eq]
  | primBind B o k ih =>
    simp only [stopBeforeQuery_primBind, runWithHistory_primBind, ih]
  | queryBind B i E e k ih =>
    simp only [runWithHistory_stopBeforeQuery_queryBind]
    by_cases hs : stop i h
    · simp only [hs, ite_true]
    · have hstop : stop i h = false := Bool.eq_false_of_not_eq_true hs
      simp only [hstop, Bool.false_eq_true, ite_false, agree i E e h hstop, ih]

private theorem branch_bind_sub_posSemidef {P : Type*} [Fintype P] {K C : Type*}
    {B : K → Type*} {T : C → Type*} [∀ b, Fintype (B b)] [∀ c, Fintype (T c)]
    (p : DSubInstrument P K B) (f g : ∀ b, DSubInstrument (B b) C T)
    (c : C) (ρ : Matrix P P ℂ)
    (h : ∀ b, ((f b).branch c (p.branch b ρ) - (g b).branch c (p.branch b ρ)).PosSemidef) :
    ((p.bind f).branch c ρ - (p.bind g).branch c ρ).PosSemidef := by
  have hf : Summable (fun b => (f b).branch c (p.branch b ρ)) :=
    (p.isCPTNIFamily.comp_eval (fun b => (f b).isCPTNIFamily) c).summable_apply ρ
  have hg : Summable (fun b => (g b).branch c (p.branch b ρ)) :=
    (p.isCPTNIFamily.comp_eval (fun b => (g b).isCPTNIFamily) c).summable_apply ρ
  rw [DSubInstrument.branch_bind_apply, DSubInstrument.branch_bind_apply,
    ← Summable.tsum_sub hf hg]
  exact Matrix.PosSemidef.tsum h

/-- At every selected-call arrival the original prefix contains the entire surviving
state of the stopped prefix. Their difference is positive semidefinite, even when
several execution paths share one arrival. -/
theorem rankPrefix_sub_stopBeforeQuery_posSemidef (selected : spec.Port → Bool)
    (x : QuantumComp L spec Z A) (h : H) (n : ℕ) (a : QueryArrival spec H)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) :
    ((rankPrefix D selected localHistory queryHistory localStep queryStep x h n).branch a ρ -
      (rankPrefix D selected localHistory queryHistory localStep queryStep
        (x.stopBeforeQuery localHistory queryHistory stop h) h n).branch a ρ).PosSemidef := by
  induction x using QuantumComp.inductionOn generalizing h n with
  | pure A y => simp [rankPrefix_pure, Matrix.PosSemidef.zero]
  | primBind A o k ih =>
    rw [stopBeforeQuery_primBind, rankPrefix_primBind, rankPrefix_primBind]
    exact branch_bind_sub_posSemidef _ _ _ _ _ fun b =>
      ih b _ _ ((localStep o h).posSemidef_branch_apply b hρ)
  | queryBind A i E e k ih =>
    rw [stopBeforeQuery_queryBind]
    split
    · simp only [rankPrefix_pure, DSubInstrument.branch_fail, Pi.zero_apply,
        LinearMap.zero_apply, sub_zero]
      exact (rankPrefix D selected localHistory queryHistory localStep queryStep
        (QuantumComp.queryBind i E e k) h n).posSemidef_branch_apply a hρ
    · rw [rankPrefix_queryBind, rankPrefix_queryBind]
      split
      · rw [sub_self]
        exact Matrix.PosSemidef.zero
      · exact branch_bind_sub_posSemidef (queryStep i E e h) _ _ a ρ fun r =>
          ih r _ _ ((queryStep i E e h).posSemidef_branch_apply r hρ)
/-- A stopped leaf is accepted and an ordinary leaf retains the original decision. -/
def acceptStopped (accept : H × (Σ B, Z B) → Bool)
    (b : H × (Σ B, Z B ⊕ Unit)) : Bool :=
  match b.2.2 with
  | .inl z => accept (b.1, ⟨b.2.1, z⟩)
  | .inr _ => true

/-- An ordinary leaf keeps the original decision. -/
@[simp] theorem acceptStopped_inl (accept : H × (Σ B, Z B) → Bool) (h : H) (B : QReg) (z : Z B) :
    acceptStopped accept (h, ⟨B, .inl z⟩) = accept (h, ⟨B, z⟩) := by
  simp [acceptStopped]

/-- A stopped leaf is accepted. -/
@[simp] theorem acceptStopped_inr (accept : H × (Σ B, Z B) → Bool) (h : H) (B : QReg)
    (u : Unit) : acceptStopped accept (h, ⟨B, .inr u⟩) = true := by
  simp [acceptStopped]

/-- Accepting at the stopping point bounds the original terminal event, even when the
original continuation after that point loses mass. -/
theorem historyEventMass_le_stopBeforeQuery (accept : H × (Σ B, Z B) → Bool)
    (x : QuantumComp L spec Z A) (h : H) {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) :
    historyEventMass localHistory queryHistory D localStep queryStep accept x h ρ ≤
      historyEventMass localHistory queryHistory D localStep queryStep (acceptStopped accept)
        (x.stopBeforeQuery localHistory queryHistory stop h) h ρ := by
  induction x using QuantumComp.inductionOn generalizing h with
  | pure A y =>
    rw [historyEventMass, historyEventMass, stopBeforeQuery_pure,
      runWithHistory_pure_eq, runWithHistory_pure_eq,
      DSubInstrument.branchWeight_ret _ _ (fun b => acceptedTrace_zero (accept b)),
      DSubInstrument.branchWeight_ret _ _ (fun b => acceptedTrace_zero (acceptStopped accept b))]
    exact le_rfl
  | primBind A o k ih =>
    rw [historyEventMass, historyEventMass, stopBeforeQuery_primBind,
      runWithHistory_primBind, runWithHistory_primBind,
      DSubInstrument.branchWeight_bind _ _ _ (fun b => acceptedTrace_tsum (accept b)) hρ,
      DSubInstrument.branchWeight_bind _ _ _ (fun b => acceptedTrace_tsum (acceptStopped accept b))
        hρ]
    exact tsum_le_tsum fun b => ih b _ ((localStep o h).posSemidef_branch_apply b hρ)
  | queryBind A i E e k ih =>
    rw [historyEventMass, historyEventMass, runWithHistory_stopBeforeQuery_queryBind]
    split
    · rw [DSubInstrument.branchWeight_ret _ _
        (fun b => acceptedTrace_zero (acceptStopped accept b))]
      change _ ≤ ENNReal.ofReal ρ.trace.re
      rw [DSubInstrument.branchWeight_eq_tsum]
      refine (tsum_le_tsum fun b => ?_).trans
        ((runWithHistory D localHistory queryHistory localStep queryStep
          (QuantumComp.queryBind i E e k) h).isCPTNIFamily.tsum_ofReal_trace_re_le hρ)
      change acceptedTrace (accept b) _ ≤ ENNReal.ofReal _
      cases accept b <;> simp [acceptedTrace]
    · rw [runWithHistory_queryBind,
        DSubInstrument.branchWeight_bind _ _ _ (fun b => acceptedTrace_tsum (accept b)) hρ,
        DSubInstrument.branchWeight_bind _ _
          _ (fun b => acceptedTrace_tsum (acceptStopped accept b)) hρ]
      exact tsum_le_tsum fun r => ih r _ ((queryStep i E e h).posSemidef_branch_apply r hρ)

/-- Only ordinary leaves can satisfy the original terminal decision. -/
def acceptUnstopped (accept : H × (Σ B, Z B) → Bool)
    (b : H × (Σ B, Z B ⊕ Unit)) : Bool :=
  match b.2.2 with
  | .inl z => accept (b.1, ⟨b.2.1, z⟩)
  | .inr _ => false

/-- Total mass arriving at the first query that satisfies the stopping rule. -/
noncomputable def stopMass (x : QuantumComp L spec Z A) (h : H)
    (ρ : Matrix (A × D) (A × D) ℂ) : ℝ≥0∞ :=
  historyEventMass localHistory queryHistory D localStep queryStep (fun b => b.2.2.isRight)
    (x.stopBeforeQuery localHistory queryHistory stop h) h ρ

/-- The enlarged event is the disjoint union of first-stop leaves and accepted
ordinary leaves. -/
theorem historyEventMass_acceptStopped_eq_add (accept : H × (Σ B, Z B) → Bool)
    (x : QuantumComp L spec Z A) (h : H) (ρ : Matrix (A × D) (A × D) ℂ) :
    historyEventMass localHistory queryHistory D localStep queryStep (acceptStopped accept)
        (x.stopBeforeQuery localHistory queryHistory stop h) h ρ =
      stopMass localHistory queryHistory stop D localStep queryStep x h ρ +
      historyEventMass localHistory queryHistory D localStep queryStep (acceptUnstopped accept)
        (x.stopBeforeQuery localHistory queryHistory stop h) h ρ := by
  unfold stopMass historyEventMass
  simp only [DSubInstrument.branchWeight_eq_tsum]
  rw [← tsum_add]
  apply tsum_congr
  rintro ⟨history, B, z | ⟨⟩⟩
  · simp [acceptStopped, acceptUnstopped, acceptedTrace]
    rfl
  · simp [acceptStopped, acceptUnstopped, acceptedTrace]

/-- The event mass arriving at a query rank in the original execution. -/
noncomputable def rankEventMass (selected : spec.Port → Bool)
    (accept : QueryArrival spec H → Bool) (x : QuantumComp L spec Z A)
    (h : H) (ρ : Matrix (A × D) (A × D) ℂ) (rank : ℕ) : ℝ≥0∞ :=
  (rankPrefix D selected localHistory queryHistory localStep queryStep x h rank).branchWeight
    (fun a => acceptedTrace (accept a)) ρ

private theorem rankEventMass_primBind (selected : spec.Port → Bool)
    (accept : QueryArrival spec H → Bool)
    (o : L.Op A) (k : (b : L.Outcome o) → QuantumComp L spec Z (L.next o b))
    (h : H) {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) (n : ℕ) :
    rankEventMass localHistory queryHistory D localStep queryStep selected accept
      (QuantumComp.primBind o k) h ρ n =
      ∑' b, rankEventMass localHistory queryHistory D localStep queryStep selected accept
        (k b) (localHistory o b h) ((localStep o h).branch b ρ) n := by
  unfold rankEventMass
  rw [rankPrefix_primBind, DSubInstrument.branchWeight_bind _ _ _
    (fun a => acceptedTrace_tsum (accept a)) hρ]

private theorem rankEventMass_queryBind (selected : spec.Port → Bool)
    (accept : QueryArrival spec H → Bool) (i : spec.Port)
    (E : QReg) (e : A ≃ spec.In i × E)
    (k : spec.Result i → QuantumComp L spec Z (QReg.of (spec.Out i × E)))
    (h : H) {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) (n : ℕ) :
    rankEventMass localHistory queryHistory D localStep queryStep selected accept
      (QuantumComp.queryBind i E e k) h ρ n =
        if selected i && n == 0 then acceptedTrace (accept ⟨h, A, i, E, e⟩) ρ
        else ∑' r, rankEventMass localHistory queryHistory D localStep queryStep selected accept
          (k r) (queryHistory i r h) ((queryStep i E e h).branch r ρ)
          (n - (selected i).toNat) := by
  unfold rankEventMass
  rw [rankPrefix_queryBind]
  split
  · exact DSubInstrument.branchWeight_ret _ _ (fun a => acceptedTrace_zero (accept a)) _
  · exact DSubInstrument.branchWeight_bind _ _ _
      (fun a => acceptedTrace_tsum (accept a)) hρ

/-- First-stop mass is bounded by the total triggering mass of the original run.
Each selected query rank is charged before the call and its continuation. -/
theorem stopMass_le_tsum_rankEventMass (selected : spec.Port → Bool)
    (selected_of_stop : ∀ i h, stop i h = true → selected i = true)
    (x : QuantumComp L spec Z A) (h : H) {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) :
    stopMass localHistory queryHistory stop D localStep queryStep x h ρ ≤
      ∑' n, rankEventMass localHistory queryHistory D localStep queryStep selected
        (fun a => stop a.port a.history) x h ρ n := by
  induction x using QuantumComp.inductionOn generalizing h with
  | pure A y =>
    rw [stopMass, historyEventMass, stopBeforeQuery_pure, runWithHistory_pure_eq,
      DSubInstrument.branchWeight_ret _ _
        (fun b : H × (Σ B, Z B ⊕ Unit) => acceptedTrace_zero b.2.2.isRight)]
    exact zero_le
  | primBind A o k ih =>
    rw [stopMass, historyEventMass, stopBeforeQuery_primBind, runWithHistory_primBind,
      DSubInstrument.branchWeight_bind _ _ _ (fun b => acceptedTrace_tsum b.2.2.isRight) hρ]
    simp_rw [rankEventMass_primBind localHistory queryHistory D localStep queryStep
      selected _ o k h hρ]
    rw [tsum_comm]
    exact tsum_le_tsum fun b => ih b _ ((localStep o h).posSemidef_branch_apply b hρ)
  | queryBind A i E e k ih =>
    rw [stopMass, historyEventMass, runWithHistory_stopBeforeQuery_queryBind]
    simp_rw [rankEventMass_queryBind localHistory queryHistory D localStep queryStep
      selected _ i E e k h hρ]
    by_cases hit : stop i h = true
    · have hs := selected_of_stop i h hit
      rw [ite_eq_left hit,
        DSubInstrument.branchWeight_ret _ _
          (fun b : H × (Σ B, Z B ⊕ Unit) => acceptedTrace_zero b.2.2.isRight)]
      conv_rhs => rw [tsum_eq_zero_add' CompleteLattice.summable]
      simp only [hs, Bool.true_and, beq_self_eq_true, ite_true]
      change ENNReal.ofReal ρ.trace.re ≤ acceptedTrace (stop i h) ρ + _
      simpa only [hit, acceptedTrace, ite_true] using
        (le_self_add : ENNReal.ofReal ρ.trace.re ≤ ENNReal.ofReal ρ.trace.re + _)
    · rw [ite_eq_right hit, DSubInstrument.branchWeight_bind _ _ _
        (fun b => acceptedTrace_tsum b.2.2.isRight) hρ]
      cases hs : selected i with
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ite_false, Bool.toNat_false, Nat.sub_zero]
        rw [tsum_comm]
        exact tsum_le_tsum fun r => ih r _ ((queryStep i E e h).posSemidef_branch_apply r hρ)
      | true =>
        conv_rhs => rw [tsum_eq_zero_add' CompleteLattice.summable]
        simp only [Bool.true_and, beq_self_eq_true, ite_true, Nat.succ_ne_zero, beq_iff_eq,
          ite_false, Bool.toNat_true, Nat.succ_sub_one]
        have hz : acceptedTrace (stop i h) ρ = 0 := by simp [acceptedTrace, hit]
        rw [hz, zero_add, tsum_comm]
        exact tsum_le_tsum fun r => ih r _ ((queryStep i E e h).posSemidef_branch_apply r hρ)

/-- Preserving the ordinary terminal decision and rejecting stopped leaves gives at
most the original terminal event mass. -/
theorem historyEventMass_acceptUnstopped_le (accept : H × (Σ B, Z B) → Bool)
    (x : QuantumComp L spec Z A) (h : H) {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) :
    historyEventMass localHistory queryHistory D localStep queryStep (acceptUnstopped accept)
      (x.stopBeforeQuery localHistory queryHistory stop h) h ρ ≤
      historyEventMass localHistory queryHistory D localStep queryStep accept x h ρ := by
  induction x using QuantumComp.inductionOn generalizing h with
  | pure A y =>
    rw [historyEventMass, historyEventMass, stopBeforeQuery_pure,
      runWithHistory_pure_eq, runWithHistory_pure_eq,
      DSubInstrument.branchWeight_ret _ _ (fun b => acceptedTrace_zero (acceptUnstopped accept b)),
      DSubInstrument.branchWeight_ret _ _ (fun b => acceptedTrace_zero (accept b))]
    exact le_rfl
  | primBind A o k ih =>
    rw [historyEventMass, historyEventMass, stopBeforeQuery_primBind,
      runWithHistory_primBind, runWithHistory_primBind,
      DSubInstrument.branchWeight_bind _ _ _ (fun b =>
        acceptedTrace_tsum (acceptUnstopped accept b)) hρ,
      DSubInstrument.branchWeight_bind _ _ _ (fun b => acceptedTrace_tsum (accept b)) hρ]
    exact tsum_le_tsum fun b => ih b _ ((localStep o h).posSemidef_branch_apply b hρ)
  | queryBind A i E e k ih =>
    rw [historyEventMass, historyEventMass, runWithHistory_stopBeforeQuery_queryBind]
    split
    · rw [DSubInstrument.branchWeight_ret _ _
        (fun b => acceptedTrace_zero (acceptUnstopped accept b))]
      exact zero_le
    · rw [runWithHistory_queryBind,
        DSubInstrument.branchWeight_bind _ _ _
          (fun b => acceptedTrace_tsum (acceptUnstopped accept b)) hρ,
        DSubInstrument.branchWeight_bind _ _ _ (fun b => acceptedTrace_tsum (accept b)) hρ]
      exact tsum_le_tsum fun r => ih r _ ((queryStep i E e h).posSemidef_branch_apply r hρ)

/-- A Boolean port charge counts all selected calls along each path. No prefix can
arrive at a selected rank at or beyond that budget. -/
theorem rankPrefix_eq_fail_of_queryChargeBound (selected : spec.Port → Bool)
    (x : QuantumComp L spec Z A) (h : H) {q n : ℕ}
    (bound : x.IsQueryChargeBound (fun i => (selected i).toNat) q) (past : q ≤ n) :
    rankPrefix D selected localHistory queryHistory localStep queryStep x h n =
      DSubInstrument.fail := by
  induction x using QuantumComp.inductionOn generalizing h q n with
  | pure _ _ => exact rankPrefix_pure ..
  | primBind A o k ih =>
    rw [isQueryChargeBound_primBind_iff] at bound
    rw [rankPrefix_primBind]
    simp_rw [ih _ _ (bound _) past]
    exact DSubInstrument.bind_fail _
  | queryBind A i E e k ih =>
    rw [isQueryChargeBound_queryBind_iff] at bound
    have hno : (selected i && n == 0) = false := by
      by_cases hn : n = 0
      · have hq : q = 0 := Nat.eq_zero_of_le_zero (hn ▸ past)
        have hs : selected i = false := by simpa [hq] using bound.1
        simp [hs]
      · simp [hn]
    rw [rankPrefix_queryBind]
    simp only [hno, Bool.false_eq_true, ite_false]
    simp_rw [ih _ _ (bound.2 _) (Nat.sub_le_sub_right past _)]
    exact DSubInstrument.bind_fail _

/-- The executed trigger ranks are bounded by the syntax's total selected-call charge. -/
theorem stopMass_le_sum_rankEventMass_of_isQueryChargeBound (selected : spec.Port → Bool)
    (selected_of_stop : ∀ i h, stop i h = true → selected i = true)
    (x : QuantumComp L spec Z A) (h : H) {ρ : Matrix (A × D) (A × D) ℂ}
    (hρ : ρ.PosSemidef) {q : ℕ} (hx : x.IsQueryChargeBound (fun i => (selected i).toNat) q) :
    stopMass localHistory queryHistory stop D localStep queryStep x h ρ ≤
      ∑ n ∈ Finset.range q,
        rankEventMass localHistory queryHistory D localStep queryStep selected
          (fun a => stop a.port a.history) x h ρ n := by
  refine (stopMass_le_tsum_rankEventMass localHistory queryHistory stop D localStep queryStep
    selected selected_of_stop x h hρ).trans_eq ?_
  apply tsum_eq_sum
  intro n hn
  have hq : q ≤ n := Nat.le_of_not_gt (fun hlt => hn (Finset.mem_range.mpr hlt))
  rw [rankEventMass, rankPrefix_eq_fail_of_queryChargeBound localHistory queryHistory D
    localStep queryStep selected x h hx hq]
  simp [DSubInstrument.branchWeight_eq_tsum, DSubInstrument.branch_fail, acceptedTrace_zero]

/-- When each arrival tests at most one key, summing first-stop mass over candidate keys
costs at most the number of selected calls times the incoming trace. Every key uses the
same original history runtime and initial matrix. -/
private theorem sum_key_stopMass_le {K : Type*} [Fintype K] [DecidableEq K]
    (selected : spec.Port → Bool) (locate : spec.Port → H → Option K)
    (selected_of_locate : ∀ i h k, locate i h = some k → selected i = true)
    (x : QuantumComp L spec Z A) (h : H) {ρ : Matrix (A × D) (A × D) ℂ}
    (hρ : ρ.PosSemidef) {q : ℕ} (hx : x.IsQueryChargeBound (fun i => (selected i).toNat) q) :
    ∑ k, stopMass localHistory queryHistory (fun i h => decide (locate i h = some k)) D
      localStep queryStep x h ρ ≤ (q : ℝ≥0∞) * ENNReal.ofReal ρ.trace.re := by
  classical
  calc
    _ ≤ ∑ k, ∑ n ∈ Finset.range q,
        rankEventMass localHistory queryHistory D localStep queryStep selected
          (fun a => decide (locate a.port a.history = some k)) x h ρ n :=
      Finset.sum_le_sum fun k _ => stopMass_le_sum_rankEventMass_of_isQueryChargeBound
        localHistory queryHistory _ D localStep queryStep selected
        (fun i h hk => selected_of_locate i h k (of_decide_eq_true hk)) x h hρ hx
    _ = ∑ n ∈ Finset.range q, ∑' a : QueryArrival spec H,
        ∑ k, acceptedTrace (decide (locate a.port a.history = some k))
          ((rankPrefix D selected localHistory queryHistory localStep queryStep x h n).branch a
            ρ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n _
      unfold rankEventMass
      simp only [DSubInstrument.branchWeight_eq_tsum]
      rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    _ ≤ ∑ n ∈ Finset.range q, ENNReal.ofReal ρ.trace.re := by
      apply Finset.sum_le_sum
      intro n _
      refine (tsum_le_tsum fun a => ?_).trans
        ((rankPrefix D selected localHistory queryHistory localStep queryStep x h n
          ).isCPTNIFamily.tsum_ofReal_trace_re_le hρ)
      cases locate a.port a.history with
      | none => simp [acceptedTrace]
      | some k => simp [acceptedTrace]
    _ = _ := by simp

/-- For a uniform key independent of the original runtime, the first-stop cost is
at most one key out of the key space per selected call. -/
theorem average_key_stopMass_le {K : Type*} [Fintype K] [DecidableEq K]
    (selected : spec.Port → Bool) (locate : spec.Port → H → Option K)
    (selected_of_locate : ∀ i h k, locate i h = some k → selected i = true)
    (x : QuantumComp L spec Z A) (h : H) {ρ : Matrix (A × D) (A × D) ℂ}
    (hρ : ρ.PosSemidef) {q : ℕ} (hx : x.IsQueryChargeBound (fun i => (selected i).toNat) q) :
    ∑ k, (Fintype.card K : ℝ≥0∞)⁻¹ *
      stopMass localHistory queryHistory (fun i h => decide (locate i h = some k)) D
        localStep queryStep x h ρ ≤ (q : ℝ≥0∞) * ENNReal.ofReal ρ.trace.re / Fintype.card K := by
  rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm _ ((Fintype.card K : ℝ≥0∞)⁻¹)]
  gcongr
  exact sum_key_stopMass_le localHistory queryHistory D localStep queryStep
    selected locate selected_of_locate x h hρ hx

/-! ## Uniform key guesses -/

open Classical in
/-- Guessing one independent uniform key from a terminal history costs at most the
reciprocal of the key-space size times the incoming trace. -/
private theorem uniform_historyEventMass_guess_le {K : Type*} [Fintype K]
    (locate : H × (Σ B, Z B) → Option K) (x : QuantumComp L spec Z A) (h : H)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) :
    (∑ key : K, (Fintype.card K : ℝ≥0∞)⁻¹ *
      historyEventMass localHistory queryHistory D localStep queryStep
        (fun b => decide (locate b = some key)) x h ρ) ≤
      (Fintype.card K : ℝ≥0∞)⁻¹ * ENNReal.ofReal ρ.trace.re := by
  rw [← Finset.mul_sum]
  gcongr
  let p := runWithHistory D localHistory queryHistory localStep queryStep x h
  unfold historyEventMass
  simp only [DSubInstrument.branchWeight_eq_tsum]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine (tsum_le_tsum fun b => ?_).trans (p.isCPTNIFamily.tsum_ofReal_trace_re_le hρ)
  cases he : locate b with
  | none => simp [acceptedTrace]
  | some key => simp [acceptedTrace, p]

open Classical in
/-- A key-dependent acceptance rule can add at most the uniform guessing charge when
any newly accepted output identifies that key. The interpreter is shared by all keys. -/
theorem uniform_historyEventMass_le_add_guess {K : Type*} [Fintype K] [Nonempty K]
    (accept : H × (Σ B, Z B) → Bool) (acceptKey : K → H × (Σ B, Z B) → Bool)
    (locate : H × (Σ B, Z B) → Option K) (x : QuantumComp L spec Z A) (h : H)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef)
    (compare : ∀ k b, acceptKey k b = true → accept b = true ∨ locate b = some k) :
    (∑ key : K, (Fintype.card K : ℝ≥0∞)⁻¹ *
      historyEventMass localHistory queryHistory D localStep queryStep (acceptKey key) x h ρ) ≤
      historyEventMass localHistory queryHistory D localStep queryStep accept x h ρ +
        (Fintype.card K : ℝ≥0∞)⁻¹ * ENNReal.ofReal ρ.trace.re := by
  let M := fun event => historyEventMass localHistory queryHistory D localStep queryStep event x h ρ
  let guess := fun key b => decide (locate b = some key)
  let scale := (Fintype.card K : ℝ≥0∞)⁻¹
  have single (key : K) : M (acceptKey key) ≤ M accept + M (guess key) := by
    unfold M historyEventMass
    simp only [DSubInstrument.branchWeight_eq_tsum]
    rw [← tsum_add]
    refine tsum_le_tsum fun b => ?_
    cases hk : acceptKey key b
    · simp [acceptedTrace]
    · rcases compare key b hk with hs | hg
      · simp [acceptedTrace, hs]
      · simp [acceptedTrace, guess, hg]
  have const : (∑ _ : K, scale * M accept) = M accept := by
    rw [← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, scale]
    rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), one_mul]
  calc
    _ ≤ ∑ key : K, scale * (M accept + M (guess key)) := by
      exact Finset.sum_le_sum fun key _ => mul_le_mul_right (single key) _
    _ = M accept + ∑ key : K, scale * M (guess key) := by
      simp only [mul_add, Finset.sum_add_distrib, const]
    _ ≤ _ := add_le_add_right (uniform_historyEventMass_guess_le localHistory queryHistory
      D localStep queryStep locate x h hρ) _

end Quantum.QuantumComp
