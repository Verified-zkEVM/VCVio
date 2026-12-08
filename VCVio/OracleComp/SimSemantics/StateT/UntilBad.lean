/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.OracleComp.SimSemantics.StateT.PreservesInv
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection
public import VCVio.EvalDist.ProbabilityBounds
public import VCVio.OracleComp.SimSemantics.StateT.Measure

/-!
# Identical until bad for `StateT σ ProbComp` handlers

The fundamental lemma of game playing for two stateful handlers
`impl₁ impl₂ : QueryImpl spec (StateT σ ProbComp)` and a state predicate `bad : σ → Prop`,
stated with the event notation `Pr{…}[…]` of the measure API.

The general form compares handlers on different state spaces `σ₁` and `σ₂` through a map
`f : σ₁ → σ₂`. `QueryImpl.DominatedUntilBad impl₁ impl₂ f inv bad` asks that, from every state
satisfying an invariant `inv` and not `bad`, each step of `impl₁`, with its post-state read
through `f` and restricted to non-bad post-states, puts on every event at most the mass of the
step of `impl₂` from the mapped state. When `impl₁` preserves `inv` and `bad`
(`QueryImpl.PreservesInv`), a non-bad final state of its run witnesses a history that was non-bad
throughout, so whole runs are dominated in the same way
(`QueryImpl.DominatedUntilBad.prEvent_simulateQ_run_map_and_not_bad_le`). The other domination
and agreement bounds and the intertwining bound below follow from this one. Passing to
complements, an event of the run of `impl₂` is at most
the same event, read through `f`, or `bad`, in the run of `impl₁`
(`QueryImpl.DominatedUntilBad.prEvent_simulateQ_run_le_map_or_bad`).

On one state space, `QueryImpl.AgreeUntilBad impl₁ impl₂ bad` asks only that, from a non-bad
state, the two steps put the same mass on every event whose post-state is non-bad. The handlers
may disagree arbitrarily on the step that raises the flag, and on every step taken from a bad
state. Pointwise agreement on non-bad states (`QueryImpl.AgreeUntilBad.of_run_eq`) is a special
case, and so is agreement except on steps that reach only bad states
(`QueryImpl.AgreeUntilBad.of_run_eq_or_bad`). Agreement until `bad` gives domination until `bad`
through the identity, in either direction, so an event conjoined with a non-bad final state of the
first run has at most the mass of the event in the second
(`QueryImpl.AgreeUntilBad.prEvent_simulateQ_run_and_not_bad_le`). Since a `ProbComp` has total
mass one, each one-sided bound needs only the invariant of the run whose bad mass it charges; the
equalities need both.

Agreement until `bad` survives extending the two handlers by the same passive auxiliary state
(`QueryImpl.AgreeUntilBad.extendState`), with `bad` read on the base state, and so does
preservation of `bad` (`QueryImpl.PreservesInv.extendState`, in
`VCVio/OracleComp/SimSemantics/StateT/PreservesInv.lean`); bookkeeping such as counters or logs
can therefore be added to both runs before applying the bounds.

Agreement until `bad` composes with a probabilistic state map. If `fill` intertwines a handler
`impl'` with a handler `implB` on another state space (`QueryImpl.IntertwinesOn`) and `impl`
agrees with `impl'` until `bad`, an event of the output of the run of `implB` is at most the same
event, or `bad` of the final state, in the run of `impl`
(`QueryImpl.IntertwinesOn.prEvent_simulateQ_run_le_or_bad`). The handler `impl'` is `impl`
patched on the steps that raise `bad` and from bad states, where it follows `implB` through
`fill`.

A separate theorem handles stopping instead of bad events. If two handlers agree on every state
that is not stopped, and each keeps a stopped state stopped and an observation of it fixed, the
final observation has the same distribution under both
(`OracleComp.map_run_simulateQ_evalDistEq_of_eq_until_stopped`). It is proved directly, without
the domination bound.

## Main definitions

- `QueryImpl.DominatedUntilBad`: domination of one handler by another through a state map, on
  non-bad post-states.
- `QueryImpl.AgreeUntilBad`: agreement of two handlers on non-bad post-states.

## Main statements

- `QueryImpl.DominatedUntilBad.prEvent_simulateQ_run_map_and_not_bad_le`: an event of the first
  run, conjoined with a non-bad final state, has at most the mass of the event in the second run.
- `QueryImpl.DominatedUntilBad.prEvent_simulateQ_run_le_map_or_bad`: its complement form.
- `QueryImpl.DominatedUntilBad.add` and `QueryImpl.dominatedUntilBad_add_iff`: domination of two
  sums of handlers, summand by summand.
- `QueryImpl.AgreeUntilBad.prEvent_simulateQ_run_and_not_bad_le`: the one-sided bound.
- `QueryImpl.AgreeUntilBad.prEvent_simulateQ_run_and_not_bad_eq`: equal mass off the bad event.
- `QueryImpl.AgreeUntilBad.prEvent_simulateQ_run_bad_eq`: equal bad mass.
- `QueryImpl.AgreeUntilBad.prEvent_simulateQ_run_le_add_bad_left` and
  `QueryImpl.AgreeUntilBad.prEvent_simulateQ_run_le_add_bad_right`: an event of the first run
  exceeds the same event of the second by at most the bad mass of the first, respectively the
  second, run.
- `QueryImpl.AgreeUntilBad.prEvent_simulateQ_run_bind_le_or_bad`: the complement form of the
  one-sided bound, after the same random continuation on both runs.
- `QueryImpl.AgreeUntilBad.extendState`: agreement until `bad` under a shared passive extension.
- `QueryImpl.AgreeUntilBad.add` and `QueryImpl.agreeUntilBad_add_iff`: agreement of two sums of
  handlers, summand by summand.
- `QueryImpl.IntertwinesOn.prEvent_simulateQ_run_le_or_bad`: an intertwining followed by
  agreement until `bad` bounds an event of the intertwined run by the event or `bad`.
- `OracleComp.map_run_simulateQ_evalDistEq_of_eq_until_stopped`: two handlers that agree until
  a stopping state, after which each freezes an observation, give the observation the same law.

A state-separating-package form of the same idea is in
`VCVio/StateSeparating/IdenticalUntilBad.lean`.
-/

public section

open OracleComp MeasureTheory

namespace QueryImpl

variable {ι : Type} {spec : OracleSpec ι} {σ α : Type}

/-! ## Domination through a state map until bad -/

section Dominated

variable {σ₁ σ₂ : Type}

/-- `impl₁` is dominated by `impl₂` until `bad`, through a state map `f` and under an invariant
`inv`: from every state satisfying `inv` and not `bad`, each step of `impl₁`, with its post-state
mapped through `f` and conjoined with a non-bad post-state, puts on every event at most the mass
of the step of `impl₂` from the mapped state. -/
@[expose] def DominatedUntilBad (impl₁ : QueryImpl spec (StateT σ₁ ProbComp))
    (impl₂ : QueryImpl spec (StateT σ₂ ProbComp)) (f : σ₁ → σ₂) (inv bad : σ₁ → Prop) : Prop :=
  ∀ t s, inv s → ¬bad s → ∀ Q : spec.Range t × σ₂ → Prop,
    Pr{let z ← (impl₁ t).run s}[Q (z.1, f z.2) ∧ ¬bad z.2] ≤ Pr{let z ← (impl₂ t).run (f s)}[Q z]

namespace DominatedUntilBad

variable {impl₁ : QueryImpl spec (StateT σ₁ ProbComp)}
  {impl₂ : QueryImpl spec (StateT σ₂ ProbComp)} {f : σ₁ → σ₂} {inv bad : σ₁ → Prop}

/-- Two sums of handlers are dominated until `bad` when their summands are: a query to
`implA₁ + implB₁` is a query to `implA₁` or to `implB₁`. -/
theorem add {ιA ιB : Type} {specA : OracleSpec ιA} {specB : OracleSpec ιB}
    {implA₁ : QueryImpl specA (StateT σ₁ ProbComp)}
    {implB₁ : QueryImpl specB (StateT σ₁ ProbComp)}
    {implA₂ : QueryImpl specA (StateT σ₂ ProbComp)}
    {implB₂ : QueryImpl specB (StateT σ₂ ProbComp)}
    (hA : DominatedUntilBad implA₁ implA₂ f inv bad)
    (hB : DominatedUntilBad implB₁ implB₂ f inv bad) :
    DominatedUntilBad (implA₁ + implB₁) (implA₂ + implB₂) f inv bad
  | .inl t => by rw [add_apply_inl, add_apply_inl]; exact hA t
  | .inr t => by rw [add_apply_inr, add_apply_inr]; exact hB t

/-- **Domination until bad.** If `impl₁` is dominated by `impl₂` until `bad` through `f` and
preserves `inv` and `bad`, then from a state satisfying `inv`, an event of the run of `impl₁`,
read through `f` and conjoined with a non-bad final state, has at most the mass of the event in
the run of `impl₂` from the mapped state. -/
theorem prEvent_simulateQ_run_map_and_not_bad_le (h : DominatedUntilBad impl₁ impl₂ f inv bad)
    (hinv : PreservesInv impl₁ inv) (hbad : PreservesInv impl₁ bad)
    (oa : OracleComp spec α) (s : σ₁) (hs : inv s) (P : α × σ₂ → Prop) :
    Pr{let z ← (simulateQ impl₁ oa).run s}[P (z.1, f z.2) ∧ ¬bad z.2] ≤
      Pr{let z ← (simulateQ impl₂ oa).run (f s)}[P z] := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure]
    refine le_trans (le_of_eq ?_) (prEvent_mono (pure (x, f s) : ProbComp _)
      (fun z ↦ P z ∧ ¬bad s) P fun _ hz ↦ hz.1)
    simp only [map_pure]
  | query_bind t k ih =>
    by_cases hb : bad s
    · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hz' ↦
          hz'.2 (simulateQ_run_preservesInv impl₁ bad hbad _ s hb z hz)]
      exact zero_le
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    let _ : MeasurableSpace (spec.Range t × σ₁) := ⊤
    let _ : MeasurableSpace (spec.Range t × σ₂) := ⊤
    rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
    let g : spec.Range t × σ₂ → ENNReal := fun y ↦
      Pr{let w ← (simulateQ impl₂ (k y.1)).run y.2}[P w]
    -- From a bad intermediate state the first continuation has no mass off `bad`, so the first
    -- integral only sees the step measure restricted to non-bad post-states, whose image under
    -- `f` is dominated by the second step measure.
    have hsupp : (fun z : spec.Range t × σ₁ ↦
        Pr{let w ← (simulateQ impl₁ (k z.1)).run z.2}[P (w.1, f w.2) ∧ ¬bad w.2]).support ⊆
          {z | ¬bad z.2} := fun z hz hb ↦
      hz (prEvent_eq_zero_of_forall_mem_support _ _ fun w hw hw' ↦
        hw'.2 (simulateQ_run_preservesInv impl₁ bad hbad _ z.2 hb w hw))
    have hae : ∀ᵐ z ∂𝒟[(impl₁ t).run s], inv z.2 :=
      evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun z hz ↦ hinv t s hs z hz
    have hμ : Measure.map (fun z : spec.Range t × σ₁ ↦ (z.1, f z.2))
        ((𝒟[(impl₁ t).run s]).restrict {z | ¬bad z.2}) ≤ 𝒟[(impl₂ t).run (f s)] := by
      refine Measure.le_iff.2 fun A _ ↦ ?_
      rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
        Measure.restrict_apply MeasurableSet.of_discrete]
      simpa only [prEvent_eq_evalDist_of_discrete, Set.inter_def, Set.mem_ofPred_eq,
        Set.mem_preimage, Set.ofPred_mem_eq] using h t s hs hb (· ∈ A)
    calc _ = ∫⁻ z in {z | ¬bad z.2}, Pr{let w ← (simulateQ impl₁ (k z.1)).run z.2}[
            P (w.1, f w.2) ∧ ¬bad w.2] ∂𝒟[(impl₁ t).run s] :=
          (setLIntegral_eq_of_support_subset hsupp).symm
      _ ≤ ∫⁻ z in {z | ¬bad z.2}, g (z.1, f z.2) ∂𝒟[(impl₁ t).run s] :=
          setLIntegral_mono_ae Measurable.of_discrete.aemeasurable
            (hae.mono fun z hz _ ↦ ih z.1 z.2 hz)
      _ = ∫⁻ y, g y ∂(Measure.map (fun z : spec.Range t × σ₁ ↦ (z.1, f z.2))
            ((𝒟[(impl₁ t).run s]).restrict {z | ¬bad z.2})) :=
          (lintegral_map Measurable.of_discrete Measurable.of_discrete).symm
      _ ≤ _ := lintegral_mono' hμ le_rfl

/-- **Domination until bad, event form.** If `impl₁` is dominated by `impl₂` until `bad` through
`f` and preserves `inv` and `bad`, then from a state satisfying `inv`, an event of the run of
`impl₂` from the mapped state is at most the same event, read through `f`, or `bad`, in the run
of `impl₁`. -/
theorem prEvent_simulateQ_run_le_map_or_bad (h : DominatedUntilBad impl₁ impl₂ f inv bad)
    (hinv : PreservesInv impl₁ inv) (hbad : PreservesInv impl₁ bad)
    (oa : OracleComp spec α) (s : σ₁) (hs : inv s) (P : α × σ₂ → Prop) :
    Pr{let z ← (simulateQ impl₂ oa).run (f s)}[P z] ≤
      Pr{let z ← (simulateQ impl₁ oa).run s}[P (z.1, f z.2) ∨ bad z.2] := by
  have hcore := h.prEvent_simulateQ_run_map_and_not_bad_le hinv hbad oa s hs fun z ↦ ¬P z
  have e₁ := prEvent_add_prEvent_not_eq_prEvent_true ((simulateQ impl₂ oa).run (f s)) P
  have e₂ := prEvent_add_prEvent_not_eq_prEvent_true ((simulateQ impl₁ oa).run s)
    fun z ↦ P (z.1, f z.2) ∨ bad z.2
  rw [prEvent_true_eq_one] at e₁ e₂
  refine ENNReal.le_of_add_le_add_right
    (prEvent_ne_top ((fun z ↦ ¬P z) <$> (simulateQ impl₂ oa).run (f s))) ?_
  rw [e₁, ← e₂]
  refine add_le_add le_rfl (le_trans (le_of_eq ?_) hcore)
  exact prEvent_congr _ _ _ fun z ↦ not_or

end DominatedUntilBad

/-- Two sums of handlers are dominated until `bad` exactly when their summands are. -/
theorem dominatedUntilBad_add_iff {ιA ιB : Type} {specA : OracleSpec ιA} {specB : OracleSpec ιB}
    (implA₁ : QueryImpl specA (StateT σ₁ ProbComp)) (implA₂ : QueryImpl specA (StateT σ₂ ProbComp))
    (implB₁ : QueryImpl specB (StateT σ₁ ProbComp)) (implB₂ : QueryImpl specB (StateT σ₂ ProbComp))
    (f : σ₁ → σ₂) (inv bad : σ₁ → Prop) :
    DominatedUntilBad (implA₁ + implB₁) (implA₂ + implB₂) f inv bad ↔
      DominatedUntilBad implA₁ implA₂ f inv bad ∧ DominatedUntilBad implB₁ implB₂ f inv bad :=
  ⟨fun h => ⟨fun t => by have h := h (.inl t); rw [add_apply_inl, add_apply_inl] at h; exact h,
    fun t => by have h := h (.inr t); rw [add_apply_inr, add_apply_inr] at h; exact h⟩,
    fun h => h.1.add h.2⟩

end Dominated

/-! ## Agreement until bad -/

/-- Two stateful handlers agree until `bad`: from every non-bad state, each query step of `impl₁`
and of `impl₂` puts the same mass on every event conjoined with a non-bad post-state. -/
@[expose] def AgreeUntilBad (impl₁ impl₂ : QueryImpl spec (StateT σ ProbComp))
    (bad : σ → Prop) : Prop :=
  ∀ t s, ¬bad s → ∀ Q : spec.Range t × σ → Prop,
    Pr{let z ← (impl₁ t).run s}[Q z ∧ ¬bad z.2] = Pr{let z ← (impl₂ t).run s}[Q z ∧ ¬bad z.2]

namespace AgreeUntilBad

variable {impl₁ impl₂ : QueryImpl spec (StateT σ ProbComp)} {bad : σ → Prop}

/-- Agreement until `bad` is symmetric in the two handlers. -/
theorem symm (h : AgreeUntilBad impl₁ impl₂ bad) : AgreeUntilBad impl₂ impl₁ bad :=
  fun t s hs Q ↦ (h t s hs Q).symm

/-- Handlers agree until `bad` when, from every non-bad state, their steps either coincide or
both reach only bad post-states. -/
theorem of_run_eq_or_bad (h : ∀ t s, ¬bad s → (impl₁ t).run s = (impl₂ t).run s ∨
      ((∀ z ∈ support ((impl₁ t).run s), bad z.2) ∧ ∀ z ∈ support ((impl₂ t).run s), bad z.2)) :
    AgreeUntilBad impl₁ impl₂ bad := by
  intro t s hs Q
  rcases h t s hs with he | ⟨h₁, h₂⟩
  · rw [he]
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hz' ↦ hz'.2 (h₁ z hz),
      prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hz' ↦ hz'.2 (h₂ z hz)]

/-- Handlers whose steps coincide on every non-bad state agree until `bad`. -/
theorem of_run_eq (h : ∀ t s, ¬bad s → (impl₁ t).run s = (impl₂ t).run s) :
    AgreeUntilBad impl₁ impl₂ bad :=
  of_run_eq_or_bad fun t s hs ↦ .inl (h t s hs)

/-- Handlers that agree until `bad` still agree until `bad`, read on the base state, after both
are extended by the same passive auxiliary state. -/
theorem extendState {Q : Type} (h : AgreeUntilBad impl₁ impl₂ bad)
    (aux : (t : spec.Domain) → σ → spec.Range t → σ → Q → Q) :
    AgreeUntilBad (impl₁.extendState aux) (impl₂.extendState aux) fun st ↦ bad st.1 := by
  intro t st hst P
  simp only [QueryImpl.extendState_apply, prEvent_norm]
  exact h t st.1 hst fun z ↦ P (z.1, (z.2, aux t st.1 z.1 z.2 st.2))

/-- Two sums of handlers agree until `bad` when their summands do: a query to `implA₁ + implB₁`
is a query to `implA₁` or to `implB₁`. -/
theorem add {ιA ιB : Type} {specA : OracleSpec ιA} {specB : OracleSpec ιB}
    {implA₁ implA₂ : QueryImpl specA (StateT σ ProbComp)}
    {implB₁ implB₂ : QueryImpl specB (StateT σ ProbComp)}
    (hA : AgreeUntilBad implA₁ implA₂ bad) (hB : AgreeUntilBad implB₁ implB₂ bad) :
    AgreeUntilBad (implA₁ + implB₁) (implA₂ + implB₂) bad
  | .inl t => by rw [add_apply_inl, add_apply_inl]; exact hA t
  | .inr t => by rw [add_apply_inr, add_apply_inr]; exact hB t

/-- If two handlers agree until `bad`, the first is dominated by the second until `bad`, through
the identity and under the trivial invariant. -/
theorem dominatedUntilBad (h : AgreeUntilBad impl₁ impl₂ bad) :
    DominatedUntilBad impl₁ impl₂ id (fun _ ↦ True) bad :=
  fun t s _ hs Q ↦ (h t s hs Q).trans_le (prEvent_and_le_left _ _ _)

/-- If two handlers agree until `bad` and the first preserves `bad`, an event conjoined with a
non-bad final state of the first run has at most the mass of the event in the second run. -/
theorem prEvent_simulateQ_run_and_not_bad_le (h : AgreeUntilBad impl₁ impl₂ bad)
    (h₁ : PreservesInv impl₁ bad) (oa : OracleComp spec α) (s : σ) (P : α × σ → Prop) :
    Pr{let z ← (simulateQ impl₁ oa).run s}[P z ∧ ¬bad z.2] ≤
      Pr{let z ← (simulateQ impl₂ oa).run s}[P z] :=
  h.dominatedUntilBad.prEvent_simulateQ_run_map_and_not_bad_le (fun _ _ _ _ _ ↦ trivial) h₁ oa s
    trivial P

/-- **Identical until bad.** If two handlers agree until `bad` and both preserve `bad`, their
runs of any oracle computation put the same mass on every event conjoined with a non-bad final
state. -/
theorem prEvent_simulateQ_run_and_not_bad_eq (h : AgreeUntilBad impl₁ impl₂ bad)
    (h₁ : PreservesInv impl₁ bad) (h₂ : PreservesInv impl₂ bad)
    (oa : OracleComp spec α) (s : σ) (P : α × σ → Prop) :
    Pr{let z ← (simulateQ impl₁ oa).run s}[P z ∧ ¬bad z.2] =
      Pr{let z ← (simulateQ impl₂ oa).run s}[P z ∧ ¬bad z.2] :=
  le_antisymm
    ((prEvent_mono _ _ _ fun _ hz ↦ ⟨hz, hz.2⟩).trans
      (h.prEvent_simulateQ_run_and_not_bad_le h₁ oa s fun z ↦ P z ∧ ¬bad z.2))
    ((prEvent_mono _ _ _ fun _ hz ↦ ⟨hz, hz.2⟩).trans
      (h.symm.prEvent_simulateQ_run_and_not_bad_le h₂ oa s fun z ↦ P z ∧ ¬bad z.2))

/-- Handlers that agree until `bad` and both preserve it give the bad event the same mass. -/
theorem prEvent_simulateQ_run_bad_eq (h : AgreeUntilBad impl₁ impl₂ bad)
    (h₁ : PreservesInv impl₁ bad) (h₂ : PreservesInv impl₂ bad)
    (oa : OracleComp spec α) (s : σ) :
    Pr{let z ← (simulateQ impl₁ oa).run s}[bad z.2] =
      Pr{let z ← (simulateQ impl₂ oa).run s}[bad z.2] := by
  have hgood := h.prEvent_simulateQ_run_and_not_bad_eq h₁ h₂ oa s fun _ ↦ True
  simp only [true_and] at hgood
  have e₁ := prEvent_add_prEvent_not_eq_prEvent_true ((simulateQ impl₁ oa).run s)
    fun z ↦ bad z.2
  have e₂ := prEvent_add_prEvent_not_eq_prEvent_true ((simulateQ impl₂ oa).run s)
    fun z ↦ bad z.2
  rw [prEvent_true_eq_one, hgood] at e₁
  rw [prEvent_true_eq_one] at e₂
  exact (ENNReal.add_left_inj (ne_top_of_le_ne_top ENNReal.one_ne_top (prEvent_le_one _))).1
    (e₁.trans e₂.symm)

/-- If two handlers agree until `bad` and the first preserves `bad`, an event of the first run
exceeds the same event of the second run by at most the mass of `bad` in the first run. -/
theorem prEvent_simulateQ_run_le_add_bad_left (h : AgreeUntilBad impl₁ impl₂ bad)
    (h₁ : PreservesInv impl₁ bad) (oa : OracleComp spec α) (s : σ) (P : α × σ → Prop) :
    Pr{let z ← (simulateQ impl₁ oa).run s}[P z] ≤
      Pr{let z ← (simulateQ impl₂ oa).run s}[P z] +
        Pr{let z ← (simulateQ impl₁ oa).run s}[bad z.2] := by
  rw [add_comm]
  exact prEvent_le_prEvent_add_of_prEvent_and_not_le ((simulateQ impl₁ oa).run s)
    ((simulateQ impl₂ oa).run s) (fun z ↦ bad z.2) P P
    (h.prEvent_simulateQ_run_and_not_bad_le h₁ oa s P)

/-- If two handlers agree until `bad` and the second preserves `bad`, an event of the first run
exceeds the same event of the second run by at most the mass of `bad` in the second run. -/
theorem prEvent_simulateQ_run_le_add_bad_right (h : AgreeUntilBad impl₁ impl₂ bad)
    (h₂ : PreservesInv impl₂ bad) (oa : OracleComp spec α) (s : σ) (P : α × σ → Prop) :
    Pr{let z ← (simulateQ impl₁ oa).run s}[P z] ≤
      Pr{let z ← (simulateQ impl₂ oa).run s}[P z] +
        Pr{let z ← (simulateQ impl₂ oa).run s}[bad z.2] := by
  rw [add_comm]
  refine prEvent_le_prEvent_add_of_prEvent_not_and_not_le ((simulateQ impl₂ oa).run s)
    ((simulateQ impl₁ oa).run s) (fun z ↦ bad z.2) P P ?_
    (h.symm.prEvent_simulateQ_run_and_not_bad_le h₂ oa s fun z ↦ ¬P z)
  rw [prEvent_true_eq_one, prEvent_true_eq_one]

/-- If two handlers agree until `bad` and `impl₁` preserves `bad`, run the same random
continuation `kernel` on the output and final state of each run. An event of the result after the
run of `impl₂` then has at most the probability of the same event, or `bad` of the final state,
after the run of `impl₁`. -/
theorem prEvent_simulateQ_run_bind_le_or_bad {β : Type}
    (agreement : AgreeUntilBad impl₁ impl₂ bad) (persistent : PreservesInv impl₁ bad)
    (program : OracleComp spec α) (initial : σ)
    (kernel : α × σ → ProbComp β) (event : β → Prop) :
    Pr{let result ← (simulateQ impl₂ program).run initial
       let observation ← kernel result}[event observation] ≤
      Pr{let result ← (simulateQ impl₁ program).run initial
         let observation ← kernel result}[event observation ∨ bad result.2] := by
  classical
  let _ : MeasurableSpace (α × σ) := ⊤
  let left := (simulateQ impl₂ program).run initial
  let right := (simulateQ impl₁ program).run initial
  let complete : α × σ → ProbComp (β × σ) := fun z =>
    (fun observation => (observation, z.2)) <$> kernel z
  have domination : (𝒟[right]).restrict {z | ¬bad z.2} ≤ 𝒟[left] := by
    refine Measure.le_iff.2 fun set _ => ?_
    rw [Measure.restrict_apply MeasurableSet.of_discrete]
    simpa only [left, right, prEvent_eq_evalDist_of_discrete, Set.inter_def,
      Set.mem_ofPred_eq, Set.ofPred_mem_eq] using
      agreement.prEvent_simulateQ_run_and_not_bad_le persistent program initial (· ∈ set)
  have core : Pr{let z ← right >>= complete}[¬event z.1 ∧ ¬bad z.2] ≤
      Pr{let z ← left >>= complete}[¬event z.1] := by
    simp only [complete, prEvent_norm]
    rw [prEvent_bind_bind_eq_lintegral_of_discrete,
      prEvent_bind_bind_eq_lintegral_of_discrete]
    have support : (fun z : α × σ =>
        Pr{let observation ← kernel z}[¬event observation ∧ ¬bad z.2]).support ⊆
        {z | ¬bad z.2} := by
      intro z hz hb
      exact hz (by simp [hb])
    calc _ = ∫⁻ z in {z | ¬bad z.2},
          Pr{let observation ← kernel z}[¬event observation ∧ ¬bad z.2] ∂𝒟[right] :=
        (setLIntegral_eq_of_support_subset support).symm
      _ = ∫⁻ z in {z | ¬bad z.2},
          Pr{let observation ← kernel z}[¬event observation] ∂𝒟[right] := by
        apply setLIntegral_congr_fun MeasurableSet.of_discrete
        intro z hz
        change ¬bad z.2 at hz
        exact prEvent_congr _ _ _ fun _ => ⟨And.left, fun h => ⟨h, hz⟩⟩
      _ ≤ _ := lintegral_mono' domination le_rfl
  have partitionLeft := prEvent_add_prEvent_not_eq_prEvent_true
    (left >>= complete) (fun z => event z.1)
  have partitionRight := prEvent_add_prEvent_not_eq_prEvent_true
    (right >>= complete) (fun z => event z.1 ∨ bad z.2)
  rw [prEvent_true_eq_one] at partitionLeft partitionRight
  have bound : Pr{let z ← left >>= complete}[event z.1] ≤
      Pr{let z ← right >>= complete}[event z.1 ∨ bad z.2] := by
    refine ENNReal.le_of_add_le_add_right
      (prEvent_ne_top ((fun z => ¬event z.1) <$> (left >>= complete))) ?_
    rw [partitionLeft, ← partitionRight]
    refine add_le_add le_rfl (le_trans (le_of_eq ?_) core)
    exact prEvent_congr _ _ _ fun z => not_or
  simpa only [left, right, complete, prEvent_norm] using bound

end AgreeUntilBad

/-- Two sums of handlers agree until `bad` exactly when their summands do. -/
theorem agreeUntilBad_add_iff {ιA ιB : Type} {specA : OracleSpec ιA} {specB : OracleSpec ιB}
    (implA₁ implA₂ : QueryImpl specA (StateT σ ProbComp))
    (implB₁ implB₂ : QueryImpl specB (StateT σ ProbComp)) (bad : σ → Prop) :
    AgreeUntilBad (implA₁ + implB₁) (implA₂ + implB₂) bad ↔
      AgreeUntilBad implA₁ implA₂ bad ∧ AgreeUntilBad implB₁ implB₂ bad :=
  ⟨fun h => ⟨fun t => by have h := h (.inl t); rw [add_apply_inl, add_apply_inl] at h; exact h,
    fun t => by have h := h (.inr t); rw [add_apply_inr, add_apply_inr] at h; exact h⟩,
    fun h => h.1.add h.2⟩

/-! ## Intertwining, then agreement until bad -/

/-- **Intertwining, then agreement until bad.** Suppose `fill` intertwines `impl'` with `implB`
on the states satisfying an invariant `inv` that `impl'` preserves, and `impl` agrees with `impl'`
until `bad`, which `impl` preserves. From a state `s` satisfying `inv` whose fill is the point
mass at `b`, an event of the output of the run of `implB` from `b` is at most the same event, or
`bad` of the final state, in the run of `impl` from `s`. -/
theorem IntertwinesOn.prEvent_simulateQ_run_le_or_bad {σB : Type}
    {impl impl' : QueryImpl spec (StateT σ ProbComp)} {implB : QueryImpl spec (StateT σB ProbComp)}
    {inv bad : σ → Prop} {fill : σ → ProbComp σB}
    (hI : IntertwinesOn inv fill impl' implB) (hinv : PreservesInv impl' inv)
    (hA : AgreeUntilBad impl impl' bad) (hbad : PreservesInv impl bad)
    (oa : OracleComp spec α) (s : σ) (hs : inv s) (b : σB) (hfill : fill s = pure b)
    (P : α → Prop) :
    Pr{let z ← (simulateQ implB oa).run b}[P z.1] ≤
      Pr{let z ← (simulateQ impl oa).run s}[P z.1 ∨ bad z.2] := by
  classical
  have heq : Pr{let z ← (simulateQ implB oa).run b}[P z.1] =
      Pr{let z ← (simulateQ impl' oa).run s}[P z.1] := by
    have h := hI.evalDist_simulateQ_run hinv oa s hs (γ := Bool)
      fun a _ ↦ (pure (decide (P a)) : ProbComp Bool)
    rw [hfill, pure_bind] at h
    have h' : 𝒟[(simulateQ impl' oa).run s >>= fun z ↦ fill z.2 >>= fun _ ↦
        (pure (decide (P z.1)) : ProbComp Bool)] =
        𝒟[(simulateQ impl' oa).run s >>= fun z ↦ (pure (decide (P z.1)) : ProbComp Bool)] :=
      evalDist_bind_congr_of_support _ _ _ fun z _ ↦ OracleComp.evalDist_bind_const _ _
    rw [h'] at h
    rw [prEvent_eq_evalDist_decide, prEvent_eq_evalDist_decide]
    exact congrFun (congrArg DFunLike.coe h.symm) {true}
  rw [heq]
  simpa only [prEvent_norm] using
    hA.prEvent_simulateQ_run_bind_le_or_bad hbad oa s (fun z ↦ pure z.1) P

end QueryImpl

namespace QueryImpl.DominatedUntilBad

variable {ι : Type} {spec : OracleSpec ι} {σ₁ σ₂ : Type}
  {impl₁ : QueryImpl spec (StateT σ₁ ProbComp)} {impl₂ : QueryImpl spec (StateT σ₂ ProbComp)}
  {f : σ₁ → σ₂} {inv bad : σ₁ → Prop}

/-- `impl₁` is dominated by `impl₂` until `bad` through `f` if, from every state satisfying `inv`
and not `bad`, each step of `impl₁` with its post-state mapped through `f` is equal in distribution
to the step of `impl₂` from the mapped state, or has only bad post-states. -/
theorem of_evalDistEq_or_bad (h : ∀ t s, inv s → ¬bad s →
      (fun z => (z.1, f z.2)) <$> (impl₁ t).run s =ᵈ (impl₂ t).run (f s) ∨
        ∀ z ∈ support ((impl₁ t).run s), bad z.2) :
    DominatedUntilBad impl₁ impl₂ f inv bad := by
  intro t s hs hb Q
  rcases h t s hs hb with he | hbad
  · refine (prEvent_and_le_left _ _ _).trans (le_of_eq ?_)
    rw [← he.prEvent_eq, prEvent_map]
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hz' => hz'.2 (hbad z hz)]
    exact zero_le

end QueryImpl.DominatedUntilBad

/-! ## Stopping a simulation -/

namespace OracleComp

variable {ι : Type} {spec : OracleSpec ι} {σ β : Type}

/-- From a stopped state, a handler that keeps the state stopped and its observation fixed ends
every run with the same observation. -/
theorem map_run_simulateQ_evalDistEq_pure_of_stopped (impl : QueryImpl spec (StateT σ ProbComp))
    (stopped : σ → Prop) (obs : σ → β)
    (h : ∀ t s, stopped s → ∀ z ∈ support ((impl t).run s), stopped z.2 ∧ obs z.2 = obs s)
    {α : Type} (oa : OracleComp spec α) {s : σ} (hs : stopped s) :
    (fun z => obs z.2) <$> (simulateQ impl oa).run s =ᵈ (pure (obs s) : ProbComp β) := by
  have hinv := OracleComp.simulateQ_run_preserves_inv_of_query impl
    (fun s' => stopped s' ∧ obs s' = obs s) (fun t s' hs' z hz => ⟨(h t s' hs'.1 z hz).1,
      (h t s' hs'.1 z hz).2.trans hs'.2⟩) oa s ⟨hs, rfl⟩
  have hmap : (fun z => obs z.2) <$> (simulateQ impl oa).run s =ᵈ
      (fun _ => obs s) <$> (simulateQ impl oa).run s := by
    rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
    exact OracleComp.EvalDistEq.bind_congr_of_support _ fun z hz => by
      simp [(hinv z hz).2]
  exact hmap.trans (OracleComp.EvalDistEq.map_const _ _)

/-- **Stopping.** Two handlers that agree on every state that is not stopped, and that each keep a
stopped state stopped and its observation fixed, give every run the same distribution of the
final observation. Unlike `QueryImpl.AgreeUntilBad`, the handlers may disagree arbitrarily once
the state is stopped. -/
theorem map_run_simulateQ_evalDistEq_of_eq_until_stopped
    (impl₁ impl₂ : QueryImpl spec (StateT σ ProbComp)) (stopped : σ → Prop) (obs : σ → β)
    (hagree : ∀ t s, ¬stopped s → (impl₁ t).run s = (impl₂ t).run s)
    (h₁ : ∀ t s, stopped s → ∀ z ∈ support ((impl₁ t).run s), stopped z.2 ∧ obs z.2 = obs s)
    (h₂ : ∀ t s, stopped s → ∀ z ∈ support ((impl₂ t).run s), stopped z.2 ∧ obs z.2 = obs s)
    {α : Type} (oa : OracleComp spec α) (s : σ) :
    (fun z => obs z.2) <$> (simulateQ impl₁ oa).run s =ᵈ
      (fun z => obs z.2) <$> (simulateQ impl₂ oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => exact EvalDistEq.rfl
  | query_bind t k ih =>
    by_cases hs : stopped s
    · exact (map_run_simulateQ_evalDistEq_pure_of_stopped impl₁ stopped obs h₁ _ hs).trans
        (map_run_simulateQ_evalDistEq_pure_of_stopped impl₂ stopped obs h₂ _ hs).symm
    · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, map_bind, hagree t s hs]
      exact EvalDistEq.bind_right _ fun p => ih p.1 p.2

end OracleComp
