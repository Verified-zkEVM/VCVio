/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.OracleComp.SimSemantics.WriterT.PreservesInv
public import VCVio.ProgramLogic.Relational.FromUnary
public import VCVio.ProgramLogic.Relational.SimulateQ
public import VCVio.ProgramLogic.Unary.HandlerSpecs

/-!
# Relational triples for handlers from unary triples

This file extends `VCVio.ProgramLogic.Relational.FromUnary` from computations to stateful
handlers. It turns

* core `Std.WP` triples for handlers in `StateT σ (OracleComp spec')` or `WriterT ω (OracleComp
  spec')`, under the necessary reading (`open scoped OracleComp.Necessary`), such as the
  `@[spec]` lemmas `OracleComp.ProgramLogic.cachingOracle_triple`,
  `OracleComp.ProgramLogic.seededOracle_triple` and `OracleComp.ProgramLogic.loggingOracle_triple`
  proved by `vcgen`,

into

* `RelTriple` couplings of the `.run` distributions of those handlers, the per-query hypotheses
  of `relTriple_simulateQ_run`, and the statements about `support` that the other `simulateQ`
  rules take.

Two unary triples alone give only the product coupling, under which the two runs are
independent. To get equal answers and a state invariant, as `relTriple_simulateQ_run` needs, the
whole-program lifts take a hypothesis `hsync`: any results that satisfy both unary
postconditions have equal answers and related states. It holds, for example, when the handler
is deterministic given the state.

The lifts fix `OracleSpec.{0, 0}` because the support readings
`OracleComp.ProgramLogic.triple_stateT_iff_forall_support` and its writer analogues in
`VCVio.ProgramLogic.Unary.HandlerSpecs` are stated at that universe.

All declarations below are in the namespace `OracleComp.ProgramLogic.Relational`.

## Main statements

* `relTriple_run_of_triple`: two unary triples on `StateT σᵢ (OracleComp specᵢ)` give a
  `RelTriple` of the two `.run` distributions whose postcondition is the conjunction of the
  two unary postconditions. It is the stateful version of `relTriple_prod_of_triple`.
  `relTriple_run_writerT_of_triple` and `relTriple_run_writerT_of_triple_monoid` are the
  `WriterT` versions.
* `relTriple_simulateQ_run_of_triples`: per-query unary triples for two handlers and the
  condition `hsync` give a coupling of the two runs of any computation with equal outputs and
  related final states. `relTriple_simulateQ_run'_of_triples` keeps only the outputs, and
  `relTriple_simulateQ_run_writerT_of_triples` is the `WriterT` version.
* `relTriple_simulateQ_run_of_impl_eq_triple`: two handlers that are equal on the states
  satisfying an invariant `Inv`, where a unary triple shows that the second preserves `Inv`,
  give identical runs. It is the triple version of
  `relTriple_simulateQ_run_eqRel_of_impl_eq_preservesInv`.
* `support_preservesInv_of_triple`, `writerPreservesInv_of_triple`: an invariant triple for a
  handler gives the statement about `support` that the `simulateQ` rules take.
-/

@[expose] public section

open ENNReal OracleSpec OracleComp
open Std.WP
open scoped OracleComp.Necessary WriterT.MonoidWP WriterT.AppendWP

namespace OracleComp.ProgramLogic.Relational

variable {ι₁ ι₂ : Type} {spec₁ : OracleSpec.{0, 0} ι₁} {spec₂ : OracleSpec.{0, 0} ι₂}
variable {σ₁ σ₂ α β : Type}

section lifts

variable [OracleSpec.AnswerMeasure spec₁] [OracleSpec.AnswerMeasure spec₂]
  [∀ t, Finite (spec₁.Range t)] [∀ t, Finite (spec₂.Range t)]

/-! ### Per-call lifts (one transformer layer) -/

/-- Two unary triples on `StateT` computations give a `RelTriple` of their `.run`
distributions, through the product coupling.

Each postcondition is read as a property of the `(value, final state)` pair, and the relational
postcondition is the conjunction of the two. This is the stateful version of
`relTriple_prod_of_triple`. -/
theorem relTriple_run_of_triple
    (mx₁ : StateT σ₁ (OracleComp spec₁) α)
    (mx₂ : StateT σ₂ (OracleComp spec₂) β)
    (s₁ : σ₁) (s₂ : σ₂)
    (P₁ : σ₁ → Prop) (P₂ : σ₂ → Prop)
    (Q₁ : α → σ₁ → Prop) (Q₂ : β → σ₂ → Prop)
    (hP₁ : P₁ s₁) (hP₂ : P₂ s₂)
    (h₁ : ⦃ P₁ ⦄ mx₁ ⦃ Q₁ ⦄)
    (h₂ : ⦃ P₂ ⦄ mx₂ ⦃ Q₂ ⦄) :
    RelTriple (mx₁.run s₁) (mx₂.run s₂)
      (fun p₁ p₂ => Q₁ p₁.1 p₁.2 ∧ Q₂ p₂.1 p₂.2) := by
  rw [triple_stateT_iff_forall_support] at h₁ h₂
  refine relTriple_prod
    (P := fun (p : α × σ₁) => Q₁ p.1 p.2)
    (Q := fun (p : β × σ₂) => Q₂ p.1 p.2)
    (fun ⟨a, s'⟩ hmem => h₁ s₁ hP₁ a s' hmem)
    (fun ⟨b, s'⟩ hmem => h₂ s₂ hP₂ b s' hmem)

/-- `WriterT` analogue of `relTriple_run_of_triple`.

Two unary triples on `WriterT ωᵢ (OracleComp specᵢ)`, read by
`WriterT.AppendWP`, lift to a product coupling on the `(value, accumulated_log)`
pairs of the underlying `OracleComp`. The starting log of each side is fixed
at `s₁ : ω₁` and `s₂ : ω₂` and the postconditions are read at `Q₁ a (s₁ ++ w)` /
`Q₂ b (s₂ ++ w)` where `w` is the writer increment produced by the run.

The starting logs `s₁` and `s₂` are explicit arguments. Taking `∅` reads the postconditions at
the log written by the run alone. Other values fit log specifications stated relative to a
starting log, such as `log' = log₀ ++ [⟨t, v⟩]` for `loggingOracle`. -/
theorem relTriple_run_writerT_of_triple
    {ω₁ ω₂ : Type}
    [EmptyCollection ω₁] [Append ω₁] [LawfulAppend ω₁]
    [EmptyCollection ω₂] [Append ω₂] [LawfulAppend ω₂]
    (mx₁ : WriterT ω₁ (OracleComp spec₁) α)
    (mx₂ : WriterT ω₂ (OracleComp spec₂) β)
    (s₁ : ω₁) (s₂ : ω₂)
    (P₁ : ω₁ → Prop) (P₂ : ω₂ → Prop)
    (Q₁ : α → ω₁ → Prop) (Q₂ : β → ω₂ → Prop)
    (hP₁ : P₁ s₁) (hP₂ : P₂ s₂)
    (h₁ : ⦃ P₁ ⦄ mx₁ ⦃ Q₁ ⦄)
    (h₂ : ⦃ P₂ ⦄ mx₂ ⦃ Q₂ ⦄) :
    RelTriple mx₁.run mx₂.run
      (fun p₁ p₂ => Q₁ p₁.1 (s₁ ++ p₁.2) ∧ Q₂ p₂.1 (s₂ ++ p₂.2)) := by
  rw [triple_writerT_iff_forall_support] at h₁ h₂
  refine relTriple_prod
    (P := fun (p : α × ω₁) => Q₁ p.1 (s₁ ++ p.2))
    (Q := fun (p : β × ω₂) => Q₂ p.1 (s₂ ++ p.2))
    (fun ⟨a, w⟩ hmem => h₁ s₁ hP₁ a w hmem)
    (fun ⟨b, w⟩ hmem => h₂ s₂ hP₂ b w hmem)

/-- `Monoid`-variant of `relTriple_run_writerT_of_triple`.

For `WriterT ωᵢ (OracleComp specᵢ)` with `[Monoid ωᵢ]`, two unary
triples, read by `WriterT.MonoidWP`, lift to a product coupling on the
`(value, accumulated_log)` pairs where each postcondition is read at
`Q₁ a (s₁ * w)` / `Q₂ b (s₂ * w)` (monoid multiplication). It fits handlers with a monoid
writer, such as `countingOracle` and `costOracle`. -/
theorem relTriple_run_writerT_of_triple_monoid
    {ω₁ ω₂ : Type} [Monoid ω₁] [Monoid ω₂]
    (mx₁ : WriterT ω₁ (OracleComp spec₁) α)
    (mx₂ : WriterT ω₂ (OracleComp spec₂) β)
    (s₁ : ω₁) (s₂ : ω₂)
    (P₁ : ω₁ → Prop) (P₂ : ω₂ → Prop)
    (Q₁ : α → ω₁ → Prop) (Q₂ : β → ω₂ → Prop)
    (hP₁ : P₁ s₁) (hP₂ : P₂ s₂)
    (h₁ : ⦃ P₁ ⦄ mx₁ ⦃ Q₁ ⦄)
    (h₂ : ⦃ P₂ ⦄ mx₂ ⦃ Q₂ ⦄) :
    RelTriple mx₁.run mx₂.run
      (fun p₁ p₂ => Q₁ p₁.1 (s₁ * p₁.2) ∧ Q₂ p₂.1 (s₂ * p₂.2)) := by
  rw [triple_writerT_iff_forall_support_monoid] at h₁ h₂
  refine relTriple_prod
    (P := fun (p : α × ω₁) => Q₁ p.1 (s₁ * p.2))
    (Q := fun (p : β × ω₂) => Q₂ p.1 (s₂ * p.2))
    (fun ⟨a, w⟩ hmem => h₁ s₁ hP₁ a w hmem)
    (fun ⟨b, w⟩ hmem => h₂ s₂ hP₂ b w hmem)

/-- Per-query unary triples for two `StateT` handlers, together with a synchronization
condition `hsync`, give a coupling of the two runs of `simulateQ` on any computation `oa` with
equal outputs and final states related by `R_state`.

The unary triples are quantified over the starting handler state, and their postconditions
may depend on it. The condition `hsync` says that, from states related by `R_state`, any two
results satisfying the two postconditions have equal answers and related states. This is the
per-query hypothesis of `relTriple_simulateQ_run`. -/
theorem relTriple_simulateQ_run_of_triples
    {ι : Type} {spec : OracleSpec.{0, 0} ι}
    (impl₁ : QueryImpl spec (StateT σ₁ (OracleComp spec₁)))
    (impl₂ : QueryImpl spec (StateT σ₂ (OracleComp spec₂)))
    (R_state : σ₁ → σ₂ → Prop)
    (oa : OracleComp spec α)
    (Q₁ : ∀ (t : spec.Domain), σ₁ → spec.Range t → σ₁ → Prop)
    (Q₂ : ∀ (t : spec.Domain), σ₂ → spec.Range t → σ₂ → Prop)
    (h₁ : ∀ (t : spec.Domain) (s : σ₁),
      ⦃ fun s' => s' = s ⦄ (impl₁ t : StateT σ₁ (OracleComp spec₁) (spec.Range t))
      ⦃ fun a s' => Q₁ t s a s' ⦄)
    (h₂ : ∀ (t : spec.Domain) (s : σ₂),
      ⦃ fun s' => s' = s ⦄ (impl₂ t : StateT σ₂ (OracleComp spec₂) (spec.Range t))
      ⦃ fun a s' => Q₂ t s a s' ⦄)
    (hsync : ∀ (t : spec.Domain) (s₁' : σ₁) (s₂' : σ₂),
      R_state s₁' s₂' →
      ∀ a₁ s₁'' a₂ s₂'',
        Q₁ t s₁' a₁ s₁'' → Q₂ t s₂' a₂ s₂'' →
          a₁ = a₂ ∧ R_state s₁'' s₂'')
    (s₁ : σ₁) (s₂ : σ₂) (hs : R_state s₁ s₂) :
    RelTriple
      ((simulateQ impl₁ oa).run s₁)
      ((simulateQ impl₂ oa).run s₂)
      (fun p₁ p₂ => p₁.1 = p₂.1 ∧ R_state p₁.2 p₂.2) := by
  refine relTriple_simulateQ_run impl₁ impl₂ R_state oa ?_ s₁ s₂ hs
  intro t s₁' s₂' hs'
  exact relTriple_post_mono
    (relTriple_run_of_triple (mx₁ := impl₁ t) (mx₂ := impl₂ t) (s₁ := s₁') (s₂ := s₂')
      (P₁ := fun s => s = s₁') (P₂ := fun s => s = s₂')
      (Q₁ := Q₁ t s₁') (Q₂ := Q₂ t s₂') rfl rfl (h₁ t s₁') (h₂ t s₂'))
    (fun ⟨a₁, s₁''⟩ ⟨a₂, s₂''⟩ ⟨hQ₁, hQ₂⟩ =>
      hsync t s₁' s₂' hs' a₁ s₁'' a₂ s₂'' hQ₁ hQ₂)

/-- `WriterT` version of `relTriple_simulateQ_run_of_triples`, for monoid writers.

Per-query unary triples for two `WriterT` handlers, a writer relation `R_writer` that relates
`1` to `1` (`hR_one`) and is preserved by multiplication (`hR_mul`), and a synchronization
condition `hsync` give a coupling of the two `(output, writer)` runs with equal outputs and
writers related by `R_writer`.

The per-query triples start from the writer `1`, as `WriterT.run` does, and their
postconditions are read at the writer that one query step produces. Typical instantiations are
`countingOracle_triple` and `costOracle_triple` with `qc₀ = 0` /
`s₀ = 1`. -/
theorem relTriple_simulateQ_run_writerT_of_triples
    {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {ω₁ ω₂ : Type} [Monoid ω₁] [Monoid ω₂]
    (impl₁ : QueryImpl spec (WriterT ω₁ (OracleComp spec₁)))
    (impl₂ : QueryImpl spec (WriterT ω₂ (OracleComp spec₂)))
    (R_writer : ω₁ → ω₂ → Prop)
    (hR_one : R_writer 1 1)
    (hR_mul : ∀ w₁ w₁' w₂ w₂', R_writer w₁ w₂ → R_writer w₁' w₂' →
      R_writer (w₁ * w₁') (w₂ * w₂'))
    (oa : OracleComp spec α)
    (Q₁ : ∀ (t : spec.Domain), spec.Range t → ω₁ → Prop)
    (Q₂ : ∀ (t : spec.Domain), spec.Range t → ω₂ → Prop)
    (h₁ : ∀ (t : spec.Domain),
      ⦃ fun s => s = 1 ⦄ (impl₁ t : WriterT ω₁ (OracleComp spec₁) (spec.Range t))
      ⦃ fun a s' => Q₁ t a s' ⦄)
    (h₂ : ∀ (t : spec.Domain),
      ⦃ fun s => s = 1 ⦄ (impl₂ t : WriterT ω₂ (OracleComp spec₂) (spec.Range t))
      ⦃ fun a s' => Q₂ t a s' ⦄)
    (hsync : ∀ (t : spec.Domain) a₁ w₁ a₂ w₂,
      Q₁ t a₁ w₁ → Q₂ t a₂ w₂ → a₁ = a₂ ∧ R_writer w₁ w₂) :
    RelTriple
      (simulateQ impl₁ oa).run
      (simulateQ impl₂ oa).run
      (fun p₁ p₂ => p₁.1 = p₂.1 ∧ R_writer p₁.2 p₂.2) := by
  refine relTriple_simulateQ_run_writerT
    impl₁ impl₂ R_writer hR_one hR_mul oa ?_
  intro t
  refine relTriple_post_mono (relTriple_run_writerT_of_triple_monoid
    (mx₁ := impl₁ t) (mx₂ := impl₂ t)
    (s₁ := (1 : ω₁)) (s₂ := (1 : ω₂))
    (P₁ := fun s => s = 1) (P₂ := fun s => s = 1)
    (Q₁ := Q₁ t) (Q₂ := Q₂ t)
    rfl rfl (h₁ t) (h₂ t)) ?_
  rintro ⟨a₁, w₁⟩ ⟨a₂, w₂⟩ ⟨hQ₁, hQ₂⟩
  rw [one_mul] at hQ₁ hQ₂
  exact hsync t a₁ w₁ a₂ w₂ hQ₁ hQ₂

/-- Output-only version of `relTriple_simulateQ_run_writerT_of_triples`: the two runs, with
the writers dropped, have equal outputs (`EqRel α`). -/
theorem relTriple_simulateQ_run_writerT'_of_triples
    {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {ω₁ ω₂ : Type} [Monoid ω₁] [Monoid ω₂]
    (impl₁ : QueryImpl spec (WriterT ω₁ (OracleComp spec₁)))
    (impl₂ : QueryImpl spec (WriterT ω₂ (OracleComp spec₂)))
    (R_writer : ω₁ → ω₂ → Prop)
    (hR_one : R_writer 1 1)
    (hR_mul : ∀ w₁ w₁' w₂ w₂', R_writer w₁ w₂ → R_writer w₁' w₂' →
      R_writer (w₁ * w₁') (w₂ * w₂'))
    (oa : OracleComp spec α)
    (Q₁ : ∀ (t : spec.Domain), spec.Range t → ω₁ → Prop)
    (Q₂ : ∀ (t : spec.Domain), spec.Range t → ω₂ → Prop)
    (h₁ : ∀ (t : spec.Domain),
      ⦃ fun s => s = 1 ⦄ (impl₁ t : WriterT ω₁ (OracleComp spec₁) (spec.Range t))
      ⦃ fun a s' => Q₁ t a s' ⦄)
    (h₂ : ∀ (t : spec.Domain),
      ⦃ fun s => s = 1 ⦄ (impl₂ t : WriterT ω₂ (OracleComp spec₂) (spec.Range t))
      ⦃ fun a s' => Q₂ t a s' ⦄)
    (hsync : ∀ (t : spec.Domain) a₁ w₁ a₂ w₂,
      Q₁ t a₁ w₁ → Q₂ t a₂ w₂ → a₁ = a₂ ∧ R_writer w₁ w₂) :
    RelTriple
      (Prod.fst <$> (simulateQ impl₁ oa).run)
      (Prod.fst <$> (simulateQ impl₂ oa).run)
      (EqRel α) := by
  exact relTriple_map (relTriple_post_mono (relTriple_simulateQ_run_writerT_of_triples
    impl₁ impl₂ R_writer hR_one hR_mul oa Q₁ Q₂ h₁ h₂ hsync) (fun _ _ hp => hp.1))

/-- Output-only version of `relTriple_simulateQ_run_of_triples`: the two `.run'` runs, which
drop the final states, have equal outputs (`EqRel α`).

An `EqRel` triple turns into equal event probabilities through
`prEvent_eq_of_relTriple_eqRel`. This lemma is the triple version of
`relTriple_simulateQ_run'`. -/
theorem relTriple_simulateQ_run'_of_triples
    {ι : Type} {spec : OracleSpec.{0, 0} ι}
    (impl₁ : QueryImpl spec (StateT σ₁ (OracleComp spec₁)))
    (impl₂ : QueryImpl spec (StateT σ₂ (OracleComp spec₂)))
    (R_state : σ₁ → σ₂ → Prop)
    (oa : OracleComp spec α)
    (Q₁ : ∀ (t : spec.Domain), σ₁ → spec.Range t → σ₁ → Prop)
    (Q₂ : ∀ (t : spec.Domain), σ₂ → spec.Range t → σ₂ → Prop)
    (h₁ : ∀ (t : spec.Domain) (s : σ₁),
      ⦃ fun s' => s' = s ⦄ (impl₁ t : StateT σ₁ (OracleComp spec₁) (spec.Range t))
      ⦃ fun a s' => Q₁ t s a s' ⦄)
    (h₂ : ∀ (t : spec.Domain) (s : σ₂),
      ⦃ fun s' => s' = s ⦄ (impl₂ t : StateT σ₂ (OracleComp spec₂) (spec.Range t))
      ⦃ fun a s' => Q₂ t s a s' ⦄)
    (hsync : ∀ (t : spec.Domain) (s₁' : σ₁) (s₂' : σ₂),
      R_state s₁' s₂' →
      ∀ a₁ s₁'' a₂ s₂'',
        Q₁ t s₁' a₁ s₁'' → Q₂ t s₂' a₂ s₂'' →
          a₁ = a₂ ∧ R_state s₁'' s₂'')
    (s₁ : σ₁) (s₂ : σ₂) (hs : R_state s₁ s₂) :
    RelTriple
      ((simulateQ impl₁ oa).run' s₁)
      ((simulateQ impl₂ oa).run' s₂)
      (EqRel α) := by
  exact relTriple_map (relTriple_post_mono (relTriple_simulateQ_run_of_triples
    impl₁ impl₂ R_state oa Q₁ Q₂ h₁ h₂ hsync s₁ s₂ hs) (fun _ _ hp => hp.1))

end lifts

/-! ### From invariant triples to `support` statements

Most `simulateQ` rules in `VCVio.ProgramLogic.Relational.SimulateQ` state invariant
preservation in terms of `support`. The lemmas below turn invariant triples, as `vcgen` proves
them, into those statements. -/

/-- If every query of a `StateT` handler preserves an invariant `Inv` as a unary triple, then
every outcome in the `support` of a query run from a state satisfying `Inv` ends in a state
satisfying `Inv`.

This is the preservation hypothesis of `relTriple_simulateQ_run_of_impl_eq_preservesInv` and
similar rules. The proof goes through `triple_stateT_iff_forall_support`. -/
theorem support_preservesInv_of_triple
    {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {σ : Type}
    (impl : QueryImpl spec (StateT σ (OracleComp spec₁)))
    (Inv : σ → Prop)
    (h : ∀ (t : spec.Domain),
      ⦃ fun s' => Inv s' ⦄ (impl t : StateT σ (OracleComp spec₁) (spec.Range t))
      ⦃ fun _ s' => Inv s' ⦄) :
    ∀ (t : spec.Domain) (s : σ), Inv s →
      ∀ z ∈ support ((impl t).run s), Inv z.2 := by
  intro t s hs z hz
  exact (triple_stateT_iff_forall_support ..).mp (h t) s hs z.1 z.2 hz

/-- `WriterT` version of `support_preservesInv_of_triple`. An invariant triple for each query
of a handler with a monoid writer gives `QueryImpl.WriterPreservesInv`, the hypothesis of
`OracleComp.simulateQ_run_writerPreservesInv`. -/
theorem writerPreservesInv_of_triple
    {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {ω : Type} [Monoid ω]
    (impl : QueryImpl spec (WriterT ω (OracleComp spec)))
    (Inv : ω → Prop)
    (h : ∀ (t : spec.Domain),
      ⦃ fun s => Inv s ⦄ (impl t : WriterT ω (OracleComp spec) (spec.Range t))
      ⦃ fun _ s' => Inv s' ⦄) :
    QueryImpl.WriterPreservesInv impl Inv := by
  intro t s₀ hs₀ z hz
  exact (triple_writerT_iff_forall_support_monoid ..).mp (h t) s₀ hs₀ z.1 z.2 hz

/-- If two handlers give the same run on every state satisfying an invariant `Inv`, and a unary
triple shows that the second handler preserves `Inv`, then from a state satisfying `Inv` the two
runs of `simulateQ` on any computation are identical (`EqRel`).

This is `relTriple_simulateQ_run_eqRel_of_impl_eq_preservesInv` with the preservation
hypothesis given as a triple instead of a statement about `support`. -/
theorem relTriple_simulateQ_run_of_impl_eq_triple
    {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {σ : Type}
    (impl₁ impl₂ : QueryImpl spec (StateT σ ProbComp))
    (Inv : σ → Prop)
    (oa : OracleComp spec α)
    (himpl_eq : ∀ (t : spec.Domain) (s : σ), Inv s → (impl₁ t).run s = (impl₂ t).run s)
    (hpres₂ : ∀ (t : spec.Domain),
      ⦃ fun s' => Inv s' ⦄ (impl₂ t : StateT σ ProbComp (spec.Range t))
      ⦃ fun _ s' => Inv s' ⦄)
    (s : σ) (hs : Inv s) :
    RelTriple
      ((simulateQ impl₁ oa).run s)
      ((simulateQ impl₂ oa).run s)
      (EqRel (α × σ)) :=
  relTriple_simulateQ_run_eqRel_of_impl_eq_preservesInv
    impl₁ impl₂ Inv oa himpl_eq
    (support_preservesInv_of_triple impl₂ Inv hpres₂)
    s hs

/-! ## Smoke tests -/

section SmokeTests

variable {ι : Type} {spec : OracleSpec.{0, 0} ι}
  [OracleSpec.AnswerMeasure spec]
  [∀ t, Finite (spec.Range t)]
variable [DecidableEq ι]

/-- Smoke test: independent product coupling for two `cachingOracle` runs
on possibly different initial caches. The cache-monotonicity invariant
holds on each side via `cachingOracle_triple`; the output values are not
synced (caching is non-deterministic). -/
private example
    (t : spec.Domain) (cache_a cache_b : QueryCache spec) :
    RelTriple
      ((cachingOracle t :
        StateT (QueryCache spec) (OracleComp spec) (spec.Range t)).run cache_a)
      ((cachingOracle t :
        StateT (QueryCache spec) (OracleComp spec) (spec.Range t)).run cache_b)
      (fun p₁ p₂ =>
        (cache_a ≤ p₁.2 ∧ p₁.2 t = some p₁.1) ∧
        (cache_b ≤ p₂.2 ∧ p₂.2 t = some p₂.1)) :=
  relTriple_run_of_triple
    (mx₁ := cachingOracle t) (mx₂ := cachingOracle t)
    (s₁ := cache_a) (s₂ := cache_b)
    (P₁ := fun cache => cache_a ≤ cache)
    (P₂ := fun cache => cache_b ≤ cache)
    (Q₁ := fun v cache' => cache_a ≤ cache' ∧ cache' t = some v)
    (Q₂ := fun v cache' => cache_b ≤ cache' ∧ cache' t = some v)
    (hP₁ := le_refl _) (hP₂ := le_refl _)
    (h₁ := cachingOracle_triple t cache_a)
    (h₂ := cachingOracle_triple t cache_b)

/-- Smoke test: synchronized coupling for two `seededOracle` runs starting
from the same seed `seed₀` with `seed₀ t = u :: us`. By
`seededOracle_triple_of_cons`, both runs deterministically pop the head
value, so the output values and post-states coincide. -/
private example
    (t : spec.Domain) (u : spec.Range t) (us : List (spec.Range t))
    (seed₀ : QuerySeed spec) (h : seed₀ t = u :: us) :
    RelTriple
      ((seededOracle t :
        StateT (QuerySeed spec) (OracleComp spec) (spec.Range t)).run seed₀)
      ((seededOracle t :
        StateT (QuerySeed spec) (OracleComp spec) (spec.Range t)).run seed₀)
      (fun p₁ p₂ => p₁ = p₂) :=
  relTriple_post_mono
    (relTriple_run_of_triple
      (mx₁ := seededOracle t) (mx₂ := seededOracle t)
      (s₁ := seed₀) (s₂ := seed₀)
      (P₁ := fun seed => seed = seed₀) (P₂ := fun seed => seed = seed₀)
      (Q₁ := fun v seed' => v = u ∧ seed' = Function.update seed₀ t us)
      (Q₂ := fun v seed' => v = u ∧ seed' = Function.update seed₀ t us)
      rfl rfl
      (seededOracle_triple_of_cons t u us seed₀ h)
      (seededOracle_triple_of_cons t u us seed₀ h))
    (fun _ _ ⟨⟨hv₁, hseed₁'⟩, hv₂, hseed₂'⟩ =>
      Prod.ext (hv₁.trans hv₂.symm) (hseed₁'.trans hseed₂'.symm))

/-- Smoke test: independent product coupling for two `loggingOracle` runs.
The log-extension postcondition (`log' = log₀ ++ [⟨t, v⟩]`) holds on each
side via `loggingOracle_triple`; the output values are not synced
(`loggingOracle` makes a fresh live query on every call). -/
private example
    (t : spec.Domain) (log_a log_b : QueryLog spec) :
    RelTriple
      (loggingOracle t :
        WriterT (QueryLog spec) (OracleComp spec) (spec.Range t)).run
      (loggingOracle t :
        WriterT (QueryLog spec) (OracleComp spec) (spec.Range t)).run
      (fun p₁ p₂ =>
        log_a ++ p₁.2 = log_a ++ [⟨t, p₁.1⟩] ∧
        log_b ++ p₂.2 = log_b ++ [⟨t, p₂.1⟩]) := by
  refine relTriple_run_writerT_of_triple
    (mx₁ := (loggingOracle t : WriterT _ (OracleComp spec) _))
    (mx₂ := (loggingOracle t : WriterT _ (OracleComp spec) _))
    (s₁ := log_a) (s₂ := log_b)
    (P₁ := fun log => log = log_a) (P₂ := fun log => log = log_b)
    (Q₁ := fun v log' => log' = log_a ++ [⟨t, v⟩])
    (Q₂ := fun v log' => log' = log_b ++ [⟨t, v⟩])
    rfl rfl ?_ ?_
  · exact loggingOracle_triple t log_a
  · exact loggingOracle_triple t log_b

/-- Smoke test: independent product coupling for two `countingOracle`
runs. Each side's count increments by `QueryCount.single t` via
`countingOracle_triple`; the returned values are not synced (fresh
`query` on each side). -/
private example
    (t : spec.Domain) (qc_a qc_b : QueryCount ι) :
    RelTriple
      (countingOracle t :
        AddWriterT (QueryCount ι) (OracleComp spec) (spec.Range t)).run
      (countingOracle t :
        AddWriterT (QueryCount ι) (OracleComp spec) (spec.Range t)).run
      (fun p₁ p₂ =>
        (qc_a : QueryCount ι) + Multiplicative.toAdd p₁.2 = qc_a + QueryCount.single t ∧
        (qc_b : QueryCount ι) + Multiplicative.toAdd p₂.2 = qc_b + QueryCount.single t) := by
  refine relTriple_post_mono
    (relTriple_run_writerT_of_triple_monoid
      (mx₁ := (countingOracle t : WriterT _ (OracleComp spec) _))
      (mx₂ := (countingOracle t : WriterT _ (OracleComp spec) _))
      (s₁ := Multiplicative.ofAdd qc_a) (s₂ := Multiplicative.ofAdd qc_b)
      (P₁ := fun qc => Multiplicative.toAdd qc = qc_a)
      (P₂ := fun qc => Multiplicative.toAdd qc = qc_b)
      (Q₁ := fun _v qc' => Multiplicative.toAdd qc' = qc_a + QueryCount.single t)
      (Q₂ := fun _v qc' => Multiplicative.toAdd qc' = qc_b + QueryCount.single t)
      rfl rfl
      (countingOracle_triple t qc_a)
      (countingOracle_triple t qc_b))
    (fun ⟨_, w₁⟩ ⟨_, w₂⟩ ⟨h₁, h₂⟩ => by
      simpa only [toAdd_mul, toAdd_ofAdd] using And.intro h₁ h₂)

/-- Smoke test: independent product coupling for two `costOracle` runs
with the same cost function `costFn`. Each side's accumulator multiplies
by `costFn t` via `costOracle_triple`; values are not synced. -/
private example {ω : Type} [Monoid ω]
    (costFn : spec.Domain → ω) (t : spec.Domain) (s_a s_b : ω) :
    RelTriple
      (costOracle costFn t : WriterT ω (OracleComp spec) (spec.Range t)).run
      (costOracle costFn t : WriterT ω (OracleComp spec) (spec.Range t)).run
      (fun p₁ p₂ =>
        s_a * p₁.2 = s_a * costFn t ∧
        s_b * p₂.2 = s_b * costFn t) :=
  relTriple_run_writerT_of_triple_monoid
    (mx₁ := (costOracle costFn t : WriterT _ (OracleComp spec) _))
    (mx₂ := (costOracle costFn t : WriterT _ (OracleComp spec) _))
    (s₁ := s_a) (s₂ := s_b)
    (P₁ := fun s => s = s_a) (P₂ := fun s => s = s_b)
    (Q₁ := fun _v s' => s' = s_a * costFn t)
    (Q₂ := fun _v s' => s' = s_b * costFn t)
    rfl rfl
    (costOracle_triple costFn t s_a)
    (costOracle_triple costFn t s_b)

/-! ### Whole-program `WriterT` smoke tests -/

/-- Smoke test: two `countingOracle` simulations on the same program `oa`
agree on outputs and on accumulated counts under the diagonal coupling.
Uses `relTriple_simulateQ_run_writerT` with `R_writer = Eq`, which is
trivially reflexive and closed under the monoid operation. The per-query
triple is supplied by `relTriple_refl`. -/
private example {α : Type} (oa : OracleComp spec α) :
    RelTriple
      (simulateQ
        (countingOracle :
          QueryImpl spec (AddWriterT (QueryCount ι) (OracleComp spec))) oa).run
      (simulateQ
        (countingOracle :
          QueryImpl spec (AddWriterT (QueryCount ι) (OracleComp spec))) oa).run
      (fun p₁ p₂ => p₁.1 = p₂.1 ∧ p₁.2 = p₂.2) := by
  refine relTriple_simulateQ_run_writerT
    (impl₁ := countingOracle) (impl₂ := countingOracle)
    (R_writer := fun (w₁ w₂ : Multiplicative (QueryCount ι)) => w₁ = w₂)
    rfl (by rintro _ _ _ _ rfl rfl; rfl) oa ?_
  intro t
  refine relTriple_post_mono
    (relTriple_refl (spec₁ := spec)
      (oa := (countingOracle t :
        AddWriterT (QueryCount ι) (OracleComp spec) (spec.Range t)).run)) ?_
  rintro ⟨a, w⟩ ⟨b, w'⟩ heq
  simpa only [EqRel, Prod.mk.injEq] using heq

/-- Smoke test: two `costOracle` simulations on the same program `oa`
with the same cost function agree on outputs and on accumulated costs
under the diagonal coupling. -/
private example {ω : Type} [Monoid ω]
    (costFn : spec.Domain → ω) {α : Type} (oa : OracleComp spec α) :
    RelTriple
      (simulateQ
        (costOracle costFn :
          QueryImpl spec (WriterT ω (OracleComp spec))) oa).run
      (simulateQ
        (costOracle costFn :
          QueryImpl spec (WriterT ω (OracleComp spec))) oa).run
      (fun p₁ p₂ => p₁.1 = p₂.1 ∧ p₁.2 = p₂.2) := by
  refine relTriple_simulateQ_run_writerT
    (impl₁ := costOracle costFn) (impl₂ := costOracle costFn)
    (R_writer := fun (w₁ w₂ : ω) => w₁ = w₂)
    rfl (by rintro _ _ _ _ rfl rfl; rfl) oa ?_
  intro t
  refine relTriple_post_mono
    (relTriple_refl (spec₁ := spec)
      (oa := (costOracle costFn t :
        WriterT ω (OracleComp spec) (spec.Range t)).run)) ?_
  rintro ⟨a, w⟩ ⟨b, w'⟩ heq
  simpa only [EqRel, Prod.mk.injEq] using heq

/-- Smoke test: `relTriple_simulateQ_run_writerT_of_impl_eq` gives a
trivial, single-line proof of diagonal coupling when the two handlers
are literally equal. This is the cleanest path to output+writer equality
for same-handler simulations. -/
private example {α : Type} (oa : OracleComp spec α) :
    RelTriple
      (simulateQ
        (countingOracle :
          QueryImpl spec (AddWriterT (QueryCount ι) (OracleComp spec))) oa).run
      (simulateQ
        (countingOracle :
          QueryImpl spec (AddWriterT (QueryCount ι) (OracleComp spec))) oa).run
      (EqRel (α × Multiplicative (QueryCount ι))) :=
  relTriple_simulateQ_run_writerT_of_impl_eq (spec₁ := spec)
    countingOracle countingOracle (fun _ => rfl) oa

end SmokeTests

end OracleComp.ProgramLogic.Relational
