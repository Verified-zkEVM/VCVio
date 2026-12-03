/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.OracleComp.SimSemantics.WriterT.Core

/-!
# Invariants of `WriterT` handlers

This file defines when a writer handler preserves a predicate `Inv : ω → Prop` on its accumulated
log, and proves that the property passes from single queries to whole simulations. A writer
handler emits an increment `w` with each answer. If the log before the call is `s₀`, the log after
the call is `s₀ * w`. This order matters for a noncommutative monoid. For example,
`OracleSpec.countingOracle` accumulates query counts in `Multiplicative (OracleSpec.QueryCount ι)`,
and `costOracle` accumulates costs in an arbitrary monoid.

For `StateT`, `QueryImpl.PreservesInv` restricts the state passed to each call. A writer handler
takes only the query as input. Its preservation condition says that every possible increment
extends each log satisfying `Inv` to another log satisfying `Inv`.

## Main definitions

* `QueryImpl.WriterPreservesInv impl Inv`: for a handler in `WriterT ω (OracleComp spec)`, every
  possible increment of every query extends each log satisfying `Inv` to a log satisfying `Inv`.

## Main statements

* `OracleComp.simulateQ_run_writerPreservesInv`: if `impl` preserves `Inv`, the log `w` of every
  possible outcome of a run satisfies `Inv (s₀ * w)` for each `s₀` satisfying `Inv`.
* `QueryImpl.WriterPreservesInv.of_mul_closed`: when `Inv` is closed under multiplication, it is
  enough that each increment satisfies `Inv`.
-/

@[expose] public section

noncomputable section

open OracleComp OracleSpec

open scoped OracleSpec.PrimitiveQuery

namespace QueryImpl

/-- `WriterPreservesInv impl Inv` means that every query preserves `Inv` on the accumulated log:
for each `s₀` satisfying `Inv` and each possible outcome `(a, w)` of `(impl t).run`, the extended
log `s₀ * w` satisfies `Inv`. By `OracleComp.simulateQ_run_writerPreservesInv`, whole runs then
preserve `Inv`. -/
def WriterPreservesInv {ι : Type} {spec : OracleSpec ι} {ω : Type} [Monoid ω]
    (impl : QueryImpl spec (WriterT ω (OracleComp spec))) (Inv : ω → Prop) : Prop :=
  ∀ t s₀, Inv s₀ → ∀ z ∈ support (impl t).run, Inv (s₀ * z.2)

lemma WriterPreservesInv.trivial {ι : Type} {spec : OracleSpec ι} {ω : Type}
    [Monoid ω] (impl : QueryImpl spec (WriterT ω (OracleComp spec))) :
    WriterPreservesInv impl (fun _ => True) :=
  fun _ _ _ _ _ => True.intro

lemma WriterPreservesInv.and
    {ι : Type} {spec : OracleSpec ι} {ω : Type} [Monoid ω]
    {impl : QueryImpl spec (WriterT ω (OracleComp spec))} {P Q : ω → Prop}
    (hP : WriterPreservesInv impl P) (hQ : WriterPreservesInv impl Q) :
    WriterPreservesInv impl (fun s => P s ∧ Q s) :=
  fun t s₀ ⟨hp, hq⟩ z hz => ⟨hP t s₀ hp z hz, hQ t s₀ hq z hz⟩

/-- `WriterPreservesInv` from an unconditional per-query witness. Analogous
to `PreservesInv.of_forall`: if every reachable increment `z.2` satisfies
`Inv (s₀ * z.2)` for *any* starting `s₀` regardless of whether `Inv s₀`
holds, then `Inv` is preserved. -/
lemma WriterPreservesInv.of_forall
    {ι : Type} {spec : OracleSpec ι} {ω : Type} [Monoid ω]
    {impl : QueryImpl spec (WriterT ω (OracleComp spec))} {Inv : ω → Prop}
    (h : ∀ t s₀ z, z ∈ support (impl t).run → Inv (s₀ * z.2)) :
    WriterPreservesInv impl Inv :=
  fun t s₀ _ z hz => h t s₀ z hz

/-- If `Inv` is closed under multiplication and holds on every supported query increment,
appending an increment preserves `Inv`. For example, membership in a submonoid is closed
under multiplication, so it suffices to check that each query emits a member. -/
lemma WriterPreservesInv.of_mul_closed {ι : Type} {spec : OracleSpec ι}
    {ω : Type} [Monoid ω] {impl : QueryImpl spec (WriterT ω (OracleComp spec))} {Inv : ω → Prop}
    (hClosed : ∀ a b, Inv a → Inv b → Inv (a * b))
    (hPerQuery : ∀ t z, z ∈ support (impl t).run → Inv z.2) :
    WriterPreservesInv impl Inv :=
  fun t s₀ hs₀ z hz => hClosed s₀ z.2 hs₀ (hPerQuery t z hz)

/-! Note on composition. Unlike `PreservesInv.compose`, we do not provide a
compose analogue for `WriterPreservesInv`: the definition is keyed to a
single `spec` appearing both as the source of queries and as the inner
`OracleComp spec` monad of the writer. Composition via `∘ₛ` changes the
query spec but not the inner writer monad, so the composite signature no
longer matches `WriterPreservesInv`'s. The intended idiom is to compose
on the underlying `OracleComp` layer (e.g. via `simulateQ_compose`) and
then apply `simulateQ_run_writerPreservesInv` to the composite computation. -/

end QueryImpl

namespace OracleComp

open QueryImpl

/-- If `Inv s₀` and each query preserves `Inv`, then every supported outcome `(a, w)`
of the simulation satisfies `Inv (s₀ * w)`. Taking `s₀ = 1` gives `Inv w` for the emitted
log whenever `Inv 1` holds. -/
theorem simulateQ_run_writerPreservesInv
    {ι : Type} {spec : OracleSpec ι} {ω α : Type} [Monoid ω]
    (impl : QueryImpl spec (WriterT ω (OracleComp spec))) (Inv : ω → Prop)
    (himpl : QueryImpl.WriterPreservesInv impl Inv) :
    ∀ oa : OracleComp spec α,
    ∀ s₀, Inv s₀ →
      ∀ z ∈ support (simulateQ impl oa).run, Inv (s₀ * z.2) := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro s₀ hs₀ z hz
      obtain rfl : z = (a, (1 : ω)) := by simpa [simulateQ_pure, WriterT.run_pure] using hz
      simpa only [mul_one] using hs₀
  | query_bind t oa ih =>
      intro s₀ hs₀ z hz
      simp only [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind, support_bind,
        support_map, Set.mem_iUnion, Set.mem_image, Prod.exists, exists_prop] at hz
      obtain ⟨u, w, hus, v, w', hvs, rfl⟩ := hz
      simpa only [mul_assoc] using ih u (s₀ * w) (himpl t s₀ hs₀ (u, w) hus) (v, w') hvs

end OracleComp
