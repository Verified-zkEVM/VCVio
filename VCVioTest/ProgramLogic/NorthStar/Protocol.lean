/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.ProgramLogic.Tactics
public import VCVio.OracleComp.SimSemantics.StateT.Measure

/-!
# North star, tier 7: interactive protocols

Steps of completeness and soundness proofs for interactive protocols run against a shared oracle,
in the form they take in ArkLib. A protocol there is an `OptionT` program over the sum of a shared
oracle and the verifier's challenges. It runs under `impl + QueryImpl.liftTarget (StateT σ
ProbComp) ch` from an initial state drawn by `init`, and the output is kept:
`OptionT.mk ((·.1) <$> (simulateQ _ oa.run).run s)`. A paper reads these steps off the protocol:
an honest run that always accepts does so with probability one, a run that always rejects has no
mass, challenges are answered by the challenge sampler, and a bound for every challenge bounds the
average over a uniform one.

| | `pvcgen` alone | with a hint | gap |
|---|---|---|---|
| Interactive protocols | 2 | 0 | 12 |

A single challenge query closes, since the sum of handlers routes a query by its summand, and so
does a bound after an opaque prefix whose continuations are bounded by a hypothesis. The goals
`pvcgen` leaves state membership in a support as `MonadAttach.CanReturn`, in the hypotheses too.
The gaps have four causes.

* **Events of an `OptionT` run decided by its support.** An event of `OptionT.mk mx` has
  probability one, zero or more than zero exactly when a condition on the support of `mx` holds
  (`OptionT.prEvent_mk_eq_one_iff`, `OptionT.prEvent_mk_eq_zero_iff`,
  `OptionT.prEvent_mk_pos_iff`), and a stateful simulation only shrinks the support
  (`support_simulateQ_run'_subset`). `pvcgen` uses none of these: it writes the event as an
  expectation and stops.
* **The support of an `OptionT` bind.** `pvcgen` unfolds `(ob >>= oc).run` to
  `Option.elimM ob.run (pure none) fun b => (oc b).run` and does not split membership in its
  support on the first stage.
* **Runs of lifted programs under a sum of handlers.** A program lifted into one summand runs as
  under that summand's handler (`QueryImpl.simulateQ_add_liftM_left`,
  `QueryImpl.simulateQ_add_liftM_right`, `QueryImpl.simulateQ_add_liftComp_left`). These equations
  are not `@[simp]`, since as global rules they change the normal form other proofs rely on, and
  `pvcgen` does not use them.
* **A bound after a uniform draw.** `pvcgen` writes the draw as an average
  `(∑' a, _) / Nat.card α` before it uses the bound in context, the step that the `Calculation`
  tier also misses (`prEvent_bind_le_of_forall_le`).
-/

public section

open OracleSpec OracleComp OracleComp.ProgramLogic ENNReal
open scoped OracleComp.ProgramLogic

namespace VCVioTest.ProgramLogic.NorthStar.Protocol

/-! ## Completeness -/

/- gap(pvcgen, 2026-12-07): an honest run that returns an accepted value on every path accepts with
probability one, from any sampled state and under any handler. Missing: reducing a probability-one
event of `OptionT.mk` to the support through the simulation
(`OptionT.prEvent_mk_simulateQ_run'_eq_one_of_support`). -/
example {ι σ α : Type} {spec : OracleSpec ι} (init : ProbComp σ)
    (impl : QueryImpl spec (StateT σ ProbComp)) (oa : OracleComp spec (Option α)) (p : α → Prop)
    (h : ∀ o ∈ support oa, ∃ a, o = some a ∧ p a) :
    Pr{let a ← OptionT.mk (do let s ← init; (simulateQ impl oa).run' s)}[p a] = 1 := by
  fail_if_success (pvcgen; done)
  exact OptionT.prEvent_mk_simulateQ_run'_eq_one_of_support init impl oa p h

/- gap(pvcgen, 2026-12-07): the same in ArkLib's form, with the challenges answered by `ch` and the
initial state drawn inside `OptionT`. Missing: as above, and merging `liftM init` and the
`OptionT.mk` after it into one `OptionT.mk`. -/
example {ι ιc σ α : Type} {oSpec : OracleSpec ι} {chSpec : OracleSpec ιc} (init : ProbComp σ)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (ch : QueryImpl chSpec ProbComp)
    (oa : OptionT (OracleComp (oSpec + chSpec)) α) (p : α → Prop)
    (h : ∀ o ∈ support oa.run, ∃ a, o = some a ∧ p a) :
    1 ≤ Pr{let s ← liftM init; let z ← OptionT.mk ((fun x : Option α × σ ↦ x.1) <$>
        (simulateQ (impl + QueryImpl.liftTarget (StateT σ ProbComp) ch) oa.run).run s)}[p z] := by
  fail_if_success (pvcgen; done)
  refine le_of_eq (Eq.symm ?_)
  convert OptionT.prEvent_mk_simulateQ_run'_eq_one_of_support init
    (impl + QueryImpl.liftTarget (StateT σ ProbComp) ch) oa.run p h using 2
  apply OptionT.ext
  simp [StateT.run']
  rfl

/- gap(pvcgen, 2026-12-07): a two-stage protocol is complete when each stage is, as for a sequential
composition. Missing: as above, and the support of an `OptionT` bind (next example). -/
example {ι ιc σ α β : Type} {oSpec : OracleSpec ι} {chSpec : OracleSpec ιc} (init : ProbComp σ)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (ch : QueryImpl chSpec ProbComp)
    (ob : OptionT (OracleComp (oSpec + chSpec)) β)
    (oc : β → OptionT (OracleComp (oSpec + chSpec)) α)
    (q : β → Prop) (p : α → Prop)
    (hb : ∀ o ∈ support ob.run, ∃ b, o = some b ∧ q b)
    (hc : ∀ b, q b → ∀ o ∈ support (oc b).run, ∃ a, o = some a ∧ p a) :
    1 ≤ Pr{let s ← liftM init; let z ← OptionT.mk ((fun x : Option α × σ ↦ x.1) <$>
        (simulateQ (impl + QueryImpl.liftTarget (StateT σ ProbComp) ch)
          (ob >>= oc).run).run s)}[p z] := by
  fail_if_success (pvcgen; done)
  have hs : ∀ o ∈ support (ob >>= oc).run, ∃ a, o = some a ∧ p a := by
    intro o ho
    simp only [OptionT.run_bind, Option.elimM, support_bind, Set.mem_iUnion] at ho
    obtain ⟨o', ho', ho⟩ := ho
    obtain ⟨b, rfl, hqb⟩ := hb o' ho'
    exact hc b hqb o (by simpa using ho)
  refine le_of_eq (Eq.symm ?_)
  convert OptionT.prEvent_mk_simulateQ_run'_eq_one_of_support init
    (impl + QueryImpl.liftTarget (StateT σ ProbComp) ch) (ob >>= oc).run p hs using 2
  apply OptionT.ext
  simp [StateT.run']
  rfl

/- gap(pvcgen, 2026-12-07): the support condition of the previous example. Missing: splitting
membership in the support of `Option.elimM ob.run (pure none) _`, which `pvcgen` unfolds the bind
to, on the first stage. -/
example {ι α β : Type} {spec : OracleSpec ι}
    (ob : OptionT (OracleComp spec) β) (oc : β → OptionT (OracleComp spec) α)
    (q : β → Prop) (p : α → Prop)
    (hb : ∀ o ∈ support ob.run, ∃ b, o = some b ∧ q b)
    (hc : ∀ b, q b → ∀ o ∈ support (oc b).run, ∃ a, o = some a ∧ p a) :
    ∀ o ∈ support (ob >>= oc).run, ∃ a, o = some a ∧ p a := by
  fail_if_success (pvcgen; done)
  intro o ho
  simp only [OptionT.run_bind, Option.elimM, support_bind, Set.mem_iUnion] at ho
  obtain ⟨o', ho', ho⟩ := ho
  obtain ⟨b, rfl, hqb⟩ := hb o' ho'
  exact hc b hqb o (by simpa using ho)

/-! ## Rejection and mass -/

/- gap(pvcgen, 2026-12-07): a run that always rejects has no mass. Missing:
`OptionT.prEvent_mk_eq_zero_iff` and `support_simulateQ_run'_subset`. -/
example {ι ιc σ α : Type} {oSpec : OracleSpec ι} {chSpec : OracleSpec ιc} (s : σ)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (ch : QueryImpl chSpec ProbComp)
    (oa : OptionT (OracleComp (oSpec + chSpec)) α)
    (h : ∀ o ∈ support oa.run, o = none) :
    Pr{let _ ← OptionT.mk ((fun x ↦ x.1) <$>
        (simulateQ (impl + QueryImpl.liftTarget (StateT σ ProbComp) ch) oa.run).run s)}[True] =
      0 := by
  fail_if_success (pvcgen; done)
  rw [OptionT.prEvent_mk_eq_zero_iff]
  intro x hx _
  have hx' : some x ∈ support
      ((simulateQ (impl + QueryImpl.liftTarget (StateT σ ProbComp) ch) oa.run).run' s) := hx
  exact absurd (h _ (support_simulateQ_run'_subset _ _ _ hx')) (by simp)

/- gap(pvcgen, 2026-12-07): a run that never rejects has mass one. Missing:
`OptionT.prEvent_mk_eq_one_iff` and `support_simulateQ_run'_subset`. -/
example {ι ιc σ α : Type} {oSpec : OracleSpec ι} {chSpec : OracleSpec ιc} (s : σ)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (ch : QueryImpl chSpec ProbComp)
    (oa : OptionT (OracleComp (oSpec + chSpec)) α)
    (h : ∀ o ∈ support oa.run, o.isSome) :
    Pr{let _ ← OptionT.mk ((fun x ↦ x.1) <$>
        (simulateQ (impl + QueryImpl.liftTarget (StateT σ ProbComp) ch) oa.run).run s)}[True] =
      1 := by
  fail_if_success (pvcgen; done)
  rw [OptionT.prEvent_mk_eq_one_iff]
  intro o ho
  have ho' : o ∈ support
      ((simulateQ (impl + QueryImpl.liftTarget (StateT σ ProbComp) ch) oa.run).run' s) := ho
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.mp (h o (support_simulateQ_run'_subset _ _ _ ho'))
  exact ⟨a, rfl, trivial⟩

/-! ## Runs of lifted programs

A computation over one summand, lifted into the sum of the shared oracle and the challenges. -/

/- gap(pvcgen, 2026-12-07): a program over the shared oracle, lifted into the sum, runs as under
`impl` alone. Missing: `QueryImpl.simulateQ_add_liftM_left`. -/
example {ι ιc σ β : Type} {oSpec : OracleSpec ι} {chSpec : OracleSpec ιc} (s : σ)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (ch : QueryImpl chSpec ProbComp)
    (oa : OracleComp oSpec β) (p : β × σ → Prop) :
    Pr{let z ← (simulateQ (impl + QueryImpl.liftTarget (StateT σ ProbComp) ch)
        (liftM oa : OracleComp (oSpec + chSpec) β)).run s}[p z] =
      Pr{let z ← (simulateQ impl oa).run s}[p z] := by
  fail_if_success (pvcgen; done)
  rw [QueryImpl.simulateQ_add_liftM_left]

/- gap(pvcgen, 2026-12-07): a program over the challenges runs under `ch` and leaves the state
unchanged. Missing: `QueryImpl.simulateQ_add_liftM_right`, after which `pvcgen` closes the goal. -/
example {ι ιc σ β : Type} {oSpec : OracleSpec ι} {chSpec : OracleSpec ιc} (s : σ)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (ch : QueryImpl chSpec ProbComp)
    (oc : OracleComp chSpec β) (p : β × σ → Prop) :
    Pr{let z ← (simulateQ (impl + QueryImpl.liftTarget (StateT σ ProbComp) ch)
        (liftM oc : OracleComp (oSpec + chSpec) β)).run s}[p z] =
      Pr{let c ← simulateQ ch oc}[p (c, s)] := by
  fail_if_success (pvcgen; done)
  rw [QueryImpl.simulateQ_add_liftM_right]
  pvcgen

/-- A single challenge query is answered by `ch`, and the state is unchanged. -/
example {ι ιc σ : Type} {oSpec : OracleSpec ι} {chSpec : OracleSpec ιc} (s : σ)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (ch : QueryImpl chSpec ProbComp)
    (t : ιc) (p : chSpec.Range t × σ → Prop) :
    Pr{let z ← (simulateQ (impl + QueryImpl.liftTarget (StateT σ ProbComp) ch)
        (query (spec := oSpec + chSpec) (Sum.inr t))).run s}[p z] =
      Pr{let u ← ch t}[p (u, s)] := by
  pvcgen

/- gap(pvcgen, 2026-12-07): a round, a prover's computation over the shared oracle and then a
challenge. Missing: the two equations of the first two examples, after which `pvcgen` closes the
goal. -/
example {ι ιc σ β γ : Type} {oSpec : OracleSpec ι} {chSpec : OracleSpec ιc} (s : σ)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (ch : QueryImpl chSpec ProbComp)
    (oa : OracleComp oSpec β) (oc : β → OracleComp chSpec γ) (p : (β × γ) × σ → Prop) :
    Pr{let z ← (simulateQ (impl + QueryImpl.liftTarget (StateT σ ProbComp) ch)
        (do let b ← (liftM oa : OracleComp (oSpec + chSpec) β)
            let c ← (liftM (oc b) : OracleComp (oSpec + chSpec) γ)
            pure (b, c))).run s}[p z] =
      Pr{let z ← (simulateQ impl oa).run s; let c ← simulateQ ch (oc z.1)}[p ((z.1, c), z.2)] := by
  fail_if_success (pvcgen; done)
  simp only [simulateQ_bind, simulateQ_pure, QueryImpl.simulateQ_add_liftM_left,
    QueryImpl.simulateQ_add_liftM_right]
  pvcgen

/- gap(pvcgen, 2026-12-07): the first example with `liftComp` in place of `liftM`. Missing:
`QueryImpl.simulateQ_add_liftComp_left`. -/
example {ι ιc σ β : Type} {oSpec : OracleSpec ι} {chSpec : OracleSpec ιc} (s : σ)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (ch : QueryImpl chSpec ProbComp)
    (oa : OracleComp oSpec β) (p : β × σ → Prop) :
    Pr{let z ← (simulateQ (impl + QueryImpl.liftTarget (StateT σ ProbComp) ch)
        (liftComp oa (oSpec + chSpec))).run s}[p z] =
      Pr{let z ← (simulateQ impl oa).run s}[p z] := by
  fail_if_success (pvcgen; done)
  rw [QueryImpl.simulateQ_add_liftComp_left]

/-! ## Soundness and averages -/

/-- A bound on the event after every output of a prefix bounds the event of the whole run. -/
example {ι α β : Type} {spec : OracleSpec ι} (H : QueryImpl spec ProbComp)
    (pre : OracleComp spec β) (k : β → OracleComp spec α) (ev : α → Prop) (ε : ℝ≥0∞)
    (h : ∀ b, Pr{let x ← simulateQ H (k b)}[ev x] ≤ ε) :
    Pr{let b ← simulateQ H pre; let x ← simulateQ H (k b)}[ev x] ≤ ε := by
  pvcgen

/- gap(pvcgen, 2026-12-07): a bound for every challenge bounds the event after a uniform challenge.
`pvcgen` stops at `(∑' a, wp⟦f a⟧ _) / Nat.card α ≤ ε`. Missing: `prEvent_bind_le_of_forall_le`. -/
example {α β : Type} [SampleableType α] (f : α → ProbComp β) (q : β → Prop) (ε : ℝ≥0∞)
    (h : ∀ a, Pr{let x ← f a}[q x] ≤ ε) :
    Pr{let a ← $ᵗ α; let x ← f a}[q x] ≤ ε := by
  fail_if_success (pvcgen; done)
  refine le_trans (le_of_eq ?_) (prEvent_bind_le_of_forall_le ($ᵗ α) f q h)
  simp [prEvent_bind_eq_tsum_prEvent]

/- gap(pvcgen, 2026-12-07): an event of an `OptionT` program has positive probability exactly when
some possible present value satisfies it. Missing: `OptionT.prEvent_mk_pos_iff`. -/
example {α : Type} (mx : OptionT ProbComp α) (p : α → Prop) :
    0 < Pr{let x ← mx}[p x] ↔ ∃ x ∈ support mx, p x := by
  fail_if_success (pvcgen; done)
  exact OptionT.prEvent_mk_pos_iff mx.run p

end VCVioTest.ProgramLogic.NorthStar.Protocol
