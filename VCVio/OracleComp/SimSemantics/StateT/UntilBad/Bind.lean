/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.OracleComp.SimSemantics.StateT.UntilBad

/-!
# A common random continuation after domination until bad

This file proves `QueryImpl.DominatedUntilBad.prEvent_simulateQ_run_bind_le_map_or_bad`, which
extends the event form of domination until bad
(`QueryImpl.DominatedUntilBad.prEvent_simulateQ_run_le_map_or_bad`) by a random continuation.
Suppose `impl₁` is dominated by `impl₂` until `bad` through `f`, and run the same continuation
`F : α × σ₂ → ProbComp γ` on the output and final state of each run, with the final state of
the run of `impl₁` mapped through `f`. The continuation may read the whole state. Then an event
of the result after the run of `impl₂` has at most the probability of the same event, or `bad`
of the final state, after the run of `impl₁`.

The bound uses that a `ProbComp` continuation never fails: it keeps the probability of the bad
final states unchanged. A continuation that reports an error as an ordinary return value is
covered.
-/

public section

open OracleComp MeasureTheory

namespace QueryImpl.DominatedUntilBad

/-- If `impl₁` is dominated by `impl₂` until `bad` through `f` and preserves `inv` and `bad`, run
the same continuation `F` on the output and final state of each run, with the final state of the
run of `impl₁` mapped through `f`. From a state `s` satisfying `inv`, an event of the result after
the run of `impl₂` from `f s` has at most the probability of the same event, or `bad` of the
final state, after the run of `impl₁` from `s`. `F` may read the whole state. -/
theorem prEvent_simulateQ_run_bind_le_map_or_bad
    {ι : Type} {spec : OracleSpec ι} {σ₁ σ₂ α γ : Type}
    {impl₁ : QueryImpl spec (StateT σ₁ ProbComp)}
    {impl₂ : QueryImpl spec (StateT σ₂ ProbComp)}
    {f : σ₁ → σ₂} {inv bad : σ₁ → Prop}
    (h : DominatedUntilBad impl₁ impl₂ f inv bad)
    (hinv : PreservesInv impl₁ inv) (hbad : PreservesInv impl₁ bad)
    (oa : OracleComp spec α) (s : σ₁) (hs : inv s)
    (F : (α × σ₂) → ProbComp γ) (P : γ → Prop) :
    Pr{let z ← (simulateQ impl₂ oa).run (f s); let y ← F z}[P y] ≤
      Pr{let z ← (simulateQ impl₁ oa).run s; let y ← F (z.1, f z.2)}[P y ∨ bad z.2] :=
  prEvent_bind_le_or_bad_of_dominated _ _ (fun z => (z.1, f z.2)) (fun z => bad z.2)
    (h.prEvent_simulateQ_run_map_and_not_bad_le hinv hbad oa s hs) F P

end QueryImpl.DominatedUntilBad
