/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import VCVio.OracleComp.Coinductive.Machine
public import VCVio.OracleComp.Coinductive.Responder
public import PolyFun.PFunctor.Handler.Normalization

/-!
# Wired runs of oracle machines against responders

A wired run `M.runAgainst R k (r, s)` runs an oracle machine `M`, an adversary that can return a
result, against a stateful responder `R`, the challenger, with fuel `k`. Its state is the pair
of the responder state `r` and the machine state `s`. At each step:

* if the machine returns `b`, the run stops with `(some b, r)`;
* if the machine asks a query `t` and fuel remains, the responder draws an answer `u` and its
  next state `r'` together, and the run continues from `(r', next u)` with one less unit of
  fuel;
* if the machine asks a query and no fuel remains, the run stops with `(none, r)`.

The result is a `ProbComp` on pairs of the optional result and the final responder state, in
the order of `StateT.run`. The wired run is the machine's run `runWith` in the monad
`StateT R.State ProbComp` with the responder's handler, started from the responder state
(`OracleComp.OracleMachine.runAgainst_eq_runWith_run`). Its step equations follow from PolyFun's
lemmas about `runWith`.

The wired run stops as soon as the machine returns. A fixed number of rounds of
`OracleStrategy.iterateAgainst` would keep the responder running after that point, which changes
its state and, for a responder whose kernels lose mass, the total probability. The two runs
therefore differ in general on machines that return before the fuel runs out.

Moving a machine to another interface along a lens `w` (`DynComputation.wrap`) and running it
against `R` gives the same run as running the original machine against the responder
`R.pullback w` (`OracleComp.OracleMachine.runAgainst_wrap`). `OracleStrategy.reduce` is the
corresponding construction for strategies along an inclusion `spec ⊂ₒ superSpec`.

## Main definitions

* `OracleComp.OracleMachine.runAgainst`: the wired run of a machine against a responder with
  fuel `k`.

## Main statements

* `OracleComp.OracleMachine.runAgainst_of_view_return`: a state that returns `b` gives
  `pure (some b, r)` at every fuel.
* `OracleComp.OracleMachine.runAgainst_zero_of_view_query`: a state that asks a query gives
  `pure (none, r)` at fuel zero.
* `OracleComp.OracleMachine.runAgainst_succ_of_view_query`: a state that asks a query, at fuel
  `k + 1`, draws the responder's answer and next state and continues with fuel `k`.
* `OracleComp.OracleMachine.runAgainst_ofHandlerFamily`: against a responder whose state never
  changes, the wired run is the machine's run against the handler that the setup selects.
* `OracleComp.OracleMachine.runWith_wrap`, `OracleComp.OracleMachine.runAgainst_wrap`: running
  `M.wrap w` against `R` equals running `M` against `R.pullback w`.
-/

@[expose] public section

universe u

open OracleSpec PFunctor PFunctor.DynSystem

namespace OracleComp.OracleMachine

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}

/-! ## The wired run -/

/-- The wired run of a machine against a stateful responder with fuel `k`: the machine's run
`runWith` in `StateT R.State ProbComp` with the responder's handler, started from the responder
state. The input pair has the responder state first, as in `OracleStrategy.stepAgainst`. The
output pair is the optional result and the final responder state, in `StateT.run` order. The run
stops at the first returned value, as `runWith` does. -/
noncomputable def runAgainst (M : OracleMachine spec α β) (R : ProbResponder spec)
    [R.IsExecutable] (k : ℕ) (p : R.State × M.State) : ProbComp (Option β × R.State) :=
  (M.runWith R.toQueryImpl.toHandler k p.2).run p.1

/-- The wired run is, by definition, the machine's `runWith` in `StateT R.State ProbComp`, run
from the responder state `r`. -/
theorem runAgainst_eq_runWith_run (M : OracleMachine spec α β) (R : ProbResponder spec)
    [R.IsExecutable] (k : ℕ) (r : R.State) (s : M.State) :
    M.runAgainst R k (r, s) = (M.runWith R.toQueryImpl.toHandler k s).run r := rfl

/-- From a machine state that returns `b`, the wired run at every fuel is `pure (some b, r)`: it
returns `b` and leaves the responder state unchanged. -/
theorem runAgainst_of_view_return (M : OracleMachine spec α β) (R : ProbResponder spec)
    [R.IsExecutable]
    {s : M.State} {b : β} (hview : M.view s = Sum.inl b) (k : ℕ) (r : R.State) :
    M.runAgainst R k (r, s) = pure (some b, r) := by
  rw [runAgainst_eq_runWith_run, M.runWith_return R.toQueryImpl.toHandler k s b hview]
  simp only [handler_nf]

/-- Zero fuel cuts an unresolved query off with `none`, leaving the responder state
unchanged. -/
theorem runAgainst_zero_of_view_query (M : OracleMachine spec α β)
    (R : ProbResponder spec) [R.IsExecutable] {s : M.State} {t : spec.Domain}
    {next : spec.Range t → M.State} (hview : M.view s = Sum.inr ⟨t, next⟩)
    (r : R.State) : M.runAgainst R 0 (r, s) = pure (none, r) := by
  rw [runAgainst_eq_runWith_run, M.runWith_query_zero R.toQueryImpl.toHandler s t next hview]
  simp only [handler_nf]

/-- **The wired step law.** From a machine state that asks the query `t`, the wired run with fuel
`k + 1` draws the responder's answer and next state together and continues with fuel `k`. This is
PolyFun's `runWith_query_succ_stateT` at `m := ProbComp`. -/
theorem runAgainst_succ_of_view_query (M : OracleMachine spec α β)
    (R : ProbResponder spec) [R.IsExecutable] {s : M.State} {t : spec.Domain}
    {next : spec.Range t → M.State} (hview : M.view s = Sum.inr ⟨t, next⟩)
    (k : ℕ) (r : R.State) :
    M.runAgainst R (k + 1) (r, s) =
      ProbResponder.IsExecutable.answerComp (R := R) r t >>= fun q =>
        M.runAgainst R k (q.2, next q.1) :=
  M.runWith_query_succ_stateT R.toQueryImpl.toHandler k s t next hview r

/-! ## Memoryless recovery -/

/-- Against a responder whose state `γ` never changes, the wired run is the machine's run against
the handler `h γ`, with `γ` returned unchanged. This is the machine form of
`OracleStrategy.iterateAgainst_ofHandlerFamily`. -/
@[simp] theorem runAgainst_ofHandlerFamily {Γ : Type} (h : Γ → ProbHandler spec)
    (M : OracleMachine spec α β) (k : ℕ) (s : M.State) (γ : Γ) :
    M.runAgainst (.ofHandlerFamily h) k (γ, s) =
      (fun ob => (ob, γ)) <$> M.runWith (h γ).toHandler k s := by
  induction k generalizing s with
  | zero =>
    cases hview : M.view s with
    | inl b =>
      rw [M.runAgainst_of_view_return _ hview, M.runWith_return (h γ).toHandler 0 s b hview,
        map_pure]
    | inr q =>
      rw [M.runAgainst_zero_of_view_query _ hview,
        M.runWith_query_zero (h γ).toHandler s q.1 q.2 hview, map_pure]
  | succ k ih =>
    cases hview : M.view s with
    | inl b =>
      rw [M.runAgainst_of_view_return _ hview, M.runWith_return (h γ).toHandler (k + 1) s b hview,
        map_pure]
    | inr q =>
      obtain ⟨t, next⟩ := q
      calc M.runAgainst (.ofHandlerFamily h) (k + 1) (γ, s)
          = ProbResponder.IsExecutable.answerComp
              (R := ProbResponder.ofHandlerFamily h) γ t >>= fun p =>
              M.runAgainst (.ofHandlerFamily h) k (p.2, next p.1) :=
            M.runAgainst_succ_of_view_query (.ofHandlerFamily h) hview k γ
        _ = h γ t >>= fun a =>
              (fun ob => (ob, γ)) <$> M.runWith (h γ).toHandler k (next a) := by
            rw [ProbResponder.answerComp_ofQueryImpl]
            simp only [ProbResponder.ofHandlerFamily, bind_map_left]
            exact bind_congr fun a => ih (next a)
        _ = (fun ob => (ob, γ)) <$> M.runWith (h γ).toHandler (k + 1) s := by
            rw [M.runWith_query_succ (h γ).toHandler k s t next hview, map_bind,
              QueryImpl.toHandler_apply]

/-! ## Interface wrapping: reductions as lenses

Moving a machine adversary to another interface along a lens is PolyFun's
`DynComputation.wrap`. Running the moved machine against a responder is running the original
machine against the responder pulled back along the same lens. -/

variable {ι' : Type} {spec' : OracleSpec.{0, 0} ι'}

/-- Running the machine `M.wrap w` against a `spec'`-responder `R` equals running `M` against
`R.pullback w`, at every fuel. The proof needs no induction on fuel: `unroll_wrap` translates
the unrolled query tree, and `ProbResponder.liftM_mapLens_pullback` reads the translated tree
through the pulled-back handler. -/
theorem runWith_wrap (w : PFunctor.Lens spec.toPFunctor spec'.toPFunctor)
    (M : OracleMachine spec α β) (R : ProbResponder spec') [R.IsExecutable]
    (k : ℕ) (s : M.State) :
    (M.wrap w).runWith R.toQueryImpl.toHandler k s =
      M.runWith (R.pullback w).toQueryImpl.toHandler k s := by
  simp only [DynComputation.runWith]
  rw [M.unroll_wrap w k s]
  exact ProbResponder.liftM_mapLens_pullback w R (M.unroll k s)

/-- The wired run of `M.wrap w` against `R` equals the wired run of `M` against `R.pullback w`:
the `runAgainst` form of `OracleComp.OracleMachine.runWith_wrap`. -/
theorem runAgainst_wrap (w : PFunctor.Lens spec.toPFunctor spec'.toPFunctor)
    (M : OracleMachine spec α β) (R : ProbResponder spec') [R.IsExecutable]
    (k : ℕ) (r : R.State)
    (s : M.State) :
    runAgainst (M.wrap w) R k (r, s) = M.runAgainst (R.pullback w) k (r, s) := by
  rw [runAgainst_eq_runWith_run, runAgainst_eq_runWith_run, runWith_wrap]

end OracleComp.OracleMachine
