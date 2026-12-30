/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.LoggingOracle.Run

/-!
# Runs against a logged oracle

The equations of `OracleComp.runWithLoggedOracle` compute the run of a program that mixes both
interfaces, in a base monad with state and by plain `simp`.
-/

public section

universe u v

open OracleComp OracleSpec

namespace VCVioTest.LoggedOracleRun

/-- A counter that answers each query with its current value and then increments it. -/
@[expose] def counter : QueryImpl (Bool →ₒ ℕ) (StateT ℕ (OracleComp coinSpec)) :=
  ⟨fun _ => fun s => pure (s, s + 1)⟩

/-- Query the counter at `true`, flip a coin, then query the counter at the coin. -/
@[expose] def client : OracleComp (coinSpec + (Bool →ₒ ℕ)) (ℕ × ℕ) := do
  let a ← liftM ((coinSpec + (Bool →ₒ ℕ)).query (.inr true))
  let c ← liftM ((coinSpec + (Bool →ₒ ℕ)).query (.inl ()))
  let b ← liftM ((coinSpec + (Bool →ₒ ℕ)).query (.inr c))
  return (a, b)

-- The equations rewrite a program with both kinds of query at concrete interfaces and over a base
-- monad with state: the counter keeps its state between queries, the coin is not logged, and the
-- entries are in query order.
example (s : ℕ) :
    (runWithLoggedOracle counter client).run s =
      (fun c => (((s, s + 1), [⟨true, s⟩, ⟨c, s + 1⟩]), s + 2)) <$>
        (liftM (coinSpec.query ()) : OracleComp coinSpec Bool) := by
  rw [client, runWithLoggedOracle_query_inr_bind]
  simp only [runWithLoggedOracle_bind _ (liftM _), runWithLoggedOracle_query_inl,
    runWithLoggedOracle_query_inr, runWithLoggedOracle_pure]
  rfl

-- `simp` rewrites the answer type of a query on the right to `spec'.Range t` before it reaches the
-- run. The equations still apply, at an abstract interface too.
example {ι κ : Type} {spec : OracleSpec ι} {spec' : OracleSpec κ}
    (impl : QueryImpl spec' (OracleComp spec)) (s : ι) (t : κ) :
    runWithLoggedOracle (spec := spec) impl (do
        let _ ← liftM ((spec + spec').query (.inl s))
        liftM ((spec + spec').query (.inr t))) = (do
      let _ ← liftM (spec.query s)
      let u ← impl t
      return (u, [⟨t, u⟩])) := by
  simp [runWithLoggedOracle_bind, runWithLoggedOracle_query_inl, runWithLoggedOracle_query_inr]

-- The ambient index universe is free of the universe of the logged interface.
example {ι : Type} {κ : Type (u + 1)} {spec : OracleSpec.{0, u + 1} ι}
    {spec' : OracleSpec.{u + 1, u + 1} κ} {m : Type (u + 1) → Type v} [Monad m] [LawfulMonad m]
    [MonadLiftT (OracleComp spec) m] [LawfulMonadLiftT (OracleComp spec) m]
    (impl : QueryImpl spec' m) {α β : Type (u + 1)} (oa : OracleComp spec α)
    (ob : α → OracleComp (spec + spec') β) :
    runWithLoggedOracle impl ((liftM oa : OracleComp (spec + spec') α) >>= ob) =
      (liftM oa : m α) >>= fun a => runWithLoggedOracle impl (ob a) :=
  runWithLoggedOracle_liftM_bind impl oa ob

end VCVioTest.LoggedOracleRun
