/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module
public import VCVio.CryptoFoundations.SignatureAlg.CountedExperiment.Realization
public import VCVio.OracleComp.QueryTracking.RunLog
public import Mathlib.Algebra.FreeMonoid.Basic

/-!
# A dependent two-query realization with ordered costs

A macro port expands into two physical target queries in a fixed order.
An injected adaptive client still receives the same raw error or successful reply.
The target secret-key carrier is arbitrary, while the source stores only Unit.

A second, adaptive realization `branching` chooses its later queries from its first answer. Its two
paths make different queries, and when each query is charged its input, every run costs 3.
-/

public section

namespace VCVioTest.CryptoFoundations.SigningViewCountedRealization

open OracleComp OracleSpec SignatureAlg SignatureAlg.SigningView

/-- A target query returns a finite value whose bound depends on its natural-number index. -/
abbrev Target := OracleSpec.ofFn (fun q : Nat × Bool => Fin (q.1 + 1))
/-- One source macro returns the first of two equally indexed target replies. -/
abbrev Macro := OracleSpec.ofFn (fun n : Nat => Fin (n + 1))
/-- The source exposes both the original target ports and a two-call macro port. -/
abbrev Source := Target + Macro
/-- Ordered Boolean words record charges without a commutativity law. -/
abbrev Cost := FreeAddMonoid Bool
/-- A normal signing rejection is distinct from a successful candidate signature. -/
abbrev Reply := Except Unit Nat

/-- Interpret a macro by querying the false-labelled port before the true-labelled port. -/
@[expose, simps -isSimp]
def expand : QueryImpl Source (OracleComp Target) where
  toFun
    | .inl q => liftM (Target.query q)
    | .inr n => do
      let first ← Target.query (n, false)
      let _ ← Target.query (n, true)
      return first

/-- Give the original client access only to the forwarded target ports. -/
@[expose, simps]
def inject : QueryImpl Target (OracleComp Source) where
  toFun q := liftM (Source.query (.inl q))

/-- Every target call contributes its label, and signing attempts contribute no label. -/
def targetCost : Event Target Nat → Cost
  | .ambient _ (_, bit) => FreeAddMonoid.of bit
  | .signingAttempt _ => 0

/-- A macro contributes both labels while a forwarded query contributes one label. -/
def sourceCost : Event Source Nat → Cost
  | .ambient _ (.inl (_, bit)) => FreeAddMonoid.of bit
  | .ambient _ (.inr _) => FreeAddMonoid.of false + FreeAddMonoid.of true
  | .signingAttempt _ => 0

/-- The macro's source charge is the two target charges, in chronological order. -/
theorem expansion_cost (phase : Phase) (q : Source.Domain) :
    costed targetCost phase (expand q) = (do
      AddWriterT.addTell (sourceCost (.ambient phase q)); liftM (expand q)) := by
  cases q with
  | inl q =>
    simp [expand_apply, costed_query, sourceCost, targetCost]
  | inr n =>
    apply WriterT.ext
    simp [expand_apply, costed_bind, costed_query, costed_pure, sourceCost, targetCost,
      WriterT.run_bind, monad_norm]

/-- With the two labels of the macro's source charge swapped, the charges no longer match: the
realization charges `false` before `true`, and the cost monoid is not commutative. -/
theorem swapped_cost_ne (n : Nat) :
    costed targetCost .adversary (expand (.inr n)) ≠ (do
      AddWriterT.addTell (FreeAddMonoid.of true + FreeAddMonoid.of false : Cost)
      liftM (expand (.inr n))) := by
  intro h
  have hrun := congrArg (fun body : CostM Target Cost (Source.Range (.inr n)) =>
    simulateQ (QueryImpl.ofFn (spec := Target) fun q => (0 : Fin (q.1 + 1)))
      (Prod.snd <$> body.runAdd)) h
  have hword : (FreeAddMonoid.of false + FreeAddMonoid.of true : Cost) =
      FreeAddMonoid.of true + FreeAddMonoid.of false := by
    have hid : ∀ a b : Cost, ((0 : Id (Fin (n + 1))) >>= fun _ => (0 : Id (Fin (n + 1))) >>=
        pure ∘ fun _ => a) = ((0 : Id (Fin (n + 1))) >>= fun _ => (0 : Id (Fin (n + 1))) >>=
        pure ∘ fun _ => b) → a = b := fun _ _ h => h
    apply hid
    simpa [expand_apply, costed_bind, costed_query, costed_pure, targetCost, AddWriterT.runAdd,
      WriterT.run_bind, monad_norm] using hrun
  simpa using congrArg FreeAddMonoid.toList hword

/-! ## An adaptive realization with a fixed cost -/

/-- A target oracle with natural-number inputs and Boolean answers. `branching_compose` charges
each query by its input. -/
abbrev Coins := OracleSpec.ofFn (fun _ : Nat => Bool)

/-- Query input 1, then make one query of input 2 or two queries of input 1. -/
@[expose, simps -isSimp]
def branching : QueryImpl (Unit →ₒ Unit) (OracleComp Coins) where
  toFun _ := do
    let b ← Coins.query 1
    if b then
      let _ ← Coins.query 2
      return ()
    else
      let _ ← Coins.query 1
      let _ ← Coins.query 1
      return ()

/-- The charge condition of `QueryImpl.mapHom_simulateQ_withAddCost_of_compose` fixes the cost of
every run, not the number of its target queries. `branching` makes two charged target queries on
one path and three on the other (`runLog_branching_true`, `runLog_branching_false`), and every run
costs 3. -/
theorem branching_compose :
    (QueryImpl.id' Coins).withAddCost (fun n : Nat => n) ∘ₛ branching =
      branching.withAddCost (fun _ => (3 : Nat)) := by
  ext q : 1
  apply WriterT.ext
  simp only [QueryImpl.apply_compose, QueryImpl.withAddCost_apply, branching_apply]
  simp only [bind_pure_comp, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, QueryImpl.withAddCost_apply, AddWriterT.addTell, QueryImpl.id'_apply,
    map_bind, id_map, simulateQ_ite, simulateQ_map, bind_assoc, WriterT.run_bind, WriterT.run_tell,
    WriterT.run_liftM, bind_map_left, one_mul, Prod.mk.eta, id_map', pure_bind, Functor.map_map,
    mul_one]
  refine bind_congr fun b => ?_
  cases b <;> simp [WriterT.run_bind, map_bind, bind_map_left] <;> rfl

/-- With every answer `true`, `branching` queries input 1 and then input 2. -/
theorem runLog_branching_true :
    runLog (QueryImpl.ofFn (spec := Coins) fun _ => true) (branching ()) =
      [⟨1, true⟩, ⟨2, true⟩] := by
  simp [branching_apply]

/-- With every answer `false`, `branching` queries input 1 three times. -/
theorem runLog_branching_false :
    runLog (QueryImpl.ofFn (spec := Coins) fun _ => false) (branching ()) =
      [⟨1, false⟩, ⟨1, false⟩, ⟨1, false⟩] := by
  simp [branching_apply]

/-! ## The macro realization in a signing experiment -/

/-- One phase's charges move through the expansion for every program of that phase. -/
example (phase : Phase) {α : Type} (body : OracleComp Source α) :
    simulateQ expand (costed sourceCost phase body).runAdd =
      (costed targetCost phase (simulateQ expand body)).runAdd :=
  costed_simulateQ expand sourceCost targetCost phase (expansion_cost phase) body

/-- The forwarded ports recover the original client. -/
theorem injection_left_inverse : expand ∘ₛ inject = QueryImpl.id' Target := by
  ext q : 1
  simp [expand_apply]

/-- A Unit-keyed service rejects even requests and answers odd requests through a macro. -/
def sourceView (pk : Nat) : SigningView (OracleComp Source) Nat Nat Unit Nat Reply where
  keygen := pure (pk, ())
  sign _ _ request := if request % 2 = 0 then pure (.error ()) else do
    let first ← Source.query (.inr (request + 1))
    return .ok first.val
  verify key request sig := pure (decide (sig ≤ key + request))
  readback reply := match reply with | .error _ => none | .ok sig => some sig

/-- The target service uses an arbitrary fixed key and makes its two calls explicitly. -/
def targetView {SK : Type} (pk : Nat) (fixedKey : SK) :
    SigningView (OracleComp Target) Nat Nat SK Nat Reply where
  keygen := pure (pk, fixedKey)
  sign _ _ request := if request % 2 = 0 then pure (.error ()) else do
    let first ← Target.query (request + 1, false)
    let _ ← Target.query (request + 1, true)
    return .ok first.val
  verify key request sig := pure (decide (sig ≤ key + request))
  readback reply := match reply with | .error _ => none | .ok sig => some sig

/-- An error-aware client chooses an odd signing request from a dependent target reply. -/
def adaptiveA (pk : Nat) : OracleComp (Target + (Nat →ₒ Reply)) (Nat × Nat) := do
  let rejected ← (Target + (Nat →ₒ Reply)).query (.inr 0)
  let choice ← (Target + (Nat →ₒ Reply)).query (.inl (pk + 1, false))
  let request := 2 * choice.val + 1
  let reply ← (Target + (Nat →ₒ Reply)).query (.inr request)
  return (request + 2, match rejected, reply with
    | .error _, .ok sig => sig
    | _, _ => 0)

/-- The same named adaptive client retains its complete observation and ordered cost. -/
theorem adaptive_realization {SK : Type} (pk : Nat) (fixedKey : SK) :
    simulateQ expand (countedExperiment sourceCost (sourceView pk)
      (fun key => simulateQ (inject.addLift (QueryImpl.id' (Nat →ₒ Reply))) (adaptiveA key))) =
      countedExperiment targetCost (targetView pk fixedKey) adaptiveA := by
  apply countedExperiment_realize_injected expand inject injection_left_inverse
    sourceCost targetCost (sourceView pk) (targetView pk fixedKey) (fun _ => fixedKey)
  · exact expansion_cost
  · intro request
    rfl
  · simp [sourceView, targetView]
  · intro key sk request
    simp [sourceView, targetView, expand, apply_ite]
  · intro key request sig
    simp [sourceView, targetView]

/-- Any full-state handler and continuation observe the exact same joint endpoint. -/
theorem full_state_continuation {SK State β : Type} {m : Type → Type}
    [Monad m] [LawfulMonad m] (pk : Nat) (fixedKey : SK)
    (handler : QueryImpl Target (StateT State m)) (initial : State)
    (finish : Observation Nat Nat Reply Cost × State → m β) :
    ((simulateQ (handler ∘ₛ expand) (countedExperiment sourceCost (sourceView pk)
      (fun key => simulateQ (inject.addLift (QueryImpl.id' (Nat →ₒ Reply)))
        (adaptiveA key)))).run initial >>= finish) =
      ((simulateQ handler (countedExperiment targetCost (targetView pk fixedKey)
        adaptiveA)).run initial >>= finish) := by
  rw [QueryImpl.simulateQ_compose, adaptive_realization pk fixedKey]

end VCVioTest.CryptoFoundations.SigningViewCountedRealization
