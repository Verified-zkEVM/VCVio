/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Devon Tuma
-/

module
public import VCVio.CryptoFoundations.SignatureAlg.CountedExperiment.Meter
public import VCVio.OracleComp.QueryTracking.CachingOracle

/-!
# Full-state consumers of counted query meters

The adaptive client retains normal errors and branches on their actual values.
Zero-weight traffic, arbitrary warm counters and the entire underlying state remain joint.
Separate controls distinguish primitive weights from phase and attempt charges.
A warm cache shows that the meter counts issued queries, not backend misses, and a vector policy
that depends on the phase and charges a rejected attempt is read through its all-hash projection.
A query cap on the plain experiment bounds the counted cost, and the all-hash projection of the
vector cost, under every handler into `StateT σ (OracleComp spec')`. A counting handler meets the
second bound exactly, while the attempt coordinate takes the full sum past it.
-/

public section

namespace VCVioTest.CryptoFoundations.SigningViewCountedMeter

open OracleComp OracleSpec SignatureAlg.SigningView

universe v

/-- Every continuation receives the same complete observation and underlying state. -/
theorem complete_continuation
    {ι Request PK SK Sig Reply σ β : Type} {spec : OracleSpec.{0, 0} ι}
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    (policy : Event spec Request → Nat) (weight : spec.Domain → Nat)
    (ambient : ∀ phase input, policy (.ambient phase input) = weight input)
    (attempt0 : ∀ request, policy (.signingAttempt request) = 0)
    (view : SignatureAlg.SigningView (OracleComp spec) Request PK SK Sig Reply)
    (A : PK → OracleComp (spec + (Request →ₒ Reply)) (Request × Sig))
    (impl : QueryImpl spec (StateT σ m)) (initial : σ) (start : Nat)
    (finish : Observation Request Sig Reply Nat × (σ × Nat) → m β) :
    ((simulateQ (impl.extendState (fun t _ _ _ n => n + weight t))
      (countedExperiment policy view A)).run (initial, start) >>= finish) =
      ((simulateQ impl (countedExperiment policy view A)).run initial >>=
        fun z => finish (z.1, (z.2, start + z.1.cost))) := by
  rw [countedExperiment_extendState_weight_run policy weight ambient attempt0]
  simp only [bind_map_left]

private abbrev traffic : OracleSpec (Bool ⊕ Nat)
  | .inl false => Unit
  | .inl true => Option Nat
  | .inr _ => Nat

private def weight : traffic.Domain → Nat
  | .inl _ => 0
  | .inr _ => 2

private def policy : Event traffic Nat → Nat
  | .ambient _ input => weight input
  | .signingAttempt _ => 0

private def view (seed : Nat) :
    SignatureAlg.SigningView (OracleComp traffic) Nat Nat Unit Nat (Except Nat Nat) where
  keygen := do
    let _ ← liftM (traffic.query (.inl false))
    let pk ← liftM (traffic.query (.inr seed))
    return (pk, ())
  sign _ _ request := do
    let selected : Option Nat ← liftM (traffic.query (.inl true))
    let answer : Nat ← liftM (traffic.query (.inr request))
    return match selected with
      | none => .error answer
      | some old => .ok (old + answer)
  verify _ request _ := do
    let _ ← liftM (traffic.query (.inr request))
    return false
  readback
    | .error _ => none
    | .ok signature => some signature

private def client (request : Nat) (pk : Nat) :
    OracleComp (traffic + (Nat →ₒ Except Nat Nat)) (Nat × Nat) := do
  let reply ← liftM ((traffic + (Nat →ₒ Except Nat Nat)).query (.inr (request + pk)))
  match reply with
  | .error err =>
    let answer ← liftM ((traffic + (Nat →ₒ Except Nat Nat)).query (.inl (.inr err)))
    return (err, answer)
  | .ok signature =>
    let selected ← liftM ((traffic + (Nat →ₒ Except Nat Nat)).query (.inl (.inl true)))
    return (request, signature + selected.getD 0)

@[simps -isSimp]
private def handler : QueryImpl traffic (StateT (List Nat × Nat) Id) where
  toFun
    | .inl false => StateT.mk fun state => pure ((), state)
    | .inl true => StateT.mk fun state => pure (none, state)
    | .inr input => StateT.mk fun (log, count) =>
        pure (input + count, (log ++ [input], count + 1))

private theorem costed_map {α β : Type} (phase : Phase)
    (f : α → β) (body : OracleComp traffic α) :
    costed policy phase (f <$> body) = f <$> costed policy phase body :=
  simulateQ_map _ body f

-- The error code determines both the client's next query and its final candidate.
private theorem adaptive_base (seed request count : Nat) (log : List Nat) :
    let sent := request + (seed + count)
    let err := sent + (count + 1)
    ((simulateQ handler (countedExperiment policy (view seed) (client request))).run
      (log, count)).run =
      (({ forgery := (err, err + (count + 2)),
          rawLog := [⟨sent, .error err⟩], verified := false, cost := 8 } :
            Observation Nat Nat (Except Nat Nat) Nat),
        (log ++ [seed, sent, err, err], count + 4)) := by
  simp [countedExperiment, countedAfterKeygen, countedPhase, countedPhaseUsing,
    countedHandlerUsing, countedSigningOracleUsing, view, client,
    costed_bind, costed_query, costed_map,
    QueryImpl.withAddCost_apply, QueryImpl.withLogging_apply,
    AddWriterT.runAdd, AddWriterT.addTell, WriterT.run_bind,
    handler_apply, policy, weight, Nat.add_assoc, List.append_assoc]

-- Apply the public law to that same adaptive execution, from every warm starting counter.
private theorem adaptive_warm_full_state (seed request count start : Nat) (log : List Nat) :
    let sent := request + (seed + count)
    let err := sent + (count + 1)
    ((simulateQ (handler.extendState (fun t _ _ _ n => n + weight t))
      (countedExperiment policy (view seed) (client request))).run
        ((log, count), start)).run =
      (({ forgery := (err, err + (count + 2)),
          rawLog := [⟨sent, .error err⟩], verified := false, cost := 8 } :
            Observation Nat Nat (Except Nat Nat) Nat),
        ((log ++ [seed, sent, err, err], count + 4), start + 8)) := by
  rw [countedExperiment_extendState_weight_run policy weight (fun _ _ => rfl) (fun _ => rfl)]
  rw [Id.run_map, adaptive_base]

private abbrev UnitTraffic := Unit →ₒ Unit

private def pureView :
    SignatureAlg.SigningView (OracleComp UnitTraffic) Unit Unit Unit Unit (Except Unit Unit) where
  keygen := pure ((), ())
  sign _ _ _ := pure (.error ())
  verify _ _ _ := pure false
  readback
    | .error _ => none
    | .ok signature => some signature

@[simps]
private def unitHandler : QueryImpl UnitTraffic (StateT Unit Id) where
  toFun _ := pure ()

private theorem pure_boundary (start : Nat) :
    ((simulateQ (unitHandler.extendState (fun _ _ _ _ n => n))
      (countedExperiment (fun _ => 0) pureView (fun _ => pure ((), ())))).run
        ((), start)).run =
      (({ forgery := ((), ()), rawLog := [], verified := false, cost := 0 } :
        Observation Unit Unit (Except Unit Unit) Nat), ((), start)) := by
  simp [countedExperiment, countedAfterKeygen, countedPhase, countedPhaseUsing,
    pureView, costed, AddWriterT.runAdd]

private def oneAttempt (_ : Unit) :
    OracleComp (UnitTraffic + (Unit →ₒ Except Unit Unit)) (Unit × Unit) := do
  let _ ← liftM ((UnitTraffic + (Unit →ₒ Except Unit Unit)).query (.inr ()))
  return ((), ())

private def attemptPolicy : Event UnitTraffic Unit → Nat
  | .ambient _ _ => 0
  | .signingAttempt _ => 1

-- A pure signing request can emit a nonzero attempt cost without any primitive query.
private theorem attempt_charge_not_metered (start : Nat) :
    let result := ((simulateQ (unitHandler.extendState (fun _ _ _ _ n => n))
      (countedExperiment attemptPolicy pureView oneAttempt)).run ((), start)).run
    result.1.cost = 1 ∧ result.2.2 = start := by
  simp [countedExperiment, countedAfterKeygen, countedPhase, countedPhaseUsing,
    countedHandlerUsing, countedSigningOracleUsing, oneAttempt, pureView,
    costed, QueryImpl.withLogging_apply, attemptPolicy,
    AddWriterT.runAdd, AddWriterT.addTell, WriterT.run_bind]

private theorem attempt_charge_breaks_coherence (start : Nat) :
    let result := ((simulateQ (unitHandler.extendState (fun _ _ _ _ n => n))
      (countedExperiment attemptPolicy pureView oneAttempt)).run ((), start)).run
    result.2.2 ≠ start + result.1.cost := by
  obtain ⟨cost, counter⟩ := attempt_charge_not_metered start
  dsimp only
  rw [counter, cost]
  exact Nat.ne_of_lt (Nat.lt_succ_self start)

private def phaseView :
    SignatureAlg.SigningView (OracleComp UnitTraffic) Unit Unit Unit Unit Unit where
  keygen := do
    let _ ← liftM (UnitTraffic.query ())
    return ((), ())
  sign _ _ _ := pure ()
  verify _ _ _ := pure false
  readback := some

private def oneDirect (_ : Unit) :
    OracleComp (UnitTraffic + (Unit →ₒ Unit)) (Unit × Unit) := do
  let _ ← liftM ((UnitTraffic + (Unit →ₒ Unit)).query (.inl ()))
  return ((), ())

private def phasePolicy : Event UnitTraffic Unit → Nat
  | .ambient .keygen _ => 1
  | .ambient _ _ => 2
  | .signingAttempt _ => 0

-- The two identical primitive queries have different declared costs in their two phases.
private theorem phase_charge_not_metered (start : Nat) :
    let result := ((simulateQ (unitHandler.extendState (fun _ _ _ _ n => n + 1))
      (countedExperiment phasePolicy phaseView oneDirect)).run ((), start)).run
    result.1.cost = 3 ∧ result.2.2 = start + 2 := by
  simp [countedExperiment, countedAfterKeygen, countedPhase, countedPhaseUsing,
    countedHandlerUsing, phaseView, oneDirect, costed,
    QueryImpl.withAddCost_apply, phasePolicy, AddWriterT.runAdd, AddWriterT.addTell,
    WriterT.run_bind, QueryImpl.extendState_apply, Nat.add_assoc]

private theorem phase_charge_breaks_coherence (start : Nat) :
    let result := ((simulateQ (unitHandler.extendState (fun _ _ _ _ n => n + 1))
      (countedExperiment phasePolicy phaseView oneDirect)).run ((), start)).run
    result.2.2 ≠ start + result.1.cost := by
  obtain ⟨cost, counter⟩ := phase_charge_not_metered start
  dsimp only
  rw [counter, cost]
  exact Nat.ne_of_lt (Nat.add_lt_add_left (by decide : 2 < 3) start)

/-- The meter agrees with the recorded cost over a cost monoid that is not commutative: the
counter is the starting word followed by the recorded word. -/
example {ι Request PK SK Sig Reply σ : Type} {spec : OracleSpec.{0, 0} ι}
    (policy : Event spec Request → FreeAddMonoid Bool)
    (weight : spec.Domain → FreeAddMonoid Bool)
    (ambient : ∀ phase input, policy (.ambient phase input) = weight input)
    (attempt0 : ∀ request, policy (.signingAttempt request) = 0)
    (view : SignatureAlg.SigningView (OracleComp spec) Request PK SK Sig Reply)
    (A : PK → OracleComp (spec + (Request →ₒ Reply)) (Request × Sig))
    (impl : QueryImpl spec (StateT σ Id)) (initial : σ) (start : FreeAddMonoid Bool) :
    (simulateQ (impl.extendState (fun t _ _ _ word => word + weight t))
      (countedExperiment policy view A)).run (initial, start) =
      (fun z : Observation Request Sig Reply (FreeAddMonoid Bool) × σ =>
        (z.1, (z.2, start + z.1.cost))) <$>
        (simulateQ impl (countedExperiment policy view A)).run initial :=
  countedExperiment_extendState_weight_run policy weight ambient attempt0 view A impl initial start

/-- A program that writes a cost without making a query is not metered. -/
example {ι : Type} {spec : OracleSpec.{0, 0} ι} (weight : spec.Domain → Nat) :
    ¬ OracleComp.IsMetered weight
      (AddWriterT.addTell (1 : Nat) : AddWriterT Nat (OracleComp spec) PUnit) := by
  rw [OracleComp.isMetered_iff]
  simp only [AddWriterT.addTell, WriterT.run_tell, simulateQ_pure, WriterT.run_pure, map_pure,
    pure_inj, Prod.mk.injEq, true_and]
  exact fun h => absurd (congrArg Multiplicative.toAdd h) (by decide)

/-- A charged program is metered, so a passive counter reads off its cost under any handler. -/
example {ι σ α : Type} {spec : OracleSpec.{0, 0} ι} (weight : spec.Domain → FreeAddMonoid Bool)
    (body : OracleComp spec α) (impl : QueryImpl spec (StateT σ Id)) (s : σ)
    (start : FreeAddMonoid Bool) :
    (simulateQ (impl.extendState (fun i _ _ _ word => word + weight i))
      (simulateQ ((QueryImpl.id' spec).withAddCost weight) body).runAdd).run (s, start) =
      (fun z : (α × FreeAddMonoid Bool) × σ => (z.1, (z.2, start + z.1.2))) <$>
        (simulateQ impl (simulateQ ((QueryImpl.id' spec).withAddCost weight) body).runAdd).run s :=
  (OracleComp.IsMetered.withAddCost body).run_extendState impl s start

/-! ## Issued queries, not backend misses -/

/-- A hash oracle on natural numbers. -/
private abbrev Hash := Nat →ₒ Nat

/-- A view without queries: the signer echoes, readback accepts and verification rejects. -/
private def cacheView : SignatureAlg.SigningView (OracleComp Hash) Nat Unit Unit Nat Nat where
  keygen := pure ((), ())
  sign _ _ request := pure request
  verify _ _ _ := pure false
  readback := some

/-- The client queries hash input 4 twice and never signs. -/
private def repeated (_ : Unit) : OracleComp (Hash + (Nat →ₒ Nat)) (Nat × Nat) := do
  let first ← liftM ((Hash + (Nat →ₒ Nat)).query (.inl 4))
  let second ← liftM ((Hash + (Nat →ₒ Nat)).query (.inl 4))
  return (first, second)

/-- Every ambient query costs 1 and a signing attempt costs nothing. -/
private def unitPolicy : Event Hash Nat → Nat
  | .ambient _ _ => 1
  | .signingAttempt _ => 0

/-- A backend that would answer 5, behind a cache. -/
private def cached : QueryImpl Hash (StateT Hash.QueryCache Id) :=
  QueryImpl.withCaching ⟨fun _ => (pure 5 : Id Nat)⟩

/-- A cache that already holds `4 ↦ 9`. -/
private def warm : Hash.QueryCache := (∅ : Hash.QueryCache).cacheQuery 4 9

/-- The warm cache answers both calls with 9, so the backend's 5 never appears and the cache is
unchanged, and the meter still counts both calls: 7 + 2 = 9. -/
private theorem warm_meter :
    ((simulateQ (cached.extendState (fun _ _ _ _ counter => counter + 1))
      (countedExperiment unitPolicy cacheView repeated)).run (warm, 7)).run =
      ({ forgery := (9, 9), rawLog := [], verified := false, cost := 2 }, (warm, 9)) := by
  rw [countedExperiment_extendState_weight_run unitPolicy (fun _ => 1) (fun _ _ => rfl)
    (fun _ => rfl)]
  simp [countedExperiment, countedAfterKeygen, countedPhase, countedPhaseUsing,
    countedHandlerUsing, cacheView, repeated, costed, cached, warm, QueryImpl.withAddCost_apply,
    QueryImpl.withCaching, AddWriterT.runAdd, AddWriterT.addTell, WriterT.run_bind,
    StateT.run_bind, unitPolicy]

/-! ## A phase-dependent policy that charges attempts, read through a projection -/

/-- Key generation makes one query; every signing request is rejected after one signer query. -/
private def rejecting :
    SignatureAlg.SigningView (OracleComp UnitTraffic) Unit Unit Unit Unit (Except Unit Unit) where
  keygen := do
    let _ ← liftM (UnitTraffic.query ())
    return ((), ())
  sign _ _ _ := do
    let _ ← liftM (UnitTraffic.query ())
    return .error ()
  verify _ _ _ := pure false
  readback
    | .error _ => none
    | .ok signature => some signature

/-- One direct query, then one signing request. -/
private def directThenSign (_ : Unit) :
    OracleComp (UnitTraffic + (Unit →ₒ Except Unit Unit)) (Unit × Unit) := do
  let _ ← liftM ((UnitTraffic + (Unit →ₒ Except Unit Unit)).query (.inl ()))
  let _ ← liftM ((UnitTraffic + (Unit →ₒ Except Unit Unit)).query (.inr ()))
  return ((), ())

/-- Key-generation hashes, later hashes and signing attempts, in separate coordinates. -/
private def vectorPolicy : Event UnitTraffic Unit → ℕ × ℕ × ℕ
  | .ambient .keygen _ => (1, 0, 0)
  | .ambient _ _ => (0, 1, 0)
  | .signingAttempt _ => (0, 0, 1)

/-- All hash calls: the first two coordinates. -/
private def allHashes : ℕ × ℕ × ℕ →+ ℕ where
  toFun c := c.1 + c.2.1
  map_zero' := rfl
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add]; omega

/-- A handler that counts its queries. -/
private def tick : QueryImpl UnitTraffic (StateT Nat Id) where
  toFun _ := modify (· + 1)

/-- The counted vector is one key-generation hash, two later hashes and one rejected attempt. -/
private theorem vector_counted (count : Nat) :
    ((simulateQ tick (countedExperiment vectorPolicy rejecting directThenSign)).run count).run =
      ({ forgery := ((), ()), rawLog := [⟨(), .error ()⟩], verified := false,
          cost := (1, 2, 1) }, count + 3) := by
  simp [countedExperiment, countedAfterKeygen, countedPhase, countedPhaseUsing,
    countedHandlerUsing, countedSigningOracleUsing, rejecting, directThenSign, costed,
    QueryImpl.withAddCost_apply, QueryImpl.withLogging_apply, vectorPolicy, tick,
    AddWriterT.runAdd, AddWriterT.addTell, WriterT.run_bind, Nat.add_assoc]

/-- A unit meter on the plain experiment reads the all-hash projection 3 of the vector cost, from
every initial count and counter. -/
private theorem vector_meter (count start : Nat) :
    ((simulateQ (tick.extendState (fun _ _ _ _ counter => counter + 1))
      (rejecting.experiment directThenSign)).run (count, start)).run =
      ({ forgery := ((), ()), rawLog := [⟨(), .error ()⟩], verified := false },
        (count + 3, start + 3)) := by
  rw [experiment_extendState_weight_run_map allHashes vectorPolicy (fun _ => 1)
    (fun phase _ => by cases phase <;> rfl) (fun _ => rfl), Id.run_map, vector_counted]
  rfl

/-! ## Query caps bound counted costs -/

/-- The plain experiment of `repeated` makes two hash queries. -/
private theorem repeated_bound :
    IsQueryBoundP (cacheView.experiment repeated) (fun _ => True) 2 := by
  simp [SignatureAlg.SigningView.experiment, cacheView, repeated,
    SignatureAlg.SigningView.runWithSigningOracle]

/-- Under every handler into `StateT σ (OracleComp spec')`, a cap of two queries bounds the
unit-policy cost of every supported observation by 2. -/
private theorem repeated_cost_le {σ ι' : Type} {spec' : OracleSpec.{0, 0} ι'}
    (impl : QueryImpl Hash (StateT σ (OracleComp spec'))) (initial : σ)
    {z : Observation Nat Nat Nat Nat × σ}
    (hz : z ∈ support ((simulateQ impl (countedExperiment unitPolicy cacheView repeated)).run
      initial)) :
    z.1.cost ≤ 2 :=
  countedExperiment_cost_le_of_isQueryBoundP (AddMonoidHom.id ℕ) unitPolicy (fun _ => 1)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => le_rfl) cacheView repeated repeated_bound impl
    initial hz

/-- The plain experiment of `directThenSign` against `rejecting` makes three queries: one in key
generation, one direct and one in the signer. -/
private theorem rejecting_bound :
    IsQueryBoundP (rejecting.experiment directThenSign) (fun _ => True) 3 := by
  simp [SignatureAlg.SigningView.experiment, rejecting, directThenSign,
    SignatureAlg.SigningView.runWithSigningOracle, SignatureAlg.SigningView.signingOracle,
    QueryImpl.withLogging_apply]

/-- Under every handler into `StateT σ (OracleComp spec')`, the cap of three bounds the all-hash
projection of every supported vector cost by 3. -/
private theorem vector_cost_le {σ ι' : Type} {spec' : OracleSpec.{0, 0} ι'}
    (impl : QueryImpl UnitTraffic (StateT σ (OracleComp spec'))) (initial : σ)
    {z : Observation Unit Unit (Except Unit Unit) (ℕ × ℕ × ℕ) × σ}
    (hz : z ∈ support ((simulateQ impl (countedExperiment vectorPolicy rejecting
      directThenSign)).run initial)) :
    allHashes z.1.cost ≤ 3 :=
  countedExperiment_cost_le_of_isQueryBoundP allHashes vectorPolicy (fun _ => 1)
    (fun phase _ => by cases phase <;> rfl) (fun _ => rfl) (fun _ => le_rfl) rejecting
    directThenSign rejecting_bound impl initial hz

/-- A handler into `OracleComp` that counts its queries. -/
private def tickComp : QueryImpl UnitTraffic (StateT Nat (OracleComp UnitTraffic)) where
  toFun _ := modify (· + 1)

/-- Under `tickComp`, the counted vector is one key-generation hash, two later hashes and one
rejected attempt. -/
private theorem vector_counted_mem (count : Nat) :
    (({ forgery := ((), ()), rawLog := [⟨(), .error ()⟩], verified := false, cost := (1, 2, 1) } :
      Observation Unit Unit (Except Unit Unit) (ℕ × ℕ × ℕ)), count + 3) ∈
      support ((simulateQ tickComp (countedExperiment vectorPolicy rejecting directThenSign)).run
        count) := by
  simp [countedExperiment, countedAfterKeygen, countedPhase, countedPhaseUsing,
    countedHandlerUsing, countedSigningOracleUsing, rejecting, directThenSign, costed,
    QueryImpl.withAddCost_apply, QueryImpl.withLogging_apply, vectorPolicy, tickComp,
    AddWriterT.runAdd, AddWriterT.addTell, WriterT.run_bind, Nat.add_assoc]

/-- The bound of `vector_cost_le` is attained, and it needs the projection: the supported cost of
`vector_counted_mem` has all-hash projection 3, while the sum of all three coordinates, which also
counts the rejected attempt, is 4. -/
private theorem vector_cost_sharp (count : Nat) :
    ∃ z ∈ support ((simulateQ tickComp (countedExperiment vectorPolicy rejecting
      directThenSign)).run count),
      allHashes z.1.cost = 3 ∧ z.1.cost.1 + z.1.cost.2.1 + z.1.cost.2.2 = 4 :=
  ⟨_, vector_counted_mem count, rfl, rfl⟩

end VCVioTest.CryptoFoundations.SigningViewCountedMeter
