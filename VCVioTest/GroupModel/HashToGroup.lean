/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.GroupModel.HashToGroup
public import Mathlib.Algebra.Field.ZMod

/-! # Hash-to-group regression tests

Local fixtures over `ZMod 101` exercise certified adaptive hashing, coefficient substitution,
perfect simulation, private coins, and symbolic normalization of repeated cached replies. A
signing oracle beside the tracked hash oracle checks, in a tracking run, that a lookup the game
makes for itself pushes nothing, on a fresh input and on a hashed one. The invariant of a whole
tracking run and its projection to the real run are applied to every run with this signing
oracle. The projection gives the real runs of the milestone's test and of a run that adds two
hash replies by a group query. Further runs check the tracking lemmas, the symbolic instance, an
equality query on two handles to one variable, the same query in a tracking run that observes
whole entries, and the projection of the symbolic run.
-/

public section

open OracleComp OracleSpec GroupModel.Interaction GroupModel.HashToGroup

namespace HashToGroupTest

private abbrev F := ZMod 101

private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
private abbrev Gs := fun _ : Unit => F
private abbrev Spec := explainedSpec F Gs Bool (fun _ => Unit)

private def sumAdversary : Adversary F Gs Unit Bool (fun _ => Unit) Unit where
  main input := do
    let first ← Spec.query ⟨⟨false, fun _ => []⟩, fun _ => []⟩
    let second ← Spec.query ⟨⟨true, fun _ => []⟩, fun _ => []⟩
    return Explained.ofVectors (extend (extend input.groups first.groups) second.groups)
      () (fun s => [fun i => if i.val < (input.groups s).length then 0 else
        if i.val = (input.groups s).length then 1 else 2])
  algebraic input := by
    refine ⟨fun _ => .nil, fun first => ?_⟩
    refine ⟨fun _ => .nil, fun second => ?_⟩
    exact Explained.valid_ofVectors _ _ _

/-- Execute a certified hash adversary, starting from specified rows for its fixed inputs. -/
private def execution {Label κ : Type} [DecidableEq Label] [Fintype κ] (B : κ → F)
    (sample : Label → ProbComp (κ → F))
    (A : Adversary F Gs Unit Label (fun _ => Unit) Unit) (rows : List (κ → F)) :
    ProbComp (Explained F Unit Gs × State Label (κ → F)) :=
  runProgram B sample (A.main ⟨(), fun _ => rows.map (Fintype.linearCombination F B)⟩)
    (initial rows)

/-- Two different coefficient lists explaining the same group element as two final outputs. -/
private def RepresentationCollision (out : Explained F Unit Gs) : Prop :=
  ∃ (a b : List F) (g : F), out.coefficients () = [a, b] ∧ out.value.groups () = [g, g] ∧ a ≠ b

/-- Subtract the first two output representations after substituting their recorded rows. -/
private def relationVector {κ : Type} (rows : List (κ → F)) (out : Explained F Unit Gs) : κ → F :=
  transport rows (((out.coefficients ())[0]?).getD []) -
    transport rows (((out.coefficients ())[1]?).getD [])

private def rows (l : Bool) : Fin 2 → F := if l then ![5, 7] else ![2, 3]

private def deterministic (B : Fin 2 → F) :
    ProbComp (Explained F Unit Gs × State Bool (Fin 2 → F)) :=
  execution B (fun l => pure (rows l)) sumAdversary []

example : (fun z => z.1.value.groups ()) <$> deterministic (pairBasis (G := F) 1 11) =
    pure [98] := by
  suffices h : (2 + 3 * 11 + 2 * (5 + 7 * 11) : F) = 98 by
    simpa [deterministic, execution, runProgram, interactionProgram, sumAdversary,
      programmed, game, oracle_apply, initial, reply, rows,
      Explained.ofVectors, extend, evaluate, List.mapIdx_cons, List.mapIdx_nil,
      Fintype.linearCombination_apply, pairBasis, Fin.sum_univ_two] using h
  decide

example : (fun z => transportExplained (fun _ => z.2.2) z.1 ()) <$>
    deterministic (pairBasis (G := F) 1 11) =
    pure [![12, 17]] := by
  suffices h : (![(2 : F) + 2 * 5, 3 + 2 * 7] : Fin 2 → F) = ![12, 17] by
    simpa [deterministic, execution, runProgram, interactionProgram, sumAdversary,
      programmed, game, oracle_apply, initial, reply, rows,
      Explained.ofVectors, extend, transportExplained, transport, evaluate,
      List.mapIdx_cons, List.mapIdx_nil] using h
  decide

private theorem generator_bijective : Function.Bijective (· • (1 : F) : F → F) := by
  constructor
  · intro x y h
    simpa only [smul_eq_mul, mul_one] using h
  · intro y
    exact ⟨y, by simp⟩

-- This checks the public simulation interface on an actual adaptive certified program.
example :
    Prod.map id (mapState (Fintype.linearCombination F (pairBasis (G := F) (1 : F) 11))) <$>
      (simulateQ (programmed (F := F) (G := F) (pairBasis (G := F) (1 : F) 11)
        (fun _ : Bool => (pairSample : ProbComp (Fin 2 → F))))
        (interactionProgram (sumAdversary.main ⟨(), fun _ => []⟩))).run (initial []) =ᵈ
      (simulateQ honest (interactionProgram (sumAdversary.main ⟨(), fun _ => []⟩))).run
        (mapState (Fintype.linearCombination F (pairBasis (G := F) (1 : F) 11)) (initial [])) :=
  programmed_simulation _ _ (fun _ => pairSample_uniform _ _ generator_bijective) _ _

-- Scalar-only programming uses the same imported public interface.
example :
    Fintype.linearCombination F (fun _ : Unit => (1 : F)) <$>
      (scalarSample : ProbComp (Unit → F)) =ᵈ
    ($ᵗ F : ProbComp F) := scalarSample_uniform _ generator_bijective

private def duplicateAdversary : Adversary F Gs Unit Bool (fun _ => Unit) Unit where
  main input := do
    let first ← Spec.query ⟨⟨false, fun _ => []⟩, fun _ => []⟩
    let second ← Spec.query ⟨⟨false, fun _ => []⟩, fun _ => []⟩
    let basis := extend (extend input.groups first.groups) second.groups
    return Explained.ofVectors basis () (fun s =>
      [fun i => if i.val = (input.groups s).length then 1 else 0,
       fun i => if i.val = (extend input.groups first.groups s).length then 1 else 0])
  algebraic input := by
    refine ⟨fun _ => .nil, fun first => ?_⟩
    refine ⟨fun _ => .nil, fun second => ?_⟩
    exact Explained.valid_ofVectors _ _ _

-- Receipt-level differences can cancel, even with honest uniform programming.
example (B : Fin 2 → F) (sample : Bool → ProbComp (Fin 2 → F)) :
    Pr{let z ← execution B sample duplicateAdversary []}[
      RepresentationCollision z.1 ∧ relationVector z.2.2 z.1 = 0] = 1 := by
  simp [execution, runProgram, interactionProgram, duplicateAdversary, programmed, game,
    oracle_apply, initial, reply, Explained.ofVectors, extend, RepresentationCollision,
    relationVector, transport, evaluate, List.mapIdx_cons, List.mapIdx_nil, prEvent_norm,
    show (1 : F) ≠ 0 by decide]

-- A cached response still pushes a fresh handle into the table.
example (r : Fin 2 → F) :
    ((do
      let first ← handle (Fintype.linearCombination F (pairBasis (G := F) 1 11))
        (fun _ : Bool => pure r) ⟨false, fun _ => []⟩
      let second ← handle (Fintype.linearCombination F (pairBasis (G := F) 1 11))
        (fun _ : Bool => pure r) ⟨false, fun _ => []⟩
      pure (first.groups (), second.groups ())).run' (fun _ => [])).run' (initial []) =
        (pure ([0], [1]) : ProbComp _) := by
  simp [handle_apply, StateT.run'_eq, oracle_apply, initial]

-- Two queries on one label install two handles to one sampled element, whatever it is.
example :
    Pr{let z ← ((do
      let _ ← handle id (fun _ : Bool => ($ᵗ F : ProbComp F)) ⟨false, fun _ => []⟩
      let _ ← handle id (fun _ : Bool => ($ᵗ F : ProbComp F)) ⟨false, fun _ => []⟩
      pure ()).run (fun _ => [])).run (initial [])}[∃ g, z.1.2 () = [g, g]] = 1 := by
  refine prEvent_eq_one_of_forall_mem_support _ _ fun z hz => ?_
  obtain ⟨y, hy⟩ : ∃ y, z.1.2 = fun _ => [y, y] := by
    simpa [handle_apply, oracle_apply, initial] using
      (by simp [handle_apply, oracle_apply, initial] at hz; exact hz.imp fun _ h => by rw [← h])
  exact ⟨y, by rw [hy]⟩

/-- The difference of two identical receipt rows cancels under representation transport. -/
theorem transport_duplicate_rows (r : Fin 2 → ZMod 101) : transport [r, r] [1, -1] = 0 := by
  simp [transport, evaluate, List.mapIdx_cons, List.mapIdx_nil]

private abbrev CoinSpec (Label : Type) := explainedSpec F Gs (GroupModel.CoinQuery Label)
  (GroupModel.CoinReply (fun _ => Unit))

private def collisionAdversary {Label : Type} (firstLabel : Label) (nextLabel : F → Label) :
    Adversary F Gs Unit (GroupModel.CoinQuery Label)
      (GroupModel.CoinReply (fun _ => Unit)) Unit where
  main input := do
    let first ← (CoinSpec Label).query ⟨⟨.inl firstLabel, fun _ => []⟩, fun _ => []⟩
    let second ← (CoinSpec Label).query
      ⟨⟨.inl (nextLabel ((first.groups ()).getD 0 0)), fun _ => []⟩, fun _ => []⟩
    let basis := extend (extend input.groups first.groups) second.groups
    return Explained.ofVectors basis () (fun s =>
      [fun i => if i.val = (input.groups s).length then 1 else 0,
       fun i => if i.val = (extend input.groups first.groups s).length then 1 else 0])
  algebraic input := by
    refine ⟨fun _ => .nil, fun first => ?_⟩
    refine ⟨fun _ => .nil, fun second => ?_⟩
    exact Explained.valid_ofVectors _ _ _

-- Repeated cached labels remain two receipts, but no longer win the normalized game.
example (B : Origin 0 Bool → F) :
    Pr{let z ← normalizedExecution (F := F) (G := F) B (collisionAdversary false fun _ => false)}[
      NormalizedCollision z.2.2 z.1] = 0 := by
  dsimp only [normalizedExecution, collisionAdversary]
  erw [runGameWithCoins_hash]
  simp only [initial, oracle_apply, QueryCache.empty_apply, map_pure, pure_bind]
  erw [runGameWithCoins_hash]
  simp [oracle_apply, reply, Explained.ofVectors, extend, NormalizedCollision,
    merge, transport, evaluate, List.mapIdx_cons, List.mapIdx_nil, prEvent_norm]


-- Equal values at different labels remain a real normalized collision.
example (g : F) :
    Pr{let z ← (normalizedExecution (n := 0) (F := F) (G := F) (fun _ => g)
      (collisionAdversary false fun _ => true))}[NormalizedCollision z.2.2 z.1] = 1 := by
  have hne := merge_pair_ne (F := F) (Sum.inr false : Origin 0 Bool) (Sum.inr true)
    (by decide)
  dsimp only [normalizedExecution, collisionAdversary]
  erw [runGameWithCoins_hash]
  simp only [initial, oracle_apply, QueryCache.empty_apply, map_pure, pure_bind]
  erw [runGameWithCoins_hash]
  simpa [oracle_apply, reply, Explained.ofVectors, extend, NormalizedCollision,
    evaluate, List.mapIdx_cons, List.mapIdx_nil, prEvent_norm] using hne


private abbrev adaptiveFinAdversary :=
  collisionAdversary (0 : Fin 2) fun g => if g = 0 then 0 else 1

-- The finite challenge-table bound accepts labels selected from previous group replies.
example :
    Pr{let w ← (normalizedTrial (F := F) (G := F) 1 (1 : F)
      adaptiveFinAdversary)}[NormalizedCollision w.2.2.2 w.2.1] ≤
      Pr{let b ← (DiffieHellman.dlogExperiment (1 : F)
        (DiscreteLogRelation.plainReduction (normalizedReduction (F := F) (G := F) (n := 1)
          adaptiveFinAdversary)))}[b = true] + 1 / 101 := by
  simpa only [ZMod.card, Nat.cast_ofNat] using
    normalizedTrial_le_dlog (F := F) (G := F) 1 (1 : F) one_ne_zero adaptiveFinAdversary

private def coinHandle : GroupModel.HandleAdversary F (GroupModel.discreteSig Unit) Gs
    Unit Bool (fun _ => Unit) Unit := fun _ => do
  let c : Fin 2 ← (GroupModel.HandleSpec F Unit Gs Bool (fun _ => Unit)).query
    (.inr (.inr (.inl 1)))
  (GroupModel.HandleSpec F Unit Gs Bool (fun _ => Unit)).query
    (.inr (.inr (.inr ⟨decide (c = 1), fun _ => []⟩)))

-- Ordinary imports suffice to transport the actual translated randomized handle run.
example (B : Fin 2 → F) (sample : Bool → ProbComp (Fin 2 → F))
    (z : (Explained F Unit Gs × Groups Gs) × State Bool (Fin 2 → F))
    (hz : z ∈ support (((GroupModel.toExplained coinHandle (fun _ => id)).run
      (GroupModel.withCoins coins (programmed (F := F) (G := F) B sample))
      ⟨(), fun _ => []⟩).run (initial []))) :
    (transportExplained (fun _ => z.2.2) z.1.1 ()).map (Fintype.linearCombination F B) =
      z.1.1.value.groups () :=
  toExplained_programmed_transport B sample coinHandle (fun _ => id) (initial []) z hz

private abbrev NatCoinSpec := explainedSpec F Gs (GroupModel.CoinQuery ℕ)
  (GroupModel.CoinReply (fun _ => Unit))

private def adaptiveCoinAdversary :
    Adversary F Gs Unit (GroupModel.CoinQuery ℕ)
      (GroupModel.CoinReply (fun _ => Unit)) Unit where
  main input := do
    let coin ← NatCoinSpec.query ⟨⟨.inr 1, fun _ => []⟩, fun _ => []⟩
    let first ← NatCoinSpec.query ⟨⟨.inl coin.data.val, fun _ => []⟩, fun _ => []⟩
    let secondLabel := if (first.groups ()).getD 0 0 = 0 then coin.data.val else coin.data.val + 1
    let second ← NatCoinSpec.query ⟨⟨.inl secondLabel, fun _ => []⟩, fun _ => []⟩
    let beforeHash := extend input.groups coin.groups
    let afterFirst := extend beforeHash first.groups
    return Explained.ofVectors (extend afterFirst second.groups) () (fun s =>
      [fun i => if i.val = (beforeHash s).length then 1 else 0,
       fun i => if i.val = (afterFirst s).length then 1 else 0])
  algebraic input := by
    refine ⟨fun _ => .nil, fun coin => ?_⟩
    refine ⟨fun _ => .nil, fun first => ?_⟩
    refine ⟨fun _ => .nil, fun second => ?_⟩
    exact Explained.valid_ofVectors _ _ _

private theorem adaptiveCoinAdversary_bound (n : ℕ) :
    HashQueryBound (F := F) (G := F) n 2 adaptiveCoinAdversary := by
  intro fixed
  simp only [rawProgram, interactionProgram, adaptiveCoinAdversary,
    simulateQ_bind, simulateQ_spec_query, simulateQ_pure, rawGame]
  apply isQueryBoundP_bind (n := 0) (m := 2)
  · apply (isQueryBoundP_map_iff _ _ _).mpr
    simp
  · intro coin _
    apply isQueryBoundP_bind (n := 1) (m := 1)
    · apply (isQueryBoundP_map_iff _ _ _).mpr
      simp
    · intro first _
      apply isQueryBoundP_bind (n := 1) (m := 0)
      · apply (isQueryBoundP_map_iff _ _ _).mpr
        simp
      · intro second _
        exact isQueryBoundP_pure (p := fun t : ℕ ⊕ ℕ => t.isRight) _ _

-- The adversary makes two hash queries, so it does not meet a budget of one.
example (n : ℕ) : ¬ HashQueryBound (F := F) (G := F) n 1 adaptiveCoinAdversary := by
  intro h
  have h := (OracleComp.isQueryBoundP_def _ _ _).mp (h 0)
  have h := h.2 (0 : Fin 2)
  have h : ¬ true = true ∨ 0 < 0 := (h.2 (0 : F)).1
  simp at h

-- Ordinary imports expose the final lazy-oracle bound on an infinite label type. The first
-- label depends on a private coin; the second depends on both that coin and a hash reply.
example :
    Pr{let z ← lazyTrial (F := F) (G := F) 1 adaptiveCoinAdversary}[
      NormalizedCollision (receiptOrigins 1 z.2) z.1] ≤
      Pr{let b ← (DiffieHellman.dlogExperiment (1 : F)
        (DiscreteLogRelation.plainReduction
          (lazyRelationReduction (F := F) (G := F) (n := 1) (q := 2)
            adaptiveCoinAdversary)))}[b = true] + 1 / 101 := by
  simpa only [ZMod.card, Nat.cast_ofNat] using
    lazyTrial_le_dlog (F := F) (G := F) 1 2 (1 : F) generator_bijective
      adaptiveCoinAdversary (adaptiveCoinAdversary_bound 1)

section Solver

variable {K : Type} [Field K] [DecidableEq K]

private abbrev KGroups (K : Type) := fun _ : Unit => K

/-- One element explained in two ways from a received `x` and a hash reply `y`: as `y` and as
`(y / x) • x`, or, when `x = 0`, as `x` and as `0`. -/
private def solverOutput (inputs replies : Groups (KGroups K)) : Explained K Unit (KGroups K) :=
  Explained.ofVectors (extend inputs replies) () (fun _ =>
    if (inputs ()).getD 0 0 = 0 then [fun i => if i.val = 0 then 1 else 0, fun _ => 0]
    else [fun i => if i.val = 0 then 0 else 1,
      fun i => if i.val = 0 then (replies ()).getD 0 0 / (inputs ()).getD 0 0 else 0])

private def solver : Adversary K (KGroups K) Unit (GroupModel.CoinQuery Bool)
    (GroupModel.CoinReply (fun _ => Unit)) Unit where
  main := fun ⟨_, groups⟩ => do
    let r ← (explainedSpec K (KGroups K) (GroupModel.CoinQuery Bool)
      (GroupModel.CoinReply (fun _ => Unit))).query ⟨⟨.inl false, fun _ => []⟩, fun _ => []⟩
    return solverOutput groups r.groups
  algebraic _ := ⟨fun _ => .nil, fun _ => Explained.valid_ofVectors _ _ _⟩

private theorem lazyExecution_solver [SampleableType K] (fixed : Fin 1 → K) :
    lazyExecution fixed solver =
      (fun y => (solverOutput (fun _ => List.ofFn fixed) (reply y).groups, [(false, y)])) <$>
        ($ᵗ K : ProbComp K) := by
  have h : rawProgram (solver.main ⟨(), fun _ => List.ofFn fixed⟩) =
      (liftM ((unifSpec + (Bool →ₒ K)).query (.inr false)) :
          OracleComp (unifSpec + (Bool →ₒ K)) K) >>= fun y =>
        pure (solverOutput (fun _ => List.ofFn fixed) (reply y).groups) := rfl
  rw [lazyExecution, h]
  have hh : (SlotRenaming.honest (D := Bool) (R := K) (.inr false)).run (∅, []) =
      (fun y => (y, (∅ : (Bool →ₒ K).QueryCache).cacheQuery false y, [(false, y)])) <$>
        ($ᵗ K : ProbComp K) := by
    change (fun z => (z.1, z.2, [] ++ [(false, z.1)])) <$>
      ((Bool →ₒ K).randomOracle false).run ∅ = _
    rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ (by simp)]
    simp [uniformSampleImpl, Functor.map_map]
  simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind,
    StateT.run_pure]
  rw [hh]
  simp [Functor.map_map]

-- The lazy trial can be won: this solver wins it with probability one.
example [SampleableType K] : Pr{let z ← lazyTrial (F := K) (G := K) 1 solver}[
    NormalizedCollision (receiptOrigins 1 z.2) z.1] = 1 := by
  refine prEvent_eq_one_of_forall_mem_support _ _ fun z hz => ?_
  obtain ⟨fixed, _, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [lazyExecution_solver, support_map] at hz
  obtain ⟨y, _, rfl⟩ := hz
  by_cases h : fixed 0 = 0
  · refine ⟨[1, 0], [0, 0], 0, ?_, ?_, fun he => ?_⟩
    · simp [solverOutput, Explained.ofVectors, extend, reply, h]
    · simp [solverOutput, Explained.ofVectors, extend, reply, h, evaluate]
    · simpa [merge, transport, evaluate, receiptOrigins] using congrFun he (.inl 0)
  · refine ⟨[0, 1], [y / fixed 0, 0], y, ?_, ?_, fun he => ?_⟩
    · simp [solverOutput, Explained.ofVectors, extend, reply, h]
    · simp [solverOutput, Explained.ofVectors, extend, reply, h, evaluate]
    · simpa [merge, transport, evaluate, receiptOrigins] using congrFun he (.inr false)

end Solver

section Instances

open GroupModel

section Tracking

variable {K : Type} [Field K] [DecidableEq K] [SampleableType K]

private theorem update_unit {β : Type} (f : Unit → β) (v : β) :
    Function.update f () v = fun _ => v :=
  funext fun u => by cases u; simp

/-- The signing query in the tracking instance. It looks its input up for itself by `gameLookup`,
pushes `sk` times the stored element by `pushGiven`, and appends the handle to `given`. -/
private def trackedSign (sk : K) :
    QueryImpl (handleSpec (S := Unit) Bool (fun _ => Unit))
      (StateT (Tbl fun _ : Unit => Coeffs K × K)
        (StateT ((Unit → List Handle) × State Bool K) ProbComp)) where
  toFun q tbl st := do
    let x ← (gameLookup (fun _ => ($ᵗ K : ProbComp K)) q.data).run st.2
    let y ← (pushGiven () (sk * x.1) : StateT _ ProbComp Handle).run tbl
    pure ((⟨(), fun _ => [y.1]⟩, y.2), Function.update st.1 () (st.1 () ++ [y.1]), x.2)

omit [DecidableEq K] [SampleableType K] in
private theorem pushGiven_run (tbl : Tbl fun _ : Unit => Coeffs K × K) (g : K) :
    (pushGiven () g : StateT _ ProbComp Handle).run tbl =
      pure ((tbl ()).length, append tbl () (Pi.single (tbl ()).length 1, g)) :=
  rfl

omit [DecidableEq K] in
private theorem trackedSign_apply (sk : K) (q : Message Bool (fun _ : Unit => Handle))
    (tbl : Tbl fun _ : Unit => Coeffs K × K) (st : (Unit → List Handle) × State Bool K) :
    ((trackedSign sk q).run tbl).run st =
      (gameLookup (fun _ => ($ᵗ K : ProbComp K)) q.data).run st.2 >>= fun x =>
        (pushGiven () (sk * x.1) : StateT _ ProbComp Handle).run tbl >>= fun y =>
          pure ((⟨(), fun _ => [y.1]⟩, y.2), Function.update st.1 () (st.1 () ++ [y.1]), x.2) :=
  rfl

/-- Group queries, hash queries `.inr (.inl _)` and signing queries `.inr (.inr _)`. -/
private abbrev SignSpec (K : Type) := spec K (discreteSig Unit) +
  (handleSpec (S := Unit) Bool (fun _ => Unit) + handleSpec (S := Unit) Bool (fun _ => Unit))

/-- Run a computation in the tracking instance, with `trackedHandle` for hash queries and
`trackedSign sk` for signing queries, from an empty table, no given handle and an empty cache. -/
private def signRun (sk : K) {α : Type} (oa : OracleComp (SignSpec K) α) :
    ProbComp ((α × Tbl fun _ : Unit => Coeffs K × K) × (Unit → List Handle) × State Bool K) :=
  StateT.run (run (tracking (Model.discrete (F := K) fun _ : Unit => K))
    (fun _ : Unit => (Prod.snd : Coeffs K × K → K))
    (trackedHandle (Label := Bool) (F := K) id (fun _ => ($ᵗ K : ProbComp K)) + trackedSign sk) oa
      (fun _ => [])) (fun _ => [], initial [])

/-- A hash query on `l`, returning its reply handle. -/
private def hashQuery (l : Bool) : OracleComp (SignSpec K) Handle :=
  (fun r => (r.groups ()).headD 0) <$> (SignSpec K).query (.inr (.inl ⟨l, fun _ => []⟩))

/-- A signing query on `l`, returning the handle of the signature. -/
private def signQuery (l : Bool) : OracleComp (SignSpec K) Handle :=
  (fun r => (r.groups ()).headD 0) <$> (SignSpec K).query (.inr (.inr ⟨l, fun _ => []⟩))

/-- Sign `false`, then hash `false` twice. -/
private def signThenHashTwice : OracleComp (SignSpec K) (Handle × Handle × Handle) := do
  let s ← signQuery false
  let a ← hashQuery false
  let b ← hashQuery false
  pure (s, a, b)

/-- Hash `false`, then sign `false`. -/
private def hashThenSign : OracleComp (SignSpec K) (Handle × Handle) := do
  let a ← hashQuery false
  let s ← signQuery false
  pure (a, s)

-- The test of milestone 4 of issue #846: "after a signing query that looks an input up for
-- itself, two hash queries on that input return two handles to one sampled element, and `given`
-- gains two handles." The run goes through `run`, whose group handler sits beside the two game
-- oracles. One element `g` is sampled, by the signing lookup, and stored in the cache. The
-- signature `sk * g` is the given entry at handle 0. The two hash replies are given entries at
-- handles 1 and 2 that both hold `g`, and the receipts hold only these two replies.
private theorem signThenHashTwice_eq (sk : K) :
    signRun sk signThenHashTwice = (fun g : K => (((0, 1, 2),
        fun _ => [(Pi.single 0 1, sk * g), (Pi.single 1 1, g), (Pi.single 2 1, g)]),
        fun _ => [0, 1, 2], (∅ : (Bool →ₒ K).QueryCache).cacheQuery false g, [g, g])) <$>
      ($ᵗ K : ProbComp K) := by
  simp only [signRun, signThenHashTwice, hashQuery, signQuery, run, simulateQ_bind, simulateQ_map,
    simulateQ_spec_query, simulateQ_pure, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
    StateT.run_bind, StateT.run_map, StateT.run_pure]
  simp [trackedSign_apply, trackedHandle_apply, oracle_apply, gameLookup_apply, initial,
    pushGiven_run, append, update_unit]

-- The milestone's statement as an event of probability `1`. It fails if the signing lookup does
-- not store its element in the cache (the hash replies would then hold another sample), if a
-- cached hash reply is not a new given entry, or if a repeated query returns the handle of its
-- first reply, as a cache of handles would.
private theorem hash_twice_after_sign (sk : K) :
    Pr{let z ← signRun sk signThenHashTwice}[∃ s a b g, z.1.1 = (s, a, b) ∧ a ≠ b ∧
      z.2.2.1 false = some g ∧ (lookup z.1.2 () s).2 = sk * g ∧ (lookup z.1.2 () a).2 = g ∧
      (lookup z.1.2 () b).2 = g ∧ z.2.1 () = [s] ++ [a, b]] = 1 := by
  refine prEvent_eq_one_of_forall_mem_support _ _ fun z hz => ?_
  rw [signThenHashTwice_eq, support_map] at hz
  obtain ⟨g, -, rfl⟩ := hz
  exact ⟨0, 1, 2, g, by simp [lookup]⟩

-- A lookup the game makes for itself pushes nothing: a signing query adds only its signature as
-- a given entry, and it fills the cache while the receipts stay empty. It fails if `gameLookup`
-- records a receipt, or if the signature is not computed from the element stored in the cache.
example (sk : K) :
    signRun sk (signQuery false) = (fun g : K => ((0, fun _ => [(Pi.single 0 1, sk * g)]),
      fun _ => [0], (∅ : (Bool →ₒ K).QueryCache).cacheQuery false g, [])) <$>
        ($ᵗ K : ProbComp K) := by
  simp only [signRun, signQuery, run, simulateQ_map, simulateQ_spec_query,
    QueryImpl.add_apply_inr, StateT.run_map]
  simp [trackedSign_apply, gameLookup_apply, initial, pushGiven_run, append, update_unit]

-- The hit branch of `gameLookup`, a lookup in verification: after a hash query on `false`, a
-- signing query on `false` signs the hashed element. Only one element is sampled, the receipts
-- hold only the hash reply, and `given` gains only the signature. It fails if `gameLookup`
-- samples again on a cached input or records a receipt.
example (sk : K) :
    signRun sk hashThenSign = (fun g : K => (((0, 1),
        fun _ => [(Pi.single 0 1, g), (Pi.single 1 1, sk * g)]),
        fun _ => [0, 1], (∅ : (Bool →ₒ K).QueryCache).cacheQuery false g, [g])) <$>
      ($ᵗ K : ProbComp K) := by
  simp only [signRun, hashThenSign, hashQuery, signQuery, run, simulateQ_bind, simulateQ_map,
    simulateQ_spec_query, simulateQ_pure, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
    StateT.run_bind, StateT.run_map, StateT.run_pure]
  simp [trackedSign_apply, trackedHandle_apply, oracle_apply, gameLookup_apply, initial,
    pushGiven_run, append, update_unit]

/-- The signing query on the real table. It looks its input up for itself by `gameLookup` and
pushes `sk` times the stored element. -/
private def sign (sk : K) :
    QueryImpl (handleSpec (S := Unit) Bool (fun _ => Unit))
      (StateT (Tbl fun _ : Unit => K) (StateT (State Bool K) ProbComp)) where
  toFun q tbl st := do
    let x ← (gameLookup (fun _ => ($ᵗ K : ProbComp K)) q.data).run st
    let y ← (push () (sk * x.1) : StateT (Tbl fun _ : Unit => K) ProbComp Handle).run tbl
    pure ((⟨(), fun _ => [y.1]⟩, y.2), x.2)

/-- `sign` with the given handles kept beside the hash state, as `handleGiven` is `handle` with
them. -/
private def signGiven (sk : K) :
    QueryImpl (handleSpec (S := Unit) Bool (fun _ => Unit))
      (StateT (Tbl fun _ : Unit => K) (StateT ((Unit → List Handle) × State Bool K) ProbComp))
    where
  toFun q tbl st :=
    (fun z => (z.1, Function.update st.1 () (st.1 () ++ z.1.1.groups ()), z.2)) <$>
      ((sign sk q).run tbl).run st.2

-- The per-step hypotheses of the whole-run lemmas, discharged for the signing oracle: each step
-- of `trackedSign` keeps `Explains`, forgetting representations turns it into the step of
-- `signGiven`, and forgetting `given` turns that into the step of `sign`. The first fails if
-- `trackedSign` stops appending its handle to `given` or pushes other than by `pushGiven`. The
-- second fails if `sign` stops computing the real values of `trackedSign`. The third holds for
-- every `sign`, since `signGiven` is `sign` with `given`.
omit [DecidableEq K] in
private theorem explains_of_mem_support_trackedSign (sk : K) :
    ∀ t (tbl : Tbl fun _ : Unit => Coeffs K × K) (st : (Unit → List Handle) × State Bool K),
      Explains st.1 tbl → ∀ z ∈ support (((trackedSign sk t).run tbl).run st),
        Explains z.2.1 z.1.2 := by
  intro t tbl st ht z hz
  rw [trackedSign_apply] at hz
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨x, -, y, hy, rfl⟩ := hz
  exact explains_of_mem_support_pushGiven ht () (sk * x.1) y hy

omit [DecidableEq K] in
private theorem map_run_trackedSign (sk : K) (t : Message Bool (fun _ : Unit => Handle))
    (tbl : Tbl fun _ : Unit => Coeffs K × K) :
    Prod.map id (mapTbl fun _ => Prod.snd) <$> (trackedSign sk t).run tbl =
      (signGiven sk t).run (mapTbl (fun _ => Prod.snd) tbl) := by
  refine StateT.ext fun st => ?_
  have hlen : (mapTbl (fun _ => Prod.snd) tbl ()).length = (tbl ()).length := List.length_map _
  rw [StateT.run_map, trackedSign_apply]
  change _ = (fun z : ((handleSpec (S := Unit) Bool (fun _ => Unit)).Range t ×
      Tbl fun _ : Unit => K) × State Bool K =>
      (z.1, Function.update st.1 () (st.1 () ++ z.1.1.groups ()), z.2)) <$>
    ((gameLookup (fun _ => ($ᵗ K : ProbComp K)) t.data).run st.2 >>= fun x =>
      (push () (sk * x.1) : StateT (Tbl fun _ : Unit => K) ProbComp Handle).run
        (mapTbl (fun _ => Prod.snd) tbl) >>= fun y => pure ((⟨(), fun _ => [y.1]⟩, y.2), x.2))
  simp [pushGiven_run, push, StateT.run_modifyGet, mapTbl_append, hlen, Prod.map]

omit [DecidableEq K] in
private theorem map_run_signGiven (sk : K) (t : Message Bool (fun _ : Unit => Handle))
    (tbl : Tbl fun _ : Unit => K) (st : (Unit → List Handle) × State Bool K) :
    Prod.map id Prod.snd <$> ((signGiven sk t).run tbl).run st =
      ((sign sk t).run tbl).run st.2 := by
  change Prod.map id Prod.snd <$> ((fun z => (z.1, Function.update st.1 ()
    (st.1 () ++ z.1.1.groups ()), z.2)) <$> ((sign sk t).run tbl).run st.2) = _
  rw [Functor.map_map]
  exact id_map _

/-- Run a computation against `handle` for hash queries and `sign sk` for signing queries, from
an empty table and an empty cache. -/
private def realSignRun (sk : K) {α : Type} (oa : OracleComp (SignSpec K) α) :
    ProbComp ((α × Tbl fun _ : Unit => K) × State Bool K) :=
  StateT.run (run (Model.discrete (F := K) fun _ : Unit => K) (fun _ => id)
    (handle (Label := Bool) (G := K) id (fun _ => ($ᵗ K : ProbComp K)) + sign sk) oa
      (fun _ => [])) (initial [])

-- The whole-run invariant applied to `signRun`, the milestone's run with the signing oracle beside
-- `trackedHandle`, for every computation. No library proof applies
-- `explains_of_mem_support_run_trackedHandle`, so this is the only check that its hypothesis on the
-- game handler can be met by a handler that pushes given entries. It fails if that hypothesis asks
-- that game steps leave `given` unchanged, as group steps do, because `trackedSign` appends to it.
example (sk : K) {α : Type} (oa : OracleComp (SignSpec K) α) :
    ∀ z ∈ support (signRun sk oa), Explains z.2.1 z.1.2 := fun z hz =>
  explains_of_mem_support_run_trackedHandle _ id _ (trackedSign sk)
    (explains_of_mem_support_trackedSign sk) oa _ _
    (explains_trackInputs (F := K) fun _ : Unit => ([] : List K)) z hz

-- The projection of a whole tracking run to the real run, applied to `signRun` for every
-- computation: forgetting representations and `given` gives `realSignRun`. No library proof applies
-- `run_trackedHandle_map`, so this and the two real runs read off it below are the only checks that
-- its hypotheses can be met and that it lands on the real run. They fail if `run_trackedHandle_map`
-- lands on a run from another state than the hash state alone, or on another table than the real
-- values.
private theorem signRun_map (sk : K) {α : Type} (oa : OracleComp (SignSpec K) α) :
    Prod.map (Prod.map id (mapTbl fun _ => Prod.snd)) Prod.snd <$> signRun sk oa =
      realSignRun sk oa :=
  run_trackedHandle_map (Model.discrete fun _ : Unit => K) id (fun _ => ($ᵗ K : ProbComp K))
    (trackedSign sk) (signGiven sk) (sign sk) (map_run_trackedSign sk) (map_run_signGiven sk) oa
    (fun _ => []) (fun _ => [], initial [])

-- The real run of the milestone's test, read off `signThenHashTwice_eq` through `signRun_map`:
-- one element `g` is sampled, the signature `sk * g` is entry 0, and both hash replies hold `g`.
example (sk : K) : realSignRun sk signThenHashTwice = (fun g : K => (((0, 1, 2),
    fun _ => [sk * g, g, g]), (∅ : (Bool →ₒ K).QueryCache).cacheQuery false g, [g, g])) <$>
      ($ᵗ K : ProbComp K) := by
  rw [← signRun_map, signThenHashTwice_eq, Functor.map_map]
  rfl

/-- Hash `false` twice, then add the two reply handles with a group query. -/
private def hashTwiceAdd : OracleComp (SignSpec K) (Handle × Handle × Handle) := do
  let a ← hashQuery false
  let b ← hashQuery false
  let c ← (SignSpec K).query (.inl (.add () a b))
  pure (a, b, c)

-- A tracking run with a group query on hash replies. The two hash replies are the given entries
-- 0 and 1, and both hold the sampled element `g`. Adding them pushes entry 2, with the
-- representation `single 0 1 + single 1 1` and the value `2 • g`, and `given` stays `[0, 1]`.
-- The test adds rather than compares because the sum is a new table entry: the test then checks
-- the representation that a group query computes from the reply entries, where an equality query
-- checks only one `Bool`. It fails if a cached reply is not pushed as a new basis element, if a
-- reply handle is not appended to `given`, or if a cached reply carries another element.
private theorem signRun_hashTwiceAdd (sk : K) :
    signRun sk hashTwiceAdd = (fun g : K => (((0, 1, 2),
    fun _ => [(Pi.single 0 1, g), (Pi.single 1 1, g), (Pi.single 0 1 + Pi.single 1 1, 2 • g)]),
    fun _ => [0, 1], (∅ : (Bool →ₒ K).QueryCache).cacheQuery false g, [g, g])) <$>
    ($ᵗ K : ProbComp K) := by
  simp only [signRun, hashTwiceAdd, hashQuery, run, simulateQ_bind, simulateQ_map,
    simulateQ_spec_query, simulateQ_pure, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
    impl_apply, StateT.run_bind, StateT.run_map]
  simp only [OracleSpec.add_apply_inr, OracleSpec.add_apply_inl, List.headD_eq_head?_getD,
    initial, trackedHandle_apply, List.length_nil, append, List.nil_append, update_unit,
    oracle_apply, QueryCache.empty_apply, id_eq, Functor.map_map, List.head?_cons,
    Option.getD_some, push, lookup, List.getD_eq_getElem?_getD, StateT.run_modifyGet,
    bind_map_left, QueryCache.cacheQuery_self, List.cons_append, List.length_cons, Nat.reduceAdd,
    zero_add, pure_bind, two_smul]
  rw [map_eq_bind_pure_comp]
  rfl

-- The real run of `hashTwiceAdd`, read off `signRun_hashTwiceAdd` through `signRun_map`: the sum
-- entry holds `2 • g`.
example (sk : K) : realSignRun sk hashTwiceAdd = (fun g : K => (((0, 1, 2),
    fun _ => [g, g, 2 • g]), (∅ : (Bool →ₒ K).QueryCache).cacheQuery false g, [g, g])) <$>
      ($ᵗ K : ProbComp K) := by
  rw [← signRun_map, signRun_hashTwiceAdd, Functor.map_map]
  rfl

/-- Two tracked hash queries on `false`, from an empty table, no given handle and an empty
cache. -/
private def trackedTwice : ProbComp ((((Unit → List Handle) × (Unit → List Handle)) ×
    Tbl fun _ : Unit => Coeffs K × K) × (Unit → List Handle) × State Bool K) :=
  ((do
    let a ← trackedHandle (F := K) id (fun _ => ($ᵗ K : ProbComp K)) ⟨false, fun _ => []⟩
    let b ← trackedHandle (F := K) id (fun _ => ($ᵗ K : ProbComp K)) ⟨false, fun _ => []⟩
    pure (a.groups, b.groups)).run (fun _ => [])).run (fun _ => [], initial [])

-- `trackedHandle` itself: two queries on one label return handles 0 and 1, which are two given
-- entries holding one sampled element. It fails if a cached reply is not pushed, if its handle is
-- not appended to `given`, or if the cached reply carries another element.
example : (trackedTwice (K := K)) = (fun g : K => (((fun _ => [0], fun _ => [1]),
      fun _ => [(Pi.single 0 1, g), (Pi.single 1 1, g)]),
      fun _ => [0, 1], (∅ : (Bool →ₒ K).QueryCache).cacheQuery false g, [g, g])) <$>
    ($ᵗ K : ProbComp K) := by
  simp [trackedTwice, trackedHandle_apply, oracle_apply, initial, append, StateT.run_bind,
    update_unit]

/-- Hash `false` and then `true` in the tracking instance, from the input table of one element
`x`, whose given handle is 0. -/
private def trackedFromInput (x : K) : ProbComp ((((Unit → List Handle) × (Unit → List Handle)) ×
    Tbl fun _ : Unit => Coeffs K × K) × (Unit → List Handle) × State Bool K) :=
  ((do
    let a ← trackedHandle (F := K) id (fun _ => ($ᵗ K : ProbComp K)) ⟨false, fun _ => []⟩
    let b ← trackedHandle (F := K) id (fun _ => ($ᵗ K : ProbComp K)) ⟨true, fun _ => []⟩
    pure (a.groups, b.groups)).run (trackInputs fun _ => [x])).run
      (fun _ => List.range 1, initial [])

-- The tracking lemmas on a run that starts from `trackInputs`: the basis is nonempty, so the
-- reply handles are 1 and 2. The invariant holds on the final state, through
-- `explains_of_mem_support_trackedHandle` at each step, and `given` is `[0, 1, 2]`, through
-- `given_of_mem_support_trackedHandle`. It fails if a step breaks the invariant, or if the
-- reply handles do not follow the input handle.
example (x : K) : ∀ z ∈ support (trackedFromInput x),
    Explains z.2.1 z.1.2 ∧ z.2.1 () = [0, 1, 2] := by
  intro z hz
  simp only [trackedFromInput, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨w, hw, v, hv, rfl⟩ := hz
  have h₁ := explains_of_mem_support_trackedHandle _ _ _ _ _
    (explains_trackInputs (F := K) fun _ : Unit => [x]) w hw
  refine ⟨explains_of_mem_support_trackedHandle _ _ _ _ _ h₁ v hv, ?_⟩
  rw [given_of_mem_support_trackedHandle _ _ _ _ _ v hv,
    given_of_mem_support_trackedHandle _ _ _ _ _ w hw]
  rw [trackedHandle_apply, support_map] at hw hv
  obtain ⟨_, -, rfl⟩ := hw
  obtain ⟨_, -, rfl⟩ := hv
  simp [trackInputs, append]

end Tracking

/-- Run two symbolic hash queries from an empty table and an empty cache. -/
private noncomputable def symbolicTwice (l₁ l₂ : Bool) :
    ProbComp (((Unit → List Handle) × (Unit → List Handle)) ×
      Tbl (fun _ : Unit => MvPolynomial (HashToGroup.Origin 0 Bool) F)) :=
  (fun z => z.1) <$> ((do
    let a ← symbolicHandle F 0 ⟨l₁, fun _ => []⟩
    let b ← symbolicHandle F 0 ⟨l₂, fun _ => []⟩
    pure (a.groups, b.groups)).run (fun _ => [])).run (initial [])

-- Symbolic instance: two queries push the variables of their labels at two fresh handles, so a
-- repeated label gives two handles to one variable and two labels give two different variables.
-- The second step meets the hypothesis of `symbolicHandle_run` by
-- `cache_of_mem_support_symbolicHandle` on the first step. These fail if a repeated label gets a
-- new variable, if two labels share one, or if a step stores an origin other than its label's.
private theorem symbolicTwice_eq (l₁ l₂ : Bool) :
    symbolicTwice l₁ l₂ = pure ((fun _ => [0], fun _ => [1]),
      fun _ => [MvPolynomial.X (.inr l₁), MvPolynomial.X (.inr l₂)]) := by
  have h₁ := symbolicHandle_run (F := F) 0 ⟨l₁, fun _ => []⟩ (fun _ => []) (initial [])
    (by simp [initial])
  have hc := cache_of_mem_support_symbolicHandle (F := F) 0 ⟨l₁, fun _ => []⟩ (fun _ => [])
    (initial []) (by simp [initial]) _
    (by rw [h₁, support_pure]; exact Set.mem_singleton_iff.mpr rfl)
  simp only [symbolicTwice, StateT.run_bind]
  rw [h₁]
  simp only [pure_bind]
  rw [symbolicHandle_run]
  · simp
  · exact hc l₂

example : ∀ z ∈ support (symbolicTwice true false), (z.2 ())[0]? ≠ (z.2 ())[1]? := by
  simp [symbolicTwice_eq, MvPolynomial.X_injective.eq_iff]

-- The hypothesis of `symbolicHandle_run` is needed: from a cache that holds the origin `.inl 0`
-- at `false`, a query on `false` pushes the variable of `.inl 0`, not the variable of the label.
-- It fails if `symbolicHandle` ignores the cache.
example : ((symbolicHandle F 1 ⟨false, fun _ => []⟩).run (fun _ => [])).run
      ((∅ : (Bool →ₒ HashToGroup.Origin 1 Bool).QueryCache).cacheQuery false (.inl 0), []) =
    pure ((⟨(), fun _ => [0]⟩, fun _ => [MvPolynomial.X (.inl 0)]),
      (∅ : (Bool →ₒ HashToGroup.Origin 1 Bool).QueryCache).cacheQuery false (.inl 0), [.inl 0]) ∧
    (MvPolynomial.X (.inl 0) : MvPolynomial (HashToGroup.Origin 1 Bool) F) ≠
      MvPolynomial.X (.inr false) := by
  refine ⟨?_, by simp [MvPolynomial.X_injective.eq_iff]⟩
  simp [symbolicHandle, handle_apply, oracle_apply]

/-- Group queries and hash queries on `Bool`. -/
private abbrev HashSpec := spec F (discreteSig Unit) + handleSpec (S := Unit) Bool (fun _ => Unit)

/-- Hash `false` twice, then compare the two reply handles with a group equality query. -/
private def hashTwiceCompare : OracleComp HashSpec (Handle × Handle × Bool) := do
  let a ← (fun r => (r.groups ()).headD 0) <$> (HashSpec).query (.inr ⟨false, fun _ => []⟩)
  let b ← (fun r => (r.groups ()).headD 0) <$> (HashSpec).query (.inr ⟨false, fun _ => []⟩)
  let e ← (HashSpec).query (.inl (.eq () a b))
  pure (a, b, e)

-- Two handles to one variable are not a collision: the equality query on the two reply handles
-- 0 and 1 of a repeated label compares true in the symbolic run, and true with probability `1` in
-- the real run against the uniform oracle. These fail if a repeated label gets a new variable, or
-- if a cached real reply carries another element.
example : (fun z => z.1.1) <$> StateT.run
    (run (symbolic F (discreteSig Unit) (HashToGroup.Origin 0 Bool)) (fun _ => id)
      (symbolicHandle F 0) hashTwiceCompare (fun _ => [])) (initial []) = pure (0, 1, true) := by
  simp only [hashTwiceCompare, run, simulateQ_bind, simulateQ_map, simulateQ_spec_query,
    simulateQ_pure, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, impl_apply,
    StateT.run_bind, StateT.run_map, StateT.run_get, StateT.run_pure, pure_bind]
  simp [symbolicHandle, handle_apply, oracle_apply, initial, lookup]
  rfl

/-- The real run of `hashTwiceCompare` against the uniform oracle, from an empty table and an
empty cache. -/
private noncomputable def realCompare :
    ProbComp (((Handle × Handle × Bool) × Tbl fun _ : Unit => F) × State Bool F) :=
  StateT.run (run (Model.discrete fun _ : Unit => F) (fun _ => id)
    (handle id fun _ => ($ᵗ F : ProbComp F)) hashTwiceCompare (fun _ => [])) (initial [])

private theorem realCompare_eq : realCompare = (fun g : F => (((0, 1, true), fun _ => [g, g]),
    (∅ : (Bool →ₒ F).QueryCache).cacheQuery false g, [g, g])) <$> ($ᵗ F : ProbComp F) := by
  simp only [realCompare, hashTwiceCompare, run, simulateQ_bind, simulateQ_map,
    simulateQ_spec_query, simulateQ_pure, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
    impl_apply, StateT.run_bind, StateT.run_map, StateT.run_get, StateT.run_pure, pure_bind]
  simp [handle_apply, oracle_apply, initial, lookup]
  rfl

example : Pr{let z ← realCompare}[z.1.1 = (0, 1, true)] = 1 := by
  refine prEvent_eq_one_of_forall_mem_support _ _ fun z hz => ?_
  rw [realCompare_eq, support_map] at hz
  obtain ⟨g, -, rfl⟩ := hz
  rfl

open Classical in
/-- The tracking run of `hashTwiceCompare` against the uniform oracle that observes whole entries,
representation and value, from an empty table, no given handle and an empty cache. -/
private noncomputable def trackedCompare :
    ProbComp (((Handle × Handle × Bool) × Tbl fun _ : Unit => Coeffs F × F) ×
      (Unit → List Handle) × State Bool F) :=
  StateT.run (run (tracking (Model.discrete fun _ : Unit => F)) (fun _ => id)
    (trackedHandle id fun _ => ($ᵗ F : ProbComp F)) hashTwiceCompare (fun _ => []))
    (fun _ => [], initial [])

-- Why the tracking side observes real values: a tracking run with the hash oracle alone that
-- observes whole entries compares the two reply handles 0 and 1 of a repeated label as different,
-- because their representations `single 0 1` and `single 1 1` differ, while the real run compares
-- them as equal (`realCompare_eq`). It fails if a cached reply is pushed with the representation of
-- the first reply.
private theorem trackedCompare_eq : trackedCompare = (fun g : F => (((0, 1, false),
    fun _ => [(Pi.single 0 1, g), (Pi.single 1 1, g)]), fun _ => [0, 1],
    (∅ : (Bool →ₒ F).QueryCache).cacheQuery false g, [g, g])) <$> ($ᵗ F : ProbComp F) := by
  have hne : (Pi.single 0 1 : Coeffs F) ≠ Pi.single 1 1 := fun h => by
    simpa using congrFun h 0
  simp only [trackedCompare, hashTwiceCompare, run, simulateQ_bind, simulateQ_map,
    simulateQ_spec_query, simulateQ_pure, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
    impl_apply, StateT.run_bind, StateT.run_map, StateT.run_get, StateT.run_pure, pure_bind]
  simp only [OracleSpec.add_apply_inr, List.headD_eq_head?_getD, initial, trackedHandle_apply,
    List.length_nil, append, List.nil_append, update_unit, oracle_apply, QueryCache.empty_apply,
    id_eq, Functor.map_map, List.head?_cons, Option.getD_some, OracleSpec.add_apply_inl, lookup,
    List.getD_eq_getElem?_getD, bind_pure_comp, bind_map_left, List.length_append,
    List.length_cons, zero_add, lt_add_iff_pos_right, Order.lt_one_iff, getElem?_pos,
    Std.le_refl, List.getElem_append_right, tsub_self, List.getElem_cons_zero,
    QueryCache.cacheQuery_self, List.cons_append, Nat.reduceAdd, Order.lt_two_iff, zero_le,
    List.getElem_cons_succ, Prod.mk.injEq, hne, false_and, decide_false, pure_bind]
  rw [map_eq_bind_pure_comp]
  rfl

-- The projection of the symbolic run to the run of the fixed oracle, applied through an ordinary
-- import to a concrete handle computation. No library proof uses `run_symbolicHandle_evalHom`, so
-- this is the only check that its advertised statement elaborates at a concrete instance.
example (x : HashToGroup.Origin 0 Bool → F) :
    Prod.map id (mapTbl fun _ => evalAt (1 : F) x) <$>
        run (symbolic F (discreteSig Unit) (HashToGroup.Origin 0 Bool)) (fun _ => evalAt (1 : F) x)
          (symbolicHandle F 0) hashTwiceCompare (fun _ => []) =
      run (Model.discrete fun _ : Unit => F) (fun _ => id)
        (handle (fun o => x o • (1 : F)) fun l => pure (.inr l)) hashTwiceCompare (fun _ => []) :=
  run_symbolicHandle_evalHom 0 1 x hashTwiceCompare (fun _ => [])

end Instances

end HashToGroupTest
