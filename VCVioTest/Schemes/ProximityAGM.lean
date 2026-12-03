/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.Schemes.Proximity.Security
public import Mathlib.Algebra.Field.ZMod

/-! # Proximity fixtures over the field of order 101

Multiplication supplies the pairing and both generators are one. The tests check:
- the forgetful map, both reductions' lazy-cache computations and the query bounds on a one-hash
  adversary;
- the two collision events: an affine combination of two signatures on one slot is an affine
  collision; a cross-slot forgery at dimension zero, and a coefficient on a hash reply, are
  collisions of vectors but not affine collisions;
- that two signatures on one slot win the plain EUF-CMA experiment and lose the many-slot one;
- the bounds, for every dimension and adversary.

Sampling uses `Fin 101` directly, so importing this module does not enumerate the field.
-/

public section

open OracleComp OracleSpec GroupModel.Interaction GroupModel.LinearFunctional
open scoped ENNReal

namespace ProximityAGMTest

/-- Primality of the concrete scalar field. -/
local instance prime101 : Fact (Nat.Prime 101) := ⟨by decide⟩
/-- Uniform sampling without eager field enumeration. -/
local instance sampleField : SampleableType (ZMod 101) :=
  inferInstanceAs (SampleableType (Fin 101))

private abbrev K := ZMod 101
private abbrev Groups := Proximity.AGM.Group K K
private abbrev Spec := explainedSpec K Groups (Proximity.AGM.Query K Bool 0) Proximity.AGM.Reply

private def output (inputs : GroupModel.Interaction.Groups Groups)
    (reply : Message Unit Groups) : Explained K (Proximity.Message K Bool 0) Groups :=
  Explained.ofVectors (extend inputs reply.groups) (0, false) (fun s => match s with
    | false => [fun i => if i.val = (inputs false).length then 1 else 0]
    | true => [])

private def oneHash :
    Proximity.AlgebraicAdversary K Bool K K 0 (LinearMap.mul K K) 1 1 where
  main input := do
    let reply ← Spec.query
      ⟨⟨.inl (.inr (none, false)), sourceInputs [] []⟩, fun _ => []⟩
    return output input.groups reply
  algebraic input := by
    constructor
    · exact fun s => by cases s <;> exact .nil
    · intro reply
      exact Explained.valid_ofVectors _ _ _

private theorem oneHash_raw (pk : K) :
    oneHash.toUnforgeableAdversary.main pk = (do
      let h ← (weightedInterfaceSpec (Proximity.Index Bool 0) (Proximity.Message K Bool 0) K).query
        (.inl (.inr (none, false)))
      pure ((0, false), h)) := by
  simp [Proximity.AlgebraicAdversary.toUnforgeableAdversary,
    Proximity.AlgebraicAdversary.rawMain, Proximity.AGM.program, oneHash, sourceOracle,
    output, Explained.ofVectors, Proximity.AGM.forgery, Proximity.AGM.initialInput,
    sourceInputs, extend, evaluate]

private theorem oneHash_good (X Y : K) :
    Proximity.goodReduction oneHash 1 X 1 Y = (fun ρ : K => ρ / ρ) <$> ($ᵗ K) := by
  simp only [Proximity.goodReduction, Proximity.AGM.goodProgram, indexedWeightedExtractionProgram,
    smul_eq_mul, mul_one, Proximity.AGM.program, sourceOracle, add_apply_inl,
    bind_pure_comp, add_apply_inr, oneHash, output, Explained.ofVectors, Matrix.zero_empty,
    extend, evaluate, List.length_append, List.getElem?_ofFn, Fin.cast_mk,
    Proximity.AGM.initialInput, sourceInputs, List.cons_append, List.nil_append,
    List.length_cons, List.length_nil, zero_add, simulateQ_map, simulateQ_query,
    OracleQuery.input_query, OracleQuery.cont_query, Functor.map_map, id_eq, Nat.reduceAdd,
    forgetExplanations_apply, id_map, StateT.run_map, Proximity.terms, List.ofFn_zero,
    weightedQuery,
    one_mul, map_pure, add_zero, bind_pure, bind_map_left, Proximity.AGM.coefficients,
    List.isEmpty_iff, List.headD_eq_head?_getD, map_bind, Order.lt_two_iff, List.mapIdx_cons,
    zero_le, ↓reduceDIte, Fin.zero_eta, Fin.isValue, Option.getD_some, add_le_iff_nonpos_left,
    nonpos_iff_eq_zero, Std.le_refl, Fin.mk_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    Option.getD_none, zero_mul, List.mapIdx_nil, List.sum_cons, List.sum_nil, List.map_cons,
    Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_ne_one, ↓reduceIte, Nat.mod_succ, List.map_nil,
    List.cons_ne_self, List.ofFn_succ, Fin.val_succ, Fin.val_eq_zero, List.head?_cons,
    simulateQ_bind,
    StateT.run'_eq, StateT.run_bind]
  have hstep :
      (indexedWeightedOracle (Proximity.terms (F := K) (dimension := 0)) (fun ρ : K => ρ)
        (fun _ ρ => ρ * X) (fun _ ρ => (ρ, (0 : K))) (fun _ ρ => ((0 : K), ρ))
        (.inl (.inr (none, false)))).run [(1, 0)] =
      (fun ρ : K => (ρ, [(1, 0), (ρ, 0)])) <$>
        ((Proximity.Index Bool 0 →ₒ K).query (none, false) :
          OracleComp (unifSpec + (Proximity.Index Bool 0 →ₒ K)) K) := rfl
  rw [hstep]
  have hquery :
      (liftM (liftM ((Proximity.Index Bool 0 →ₒ K).query (none, false)) :
        OracleComp (Proximity.Index Bool 0 →ₒ K) K) :
        OracleComp (unifSpec + (Proximity.Index Bool 0 →ₒ K)) K) =
      ((Proximity.Index Bool 0 →ₒ K).query (none, false) :
        OracleComp (unifSpec + (Proximity.Index Bool 0 →ₒ K)) K) :=
    OracleComp.liftComp_liftM_query _ _
  simp [hquery]

private theorem oneHash_bad (X Y : K) :
    Proximity.badReduction oneHash 1 X 1 Y = (do
      let _κ ← ($ᵗ K : ProbComp K)
      let r ← $ᵗ (K × K)
      return -r.2 / r.1) := by
  have hstep (κ : K) :
      (indexedWeightedOracle (Proximity.terms (F := K) (Slot := Bool) (dimension := 0))
        (fun r : K × K => r.1 * X + r.2)
        (fun _ r => κ * (r.1 * X + r.2)) (fun _ _ => ((0 : K), (0 : K))) (fun _ => id)
        (.inl (.inr (none, false)))).run [(0, 0)] =
      (fun r : K × K => (r.1 * X + r.2, [(0, 0), (0, 0)])) <$>
        ((Proximity.Index Bool 0 →ₒ (K × K)).query (none, false) :
          OracleComp (unifSpec + (Proximity.Index Bool 0 →ₒ (K × K))) (K × K)) := rfl
  simp [Proximity.badReduction, Proximity.AGM.badProgram, Proximity.AGM.program,
    indexedWeightedExtractionProgram, sourceOracle, oneHash, output, Explained.ofVectors,
    extend, evaluate, Proximity.AGM.initialInput, sourceInputs, Proximity.terms, weightedQuery,
    Proximity.AGM.coefficients, QueryImpl.simulateQ_add_liftM_right, hstep]

/-- The direct scheme is perfectly complete over `ZMod 101`, for every dimension and for
arbitrary natural-number slots, using the standard shared random-oracle runtime. -/
theorem perfectlyComplete (dimension : ℕ) :
    (Proximity.scheme (Slot := ℕ) (dimension := dimension)
      (LinearMap.mul (ZMod 101) (ZMod 101)) 1).PerfectlyComplete
        (ProbCompRuntime.rom (Proximity.Index ℕ dimension →ₒ ZMod 101)) :=
  Proximity.perfectlyComplete _ _

/-- A certified one-hash fixture forgets to the literal hash-and-return program; its good
reduction samples one scalar and returns that scalar divided by itself, reusing the cache. Its
bad reduction, after its signing key, samples the hashed slot's table pair `(a, b)` once, reusing
the cache for the target, and returns `-b / a`. -/
theorem one_hash_adversary_exists :
    ∃ A : Proximity.AlgebraicAdversary (ZMod 101) Bool (ZMod 101) (ZMod 101) 0
      (LinearMap.mul (ZMod 101) (ZMod 101)) 1 1,
      (∀ pk, A.toUnforgeableAdversary.main pk = (do
        let h ← (weightedInterfaceSpec (Proximity.Index Bool 0)
          (Proximity.Message (ZMod 101) Bool 0) (ZMod 101)).query
          (.inl (.inr (none, false)))
        pure ((0, false), h))) ∧
      (∀ X Y, Proximity.goodReduction A 1 X 1 Y =
        (fun ρ : ZMod 101 => ρ / ρ) <$> ($ᵗ (ZMod 101))) ∧
      (∀ X Y, Proximity.badReduction A 1 X 1 Y = (do
        let _κ ← ($ᵗ (ZMod 101) : ProbComp (ZMod 101))
        let r ← $ᵗ (ZMod 101 × ZMod 101)
        return -r.2 / r.1)) :=
  ⟨oneHash, oneHash_raw, oneHash_good, oneHash_bad⟩

/-- `Proximity.AlgebraicAdversary.QueryBound` is satisfiable: the one-hash fixture makes one hash
request and no signing request, at every key. -/
theorem queryBound_satisfiable :
    ∃ A : Proximity.AlgebraicAdversary (ZMod 101) Bool (ZMod 101) (ZMod 101) 0
      (LinearMap.mul (ZMod 101) (ZMod 101)) 1 1, A.QueryBound 1 0 := by
  refine ⟨oneHash, fun pk => ?_⟩
  simp [Proximity.AlgebraicAdversary.rawMain, Proximity.AGM.program, oneHash, sourceOracle, output,
    Explained.ofVectors, Proximity.AGM.initialInput, sourceInputs, extend, evaluate,
    Proximity.AGM.isHash, Proximity.AGM.isSign, OracleComp.isQueryBoundP_map_iff]

/-- The source collision predicate can hold with no replies: the zero vector equals the
empty signing combination, independently of the signature and the random-oracle values. -/
theorem freshCollision_empty_zero :
    Proximity.AGM.FreshCollision
      (⟨⟨((0 : Fin 1 → ZMod 101), false), sourceInputs [0] ([] : List (ZMod 101))⟩,
        fun s => if s then [] else [[0]]⟩ :
        Explained (ZMod 101) (Proximity.Message (ZMod 101) Bool 1)
          (Proximity.AGM.Group (ZMod 101) (ZMod 101))) [] := by
  simp [Proximity.AGM.FreshCollision, weightedSignedMessages]

/-- Signing vectors `0` and `1` on slot `false` and forging `2` with coefficients `-1, 2` is a fresh
affine collision: the coefficients on the slot sum to one and combine the vectors into `2`. -/
theorem freshAffineCollision_two_signatures :
    Proximity.AGM.FreshAffineCollision
      (⟨⟨(![2], false), sourceInputs [0] ([] : List (ZMod 101))⟩,
        fun s => if s then [] else [[0, -1, 2]]⟩ :
        Explained (ZMod 101) (Proximity.Message (ZMod 101) Bool 1)
          (Proximity.AGM.Group (ZMod 101) (ZMod 101)))
      [.inr (![0], false), .inr (![1], false)] := by
  have h12 : (-1 : ZMod 101) + 2 = 1 := by decide
  refine ⟨by decide, ?_⟩
  rintro ⟨_ | k, (_ | _)⟩ <;>
    simp [Proximity.coordinateWeight, Proximity.AGM.signingWeight, Proximity.AGM.coefficients,
      sourceInputs, evaluate, Matrix.cons_val_fin_one, h12]

/-- At dimension zero a fresh forgery on slot `false` after a signature on slot `true` is a
collision of vectors (both are empty) but not an affine collision: the forged slot's constant
base has weight one and no signed message on that slot. -/
theorem freshCollision_not_affine_dimension_zero :
    let out : Explained (ZMod 101) (Proximity.Message (ZMod 101) Bool 0)
        (Proximity.AGM.Group (ZMod 101) (ZMod 101)) :=
      ⟨⟨(![], false), sourceInputs [0] []⟩, fun s => if s then [] else [[0, 1]]⟩
    let tr : List (Proximity.Index Bool 0 ⊕ Proximity.Message (ZMod 101) Bool 0) :=
      [.inr (![], true)]
    Proximity.AGM.FreshCollision out tr ∧ ¬ Proximity.AGM.FreshAffineCollision out tr := by
  refine ⟨⟨by decide, funext fun k => k.elim0⟩, fun h => ?_⟩
  have := h.2 (none, false)
  simp [Proximity.coordinateWeight, Proximity.AGM.signingWeight, Proximity.AGM.coefficients,
    sourceInputs, evaluate] at this

/-- A coefficient on a hash reply does not count: explaining the forged signature by the hashed
constant base of its slot is a collision of vectors (the zero vector) but not an affine
collision. -/
theorem hashCoefficient_not_affine :
    let out : Explained (ZMod 101) (Proximity.Message (ZMod 101) Bool 1)
        (Proximity.AGM.Group (ZMod 101) (ZMod 101)) :=
      ⟨⟨(![0], false), sourceInputs [0] []⟩, fun s => if s then [] else [[0, 1]]⟩
    let tr : List (Proximity.Index Bool 1 ⊕ Proximity.Message (ZMod 101) Bool 1) :=
      [.inl (none, false)]
    Proximity.AGM.FreshCollision out tr ∧ ¬ Proximity.AGM.FreshAffineCollision out tr := by
  refine ⟨⟨by simp [weightedSignedMessages], ?_⟩, fun h => ?_⟩
  · funext k
    simp [Proximity.AGM.signingVector, Proximity.AGM.coefficients, sourceInputs, evaluate]
  · have := h.2 (none, false)
    simp [Proximity.coordinateWeight, Proximity.AGM.signingWeight, Proximity.AGM.coefficients,
      sourceInputs, evaluate] at this

/-- Sign vectors `0` and `1` on slot `false`, then output `2 • σ₁ - σ₀` as a signature on `2`. -/
@[expose] def twoSign :
    Proximity.AlgebraicAdversary (ZMod 101) Bool (ZMod 101) (ZMod 101) 1
      (LinearMap.mul (ZMod 101) (ZMod 101)) 1 1 where
  main input := do
    let r₀ ← (explainedSpec (ZMod 101) (Proximity.AGM.Group (ZMod 101) (ZMod 101))
      (Proximity.AGM.Query (ZMod 101) Bool 1) Proximity.AGM.Reply).query
      ⟨⟨.inr (![0], false), sourceInputs [] []⟩, fun _ => []⟩
    let r₁ ← (explainedSpec (ZMod 101) (Proximity.AGM.Group (ZMod 101) (ZMod 101))
      (Proximity.AGM.Query (ZMod 101) Bool 1) Proximity.AGM.Reply).query
      ⟨⟨.inr (![1], false), sourceInputs [] []⟩, fun _ => []⟩
    let inputs := extend (extend input.groups r₀.groups) r₁.groups
    return Explained.ofVectors inputs (![2], false) (fun s => match s with
      | false => [fun i => if i.val = (input.groups false).length then -1
          else if i.val = (input.groups false).length + 1 then 2 else 0]
      | true => [])
  algebraic input := by
    constructor
    · exact fun s => by cases s <;> exact .nil
    · intro r₀
      constructor
      · exact fun s => by cases s <;> exact .nil
      · intro r₁
        exact Explained.valid_ofVectors _ _ _

private theorem twoSign_raw (pk : K) :
    twoSign.toUnforgeableAdversary.main pk = (do
      let σ₀ : K ← (weightedInterfaceSpec (Proximity.Index Bool 1)
        (Proximity.Message K Bool 1) K).query (.inr (![0], false))
      let σ₁ : K ← (weightedInterfaceSpec (Proximity.Index Bool 1)
        (Proximity.Message K Bool 1) K).query (.inr (![1], false))
      pure ((![2], false), -σ₀ + 2 * σ₁)) := by
  simp [Proximity.AlgebraicAdversary.toUnforgeableAdversary,
    Proximity.AlgebraicAdversary.rawMain, Proximity.AGM.program, twoSign, sourceOracle,
    Explained.ofVectors, Proximity.AGM.forgery, Proximity.AGM.initialInput,
    sourceInputs, extend, evaluate]

/-- `twoSign` wins the plain EUF-CMA experiment on every key and table: its message is fresh and
its affine combination of two signatures on one slot verifies. -/
theorem twoSign_wins_plain (H : Proximity.Index Bool 1 → ZMod 101) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn H))
        (SignatureAlg.unforgeableExperiment twoSign.toUnforgeableAdversary) =
      (fun _ => true) <$> ($ᵗ (ZMod 101) : ProbComp (ZMod 101)) := by
  have h0 : ((0 : ZMod 101) = 2) = False := by decide
  have h1 : ((1 : ZMod 101) = 2) = False := by decide
  simp only [SignatureAlg.unforgeableExperiment, Proximity.scheme, smul_eq_mul, mul_one,
    bind_pure_comp, LinearMap.mul_apply_apply, SignatureAlg.runWithSigningOracle,
    SignatureAlg.signingOracle, QueryImpl.passthrough_add, LinearMap.mul_apply', twoSign_raw,
    add_apply_inr, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, QueryImpl.add_apply_inr, QueryImpl.withLogging_apply, map_bind,
    Functor.map_map, id_eq, simulateQ_map, bind_assoc, bind_map_left, WriterT.run_bind,
    WriterT.run_liftM, List.empty_eq, WriterT.run_tell, WriterT.run_map, map_pure, List.nil_append,
    pure_bind, List.cons_append, QueryLog.wasQueried, ne_eq, decide_not, Bool.not_not,
    QueryLog.getQ_cons, Prod.mk.injEq, Matrix.vecCons_inj, h0, and_true, ↓reduceIte, h1,
    QueryLog.getQ_nil, decide_true, Bool.true_and, simulateQ_unifFwdAnswerImpl_liftM,
    Proximity.hash_table, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    Matrix.cons_val_fin_one, zero_mul, Finset.sum_const_zero, add_zero, one_mul,
    Finset.sum_singleton]
  congr 1
  funext a
  rw [decide_eq_true_iff]
  ring

/-- It never wins the many-slot experiment, where the forged slot may have been signed only once.
Dropping the slot rule from the winning event would make this equal `twoSign_wins_plain`. -/
theorem twoSign_loses_manySlot (H : Proximity.Index Bool 1 → ZMod 101) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn H))
        (Proximity.unforgeableExperiment twoSign.toUnforgeableAdversary) =
      (fun _ => false) <$> ($ᵗ (ZMod 101) : ProbComp (ZMod 101)) := by
  simp [Proximity.unforgeableExperiment, twoSign_raw, SignatureAlg.runWithSigningOracle,
    SignatureAlg.signingOracle, QueryImpl.withLogging_apply, Proximity.scheme,
    Proximity.hash_table, simulateQ_unifFwdAnswerImpl_liftM, Proximity.Admissible]

/-- The headline instantiates over the field of order 101 with natural-number slots, for every
dimension and every algebraic adversary. -/
theorem security (dimension : ℕ)
    (A : Proximity.AlgebraicAdversary (ZMod 101) ℕ (ZMod 101) (ZMod 101) dimension
      (LinearMap.mul (ZMod 101) (ZMod 101)) 1 1) :
    Proximity.unforgeableAdvantage
      (ProbCompRuntime.rom (Proximity.Index ℕ dimension →ₒ ZMod 101))
      A.toUnforgeableAdversary ≤
      Pr{let b ← DLog11.experiment 1 1 (Proximity.goodReduction A)}[b = true] +
      Pr{let b ← DLog11.experiment 1 1 (Proximity.badReduction A)}[b = true] +
      1 / 101 := by
  have hg : Function.Surjective (· • (1 : ZMod 101) : ZMod 101 → ZMod 101) :=
    fun y => ⟨y, by simp⟩
  have he : LinearMap.mul (ZMod 101) (ZMod 101) 1 1 ≠ 0 := by simp
  simpa using Proximity.unforgeableAdvantage_le_of_algebraic A hg he

/-- The plain-game bound with explicit pathwise hash and signing budgets instantiates as well. -/
theorem security_plain (dimension : ℕ)
    (A : Proximity.AlgebraicAdversary (ZMod 101) ℕ (ZMod 101) (ZMod 101) dimension
      (LinearMap.mul (ZMod 101) (ZMod 101)) 1 1) (qh qs : ℕ)
    (hqueries : A.QueryBound qh qs) :
    SignatureAlg.unforgeableAdvantage
      (ProbCompRuntime.rom (Proximity.Index ℕ dimension →ₒ ZMod 101))
      A.toUnforgeableAdversary ≤
      Pr{let b ← DLog11.experiment 1 1 (Proximity.goodReduction A)}[b = true] +
      Pr{let b ← DLog11.experiment 1 1 (Proximity.badReduction A)}[b = true] +
      1 / 101 + Proximity.affineCollisionProbability A qh qs := by
  have hg : Function.Surjective (· • (1 : ZMod 101) : ZMod 101 → ZMod 101) :=
    fun y => ⟨y, by simp⟩
  have he : LinearMap.mul (ZMod 101) (ZMod 101) 1 1 ≠ 0 := by simp
  simpa using
    Proximity.signatureAlg_unforgeableAdvantage_le_add_affineCollision_of_queryBound A qh qs
      hqueries hg he

end ProximityAGMTest
