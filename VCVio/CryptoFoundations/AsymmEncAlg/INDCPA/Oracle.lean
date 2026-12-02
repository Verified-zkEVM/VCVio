/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
-/

module
public import VCVio.CryptoFoundations.AsymmEncAlg.Defs
public import VCVio.CryptoFoundations.SecExp.Measure
public import VCVio.OracleComp.Coercions.SubSpec.Basic
public import VCVio.OracleComp.Coercions.SubSpec.Measure
public import VCVio.OracleComp.Coinductive.WiredRun
public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.OracleComp.Constructions.UniformFinMeasure
public import VCVio.OracleComp.QueryTracking.QueryBound
public import VCVio.OracleComp.SimSemantics.Append
public import VCVio.ProgramLogic.Relational.SimulateQ
public import ToMathlib.Control.StateT
public import ToMathlib.Data.ENNReal.Gauss

/-!
# Asymmetric Encryption Schemes: IND-CPA Oracle Games

This file defines the multi-query left-or-right IND-CPA game of a public-key encryption scheme,
the left-or-right notion of Bellare, Desai, Jokipii and Rogaway (FOCS 1997) stated for public
keys. The adversary receives the public key, samples uniform randomness, and queries a challenge
oracle that answers every message pair `(m₁, m₂)` with a fresh encryption of `m₁` when the hidden
bit is `true` and of `m₂` when it is `false`. The oracle keeps no state, and a repeated pair is
encrypted afresh.

The advantage is the Boolean bias `|Pr[b' = b] - Pr[b' ≠ b]|` of the game. Because a `ProbComp`
computation cannot fail, it equals `2 * |Pr[b' = b] - 1/2|`, twice the textbook advantage. It is
also the distance between the experiments at `b = true` and `b = false`
(`AsymmEncAlg.IND_CPA_Advantage_eq_boolDist_LR`). The query bound
`AsymmEncAlg.IND_CPA_Adversary.MakesAtMostQueries q` counts every challenge query, repeated pairs
included, on every execution path.

The file also defines the left-or-right hybrid family that the generic one-time-to-many-time
lift (`VCVio.CryptoFoundations.AsymmEncAlg.INDCPA.GenericLift`) walks through. Hybrid `k` counts
the challenge queries and encrypts the left message of the first `k` of them and the right
message of the rest.

## Main definitions

* `AsymmEncAlg.IND_CPA_oracleSpec`: uniform sampling together with the challenge oracle.
* `AsymmEncAlg.IND_CPA_Adversary`: an oracle adversary that receives the public key and guesses
  the hidden bit; `IND_CPA_Adversary.MakesAtMostQueries` bounds its challenge queries.
* `AsymmEncAlg.IND_CPA_challengeOracle`, `AsymmEncAlg.IND_CPA_queryImpl`: the stateless
  challenge oracle and the full oracle implementation at a fixed public key and hidden bit.
* `AsymmEncAlg.IND_CPA_responder`: the same oracle as a probabilistic responder.
* `AsymmEncAlg.IND_CPA_Game`, `AsymmEncAlg.IND_CPA_Advantage`: the hidden-bit game and its
  Boolean bias; `AsymmEncAlg.IND_CPA_LR_Experiment` runs the game at a fixed bit.
* `AsymmEncAlg.IND_CPA_hybridChallengeOracle`, `AsymmEncAlg.IND_CPA_hybridQueryImpl`,
  `AsymmEncAlg.IND_CPA_LR_hybrid`: the counted hybrid oracle and the hybrid experiments.
* `AsymmEncAlg.IND_CPA_swapLens`: the interface map that swaps the two messages of each challenge
  query.

## Main statements

* `AsymmEncAlg.runAgainst_IND_CPA_swap`: swapping the two messages of every challenge query is
  responder pullback along a lens.
* `AsymmEncAlg.runAgainst_IND_CPA_responder_eq`: a machine implementing the adversary runs
  against the responder exactly as the adversary runs against `IND_CPA_queryImpl`.
* `AsymmEncAlg.IND_CPA_Advantage_eq_boolDist_LR`: the advantage is the distance between the
  all-left and all-right experiments.
* `AsymmEncAlg.IND_CPA_LR_hybrid_zero_evalDist_eq_right`,
  `AsymmEncAlg.IND_CPA_LR_hybrid_q_evalDist_eq_left_of_MakesAtMostQueries`: hybrid `0` is the
  all-right experiment, and hybrid `q` is the all-left experiment for an adversary making at
  most `q` challenge queries.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal

namespace AsymmEncAlg

variable {M PK SK C : Type}

section IND_CPA_Oracle

/-- The oracles of a multi-query IND-CPA adversary: uniform sampling `unifSpec` and the
left-or-right challenge oracle `M × M →ₒ C`, which takes two messages and returns a ciphertext. -/
abbrev IND_CPA_oracleSpec (_encAlg : AsymmEncAlg ProbComp M PK SK C) :=
  unifSpec + (M × M →ₒ C)

/-! ## Swapping the two challenge messages -/

/-- The lens on the challenge oracle that swaps the two messages of a query and leaves the
answer unchanged. -/
def IND_CPA_swapChallengeLens :
    PFunctor.Lens (M × M →ₒ C).toPFunctor (M × M →ₒ C).toPFunctor where
  toFunA mm := (mm.2, mm.1)
  toFunB _ := id

/-- The IND-CPA interface reduction that leaves randomness queries alone and swaps the two
messages at every challenge query. -/
def IND_CPA_swapLens (encAlg : AsymmEncAlg ProbComp M PK SK C) :
    PFunctor.Lens encAlg.IND_CPA_oracleSpec.toPFunctor
      encAlg.IND_CPA_oracleSpec.toPFunctor :=
  PFunctor.Lens.sumMap (PFunctor.Lens.id unifSpec.toPFunctor) IND_CPA_swapChallengeLens

@[simp] theorem IND_CPA_swapLens_query_left (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (t : unifSpec.Domain) : encAlg.IND_CPA_swapLens.toFunA (.inl t) = .inl t := rfl

@[simp] theorem IND_CPA_swapLens_query_right (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (mm : M × M) : encAlg.IND_CPA_swapLens.toFunA (.inr mm) = .inr (mm.2, mm.1) := rfl

/-- Running an IND-CPA adversary machine whose challenge queries have their messages swapped,
against a challenger `R`, equals running the original machine against the challenger that swaps
the messages of each challenge query before answering it. This is
`OracleComp.OracleMachine.runAgainst_wrap` for the lens `IND_CPA_swapLens`. -/
theorem runAgainst_IND_CPA_swap (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (machine : OracleMachine encAlg.IND_CPA_oracleSpec PK Bool)
    (R : ProbResponder encAlg.IND_CPA_oracleSpec) [R.IsExecutable]
    (k : ℕ) (r : R.State)
    (s : machine.State) :
    OracleMachine.runAgainst (machine.wrap encAlg.IND_CPA_swapLens) R k (r, s) =
      machine.runAgainst (R.pullback encAlg.IND_CPA_swapLens) k (r, s) :=
  OracleMachine.runAgainst_wrap encAlg.IND_CPA_swapLens machine R k r s

/-! ## Adversaries and the challenge oracle -/

/-- A multi-query IND-CPA adversary: given the public key, an oracle computation that may sample
uniformly and query the challenge oracle on any message pairs, and returns a guess of the hidden
bit (`true` for the left messages). -/
def IND_CPA_Adversary (encAlg : AsymmEncAlg ProbComp M PK SK C) :=
  PK → OracleComp encAlg.IND_CPA_oracleSpec Bool

/-- An IND-CPA adversary `MakesAtMostQueries q` when, for every public key, it makes at most `q`
queries to the challenge oracle on every execution path. Every query counts, repeated pairs
included. Uniform-sampling queries are unrestricted.

It is `OracleComp.IsQueryBoundP` with the predicate that selects the challenge-oracle queries. -/
def IND_CPA_Adversary.MakesAtMostQueries {encAlg : AsymmEncAlg ProbComp M PK SK C}
    (adversary : encAlg.IND_CPA_Adversary) (q : ℕ) : Prop :=
  ∀ pk, (adversary pk).IsQueryBoundP (· matches .inr _) q

/-- The left-or-right challenge oracle under public key `pk` and hidden bit `b`: every query `mm`
is answered by a fresh encryption of `mm.1` when `b = true` and of `mm.2` when `b = false`. -/
@[simps]
def IND_CPA_challengeOracle (encAlg : AsymmEncAlg ProbComp M PK SK C) (pk : PK) (b : Bool) :
    QueryImpl (M × M →ₒ C) ProbComp where
  toFun mm := encAlg.encrypt pk (if b then mm.1 else mm.2)

/-- The IND-CPA oracle implementation under public key `pk` and hidden bit `b`: uniform-sampling
queries are forwarded, and challenge queries are answered by `IND_CPA_challengeOracle`. -/
def IND_CPA_queryImpl (encAlg : AsymmEncAlg ProbComp M PK SK C) (pk : PK) (b : Bool) :
    QueryImpl encAlg.IND_CPA_oracleSpec ProbComp :=
  QueryImpl.id' unifSpec + encAlg.IND_CPA_challengeOracle pk b

@[simp] theorem IND_CPA_queryImpl_apply_inl (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (pk : PK) (b : Bool) (t : unifSpec.Domain) :
    encAlg.IND_CPA_queryImpl pk b (.inl t) = liftM (unifSpec.query t) := by
  simp [IND_CPA_queryImpl]

@[simp] theorem IND_CPA_queryImpl_apply_inr (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (pk : PK) (b : Bool) (mm : M × M) :
    encAlg.IND_CPA_queryImpl pk b (.inr mm) = encAlg.encrypt pk (if b then mm.1 else mm.2) :=
  rfl

/-- The IND-CPA oracle as a probabilistic responder with trivial state: a wrapper around the
memoryless handler `IND_CPA_queryImpl`. -/
@[reducible] noncomputable def IND_CPA_responder (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (pk : PK) (b : Bool) : ProbResponder encAlg.IND_CPA_oracleSpec :=
  .ofHandler (encAlg.IND_CPA_queryImpl pk b)

@[simp] theorem IND_CPA_responder_state (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (pk : PK) (b : Bool) : (encAlg.IND_CPA_responder pk b).State = PUnit := rfl

/-- Machine-level reading of the IND-CPA oracle execution: any machine implementing the program
adversary within fuel `k` runs exactly the program against `IND_CPA_queryImpl`, and the trivial
responder state is unchanged. -/
theorem runAgainst_IND_CPA_responder_eq (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (adversary : encAlg.IND_CPA_Adversary)
    (machine : OracleMachine encAlg.IND_CPA_oracleSpec PK Bool) {k : ℕ}
    (himp : machine.ImplementsWithin adversary k) (pk : PK) (b : Bool) :
    machine.runAgainst (encAlg.IND_CPA_responder pk b) k (PUnit.unit, machine.init pk) =
      (fun a => (some a, PUnit.unit)) <$>
        simulateQ (encAlg.IND_CPA_queryImpl pk b) (adversary pk) := by
  refine (OracleMachine.runAgainst_ofHandlerFamily (fun _ : PUnit => encAlg.IND_CPA_queryImpl pk b)
    machine k (machine.init pk) PUnit.unit).trans ?_
  change (fun ob => (ob, PUnit.unit)) <$>
      machine.runWithInput (encAlg.IND_CPA_queryImpl pk b).toHandler k pk = _
  rw [himp.simulateQ_run_eq, Functor.map_map]

/-- Oracle IND-CPA hidden-bit game: sample the hidden bit and a key pair, run the adversary
against `IND_CPA_queryImpl`, which encrypts afresh on every challenge query, and return whether
its guess equals the hidden bit. -/
def IND_CPA_Game {encAlg : AsymmEncAlg ProbComp M PK SK C}
    (adversary : encAlg.IND_CPA_Adversary) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let (pk, _sk) ← encAlg.keygen
  let b' ← simulateQ (encAlg.IND_CPA_queryImpl pk b) (adversary pk)
  return (b == b')

/-- Fixed-bit IND-CPA experiment: every challenge query encrypts the message selected by `b`, and
the adversary's final guess is returned directly. -/
def IND_CPA_LR_Experiment {encAlg : AsymmEncAlg ProbComp M PK SK C}
    (adversary : encAlg.IND_CPA_Adversary) (b : Bool) : ProbComp Bool := do
  let (pk, _sk) ← encAlg.keygen
  simulateQ (encAlg.IND_CPA_queryImpl pk b) (adversary pk)

/-- The multi-query IND-CPA advantage: the Boolean bias `|Pr[b' = b] - Pr[b' ≠ b]|` of
`IND_CPA_Game` (`Measure.boolBias`). This is `2 * |Pr[b' = b] - 1/2|`, twice the textbook
advantage. An adversary that always guesses wrong has advantage `1`. -/
noncomputable def IND_CPA_Advantage {encAlg : AsymmEncAlg ProbComp M PK SK C}
    (adversary : encAlg.IND_CPA_Adversary) : ℝ≥0∞ :=
  𝒟[IND_CPA_Game adversary].boolBias

end IND_CPA_Oracle

section MultiQueryHybrid

variable (encAlg : AsymmEncAlg ProbComp M PK SK C)

/-- The hybrid challenge oracle with threshold `leftUntil`. Its state counts the challenge
queries answered so far: the query answered when the counter reads `n` gets a fresh encryption of
its left message if `n < leftUntil` and of its right message otherwise, and the counter moves to
`n + 1`. -/
def IND_CPA_hybridChallengeOracle (pk : PK) (leftUntil : ℕ) :
    QueryImpl (M × M →ₒ C) (StateT ℕ ProbComp) where
  toFun mm := fun n =>
    (fun c => (c, n + 1)) <$> encAlg.encrypt pk (if n < leftUntil then mm.1 else mm.2)

@[simp] theorem IND_CPA_hybridChallengeOracle_run (pk : PK) (leftUntil : ℕ) (mm : M × M)
    (n : ℕ) :
    (encAlg.IND_CPA_hybridChallengeOracle pk leftUntil mm).run n =
      (fun c => (c, n + 1)) <$> encAlg.encrypt pk (if n < leftUntil then mm.1 else mm.2) :=
  rfl

/-- The hybrid oracle implementation with threshold `leftUntil`: uniform-sampling queries are
forwarded with the counter unchanged, and challenge queries are answered by
`IND_CPA_hybridChallengeOracle`. -/
def IND_CPA_hybridQueryImpl (pk : PK) (leftUntil : ℕ) :
    QueryImpl encAlg.IND_CPA_oracleSpec (StateT ℕ ProbComp) :=
  (QueryImpl.id' unifSpec).liftTarget (StateT ℕ ProbComp) +
    encAlg.IND_CPA_hybridChallengeOracle pk leftUntil

@[simp] theorem IND_CPA_hybridQueryImpl_run_inl (pk : PK) (leftUntil : ℕ)
    (t : unifSpec.Domain) (n : ℕ) :
    (encAlg.IND_CPA_hybridQueryImpl pk leftUntil (.inl t)).run n =
      (fun u => (u, n)) <$> (liftM (unifSpec.query t) : ProbComp (unifSpec.Range t)) := by
  simp [IND_CPA_hybridQueryImpl]

@[simp] theorem IND_CPA_hybridQueryImpl_run_inr (pk : PK) (leftUntil : ℕ) (mm : M × M)
    (n : ℕ) :
    (encAlg.IND_CPA_hybridQueryImpl pk leftUntil (.inr mm)).run n =
      (fun c => (c, n + 1)) <$> encAlg.encrypt pk (if n < leftUntil then mm.1 else mm.2) :=
  rfl

/-- The left-or-right hybrid experiment with threshold `leftUntil`: the first `leftUntil`
challenge queries encrypt the left message and all later ones encrypt the right message. -/
def IND_CPA_LR_hybrid {encAlg : AsymmEncAlg ProbComp M PK SK C}
    (adversary : encAlg.IND_CPA_Adversary) (leftUntil : ℕ) : ProbComp Bool := do
  let (pk, _sk) ← encAlg.keygen
  (simulateQ (encAlg.IND_CPA_hybridQueryImpl pk leftUntil) (adversary pk)).run' 0

/-- Running the hybrid oracle from a counter at or above its threshold is the all-right oracle:
no later challenge query falls below the threshold. -/
theorem IND_CPA_hybridQueryImpl_run'_eq_right (pk : PK) (leftUntil : ℕ) {α : Type}
    (oa : OracleComp encAlg.IND_CPA_oracleSpec α) (n : ℕ) (hn : leftUntil ≤ n) :
    (simulateQ (encAlg.IND_CPA_hybridQueryImpl pk leftUntil) oa).run' n =
      simulateQ (encAlg.IND_CPA_queryImpl pk false) oa := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => simp
  | query_bind t oa ih =>
      rw [StateT.run'_eq, run_simulateQ_query_bind, map_bind, simulateQ_query_bind]
      simp only [OracleQuery.input_query, OracleQuery.cont_query, liftM, monadLift_self, id_eq]
      rcases t with t | mm
      · simp only [IND_CPA_hybridQueryImpl_run_inl, bind_map_left, IND_CPA_queryImpl_apply_inl]
        exact bind_congr fun u => (StateT.run'_eq _ _).symm.trans (ih u n hn)
      · simp only [IND_CPA_hybridQueryImpl_run_inr, bind_map_left, IND_CPA_queryImpl_apply_inr,
          show ¬n < leftUntil by omega, ite_false, Bool.false_eq_true]
        exact bind_congr fun c => (StateT.run'_eq _ _).symm.trans (ih c (n + 1) (by omega))

/-- Running the hybrid oracle from counter `n` on a computation making at most `budget`
challenge queries, with `n + budget ≤ leftUntil`, is the all-left oracle: every challenge query
falls below the threshold. -/
theorem IND_CPA_hybridQueryImpl_run'_eq_left (pk : PK) (leftUntil : ℕ) {α : Type}
    (oa : OracleComp encAlg.IND_CPA_oracleSpec α) (budget : ℕ)
    (hbound : oa.IsQueryBoundP (· matches .inr _) budget) (n : ℕ)
    (hn : n + budget ≤ leftUntil) :
    (simulateQ (encAlg.IND_CPA_hybridQueryImpl pk leftUntil) oa).run' n =
      simulateQ (encAlg.IND_CPA_queryImpl pk true) oa := by
  induction oa using OracleComp.inductionOn generalizing budget n with
  | pure a => simp
  | query_bind t oa ih =>
      rw [isQueryBoundP_query_bind_iff] at hbound
      rw [StateT.run'_eq, run_simulateQ_query_bind, map_bind, simulateQ_query_bind]
      simp only [OracleQuery.input_query, OracleQuery.cont_query, liftM, monadLift_self, id_eq]
      rcases t with t | mm
      · simp only [IND_CPA_hybridQueryImpl_run_inl, bind_map_left, IND_CPA_queryImpl_apply_inl]
        exact bind_congr fun u => (StateT.run'_eq _ _).symm.trans
          (ih u budget (by simpa using hbound.2 u) n hn)
      · have hpos : 0 < budget := by simpa using hbound.1
        simp only [IND_CPA_hybridQueryImpl_run_inr, bind_map_left, IND_CPA_queryImpl_apply_inr,
          show n < leftUntil by omega, ite_true]
        exact bind_congr fun c => (StateT.run'_eq _ _).symm.trans
          (ih c (budget - 1) (by simpa using hbound.2 c) (n + 1) (by omega))

variable {encAlg}

/-- The `leftUntil = 0` LR-hybrid is the all-right endpoint game. -/
theorem IND_CPA_LR_hybrid_zero_evalDist_eq_right
    (adversary : encAlg.IND_CPA_Adversary) :
    𝒟[encAlg.IND_CPA_LR_hybrid adversary 0] =
      𝒟[encAlg.IND_CPA_LR_Experiment adversary false] := by
  unfold IND_CPA_LR_hybrid IND_CPA_LR_Experiment
  refine evalDist_bind_congr _ _ _ fun ⟨pk, _sk⟩ => ?_
  dsimp only
  rw [encAlg.IND_CPA_hybridQueryImpl_run'_eq_right pk 0 (adversary pk) 0 le_rfl]

/-- If an adversary makes at most `q` challenge queries, repeated pairs included, then hybrid `q`
has the same distribution as the experiment at `b = true`, which encrypts every left message. -/
theorem IND_CPA_LR_hybrid_q_evalDist_eq_left_of_MakesAtMostQueries
    (adversary : encAlg.IND_CPA_Adversary) (q : ℕ)
    (hq : adversary.MakesAtMostQueries q) :
    𝒟[encAlg.IND_CPA_LR_hybrid adversary q] =
      𝒟[encAlg.IND_CPA_LR_Experiment adversary true] := by
  unfold IND_CPA_LR_hybrid IND_CPA_LR_Experiment
  refine evalDist_bind_congr _ _ _ fun ⟨pk, _sk⟩ => ?_
  dsimp only
  rw [encAlg.IND_CPA_hybridQueryImpl_run'_eq_left pk q (adversary pk) q (hq pk) 0 (by omega)]

/-- The standard random-bit IND-CPA experiment is the uniform-bit branch over the all-left and
all-right endpoint games. -/
private lemma IND_CPA_Game_evalDist_eq_branch
    (adversary : encAlg.IND_CPA_Adversary) :
    𝒟[IND_CPA_Game (encAlg := encAlg) adversary] =
      𝒟[do
        let bit ← ($ᵗ Bool)
        let z ← if bit then encAlg.IND_CPA_LR_Experiment adversary true
                 else encAlg.IND_CPA_LR_Experiment adversary false
        pure (bit == z)] := by
  unfold IND_CPA_Game IND_CPA_LR_Experiment
  refine evalDist_bind_congr _ _ _ ?_
  rintro (_ | _) <;> simp

/-- The IND-CPA advantage is the distinguishing advantage between the all-left and all-right
endpoint games. -/
theorem IND_CPA_Advantage_eq_boolDist_LR (adversary : encAlg.IND_CPA_Adversary) :
    IND_CPA_Advantage (encAlg := encAlg) adversary =
      𝒟[encAlg.IND_CPA_LR_Experiment adversary true].boolDist
        𝒟[encAlg.IND_CPA_LR_Experiment adversary false] := by
  rw [IND_CPA_Advantage, IND_CPA_Game_evalDist_eq_branch, evalDist_boolBias_bind_uniformBool]

end MultiQueryHybrid

end AsymmEncAlg
