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

This file defines the multi-query IND-CPA game for a public-key encryption scheme in
`ProbComp`, with a left-or-right (LR) challenge oracle, and the hybrid games between its two
fixed-bit experiments. The challenger samples a uniform bit `b` and a key pair `(pk, sk)` and runs
the adversary on `pk`. The adversary may sample uniformly and may query the LR oracle on any number
of message pairs `(m₀, m₁)`. The oracle answers a fresh pair, one it has not seen before, by
encrypting `m₀` when `b = true` and `m₁` when `b = false`. It answers a repeated pair with the
ciphertext it returned before. The adversary outputs a guess `b'`, and the game returns `true`
when `b' = b`.

The advantage is the Boolean bias `|Pr[b' = b] - Pr[b' ≠ b]|` of the game. Because a `ProbComp`
computation cannot fail, it equals `2 * |Pr[b' = b] - 1/2|`, twice the textbook advantage. It is
also the distance between the experiments at `b = true` and `b = false`
(`AsymmEncAlg.IND_CPA_Advantage_eq_boolDist_LR`). The query bound
`AsymmEncAlg.IND_CPA_Adversary.MakesAtMostQueries q` counts every LR query, repeated pairs
included, on every execution path.

Hybrid `i` (`AsymmEncAlg.IND_CPA_LR_hybrid`) encrypts the left message for the first `i` fresh
pairs and the right message for later ones. Hybrid `0` has the distribution of the experiment at
`b = false`, and hybrid `q` that of the experiment at `b = true` for an adversary with at most `q`
LR queries. The file `AsymmEncAlg/INDCPA/GenericLift.lean` uses these hybrids to bound the
advantage by a sum of one-time advantages.

## Main definitions

* `AsymmEncAlg.IND_CPA_oracleSpec`: the adversary's oracles, uniform sampling and the LR oracle.
* `AsymmEncAlg.IND_CPA_Adversary`: a function from the public key to an oracle computation that
  returns the guess.
* `AsymmEncAlg.IND_CPA_Adversary.MakesAtMostQueries`: the bound on LR queries.
* `AsymmEncAlg.IND_CPA_queryImpl'`: the oracles at a fixed bit, with the LR answers cached.
* `AsymmEncAlg.IND_CPA_Game`, `AsymmEncAlg.IND_CPA_Advantage`: the hidden-bit game and its Boolean
  bias.
* `AsymmEncAlg.IND_CPA_LR_Experiment`: the experiment at a fixed bit, returning the guess.
* `AsymmEncAlg.IND_CPA_LR_hybrid`: the hybrid that encrypts the left message for the first
  `leftUntil` fresh pairs.
* `AsymmEncAlg.IND_CPA_swapLens`: the interface map that swaps the two messages of each LR query.

## Main statements

* `AsymmEncAlg.IND_CPA_Advantage_eq_boolDist_LR`: the advantage is the distance between the
  probabilities that the two fixed-bit experiments output `true`.
* `AsymmEncAlg.IND_CPA_LR_hybrid_zero_evalDist_eq_right`: hybrid `0` has the distribution of the
  experiment at `b = false`.
* `AsymmEncAlg.IND_CPA_LR_hybrid_q_evalDist_eq_left_of_MakesAtMostQueries`: for an adversary
  with at most `q` LR queries, hybrid `q` has the distribution of the experiment at `b = true`.
* `AsymmEncAlg.runAgainst_IND_CPA_swap`: running an adversary machine with swapped messages equals
  running it against a challenger that swaps the messages before answering.

## Implementation notes

The LR oracle keeps a cache from message pairs to ciphertexts. A repeated pair gets the same
ciphertext, where the textbook LR oracle would encrypt it again. The hybrid oracles also count the
fresh pairs: hybrid `i` encrypts the left message for the first `i` fresh pairs and the right
message for the rest. Each fresh pair is an LR query, which lets the bound `MakesAtMostQueries q`
on all LR queries also bound the number of fresh pairs by `q`.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal

universe u v w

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

/-- Running an IND-CPA adversary machine whose LR queries have their messages swapped, against a
challenger `R`, equals running the original machine against the challenger that swaps the
messages of each LR query before answering it. This is `OracleComp.OracleMachine.runAgainst_wrap`
for the lens `IND_CPA_swapLens`. -/
theorem runAgainst_IND_CPA_swap (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (machine : OracleMachine encAlg.IND_CPA_oracleSpec PK Bool)
    (R : ProbResponder encAlg.IND_CPA_oracleSpec) [R.IsExecutable]
    (k : ℕ) (r : R.State)
    (s : machine.State) :
    OracleMachine.runAgainst (machine.wrap encAlg.IND_CPA_swapLens) R k (r, s) =
      machine.runAgainst (R.pullback encAlg.IND_CPA_swapLens) k (r, s) :=
  OracleMachine.runAgainst_wrap encAlg.IND_CPA_swapLens machine R k r s

variable [DecidableEq M]

/-! ## Adversaries and the cached LR oracle -/

/-- A multi-query IND-CPA adversary: given the public key, an oracle computation that may sample
uniformly and query the LR oracle on any message pairs, and returns a guess of the hidden bit
(`true` for the left messages). -/
def IND_CPA_Adversary (encAlg : AsymmEncAlg ProbComp M PK SK C) :=
  PK → OracleComp encAlg.IND_CPA_oracleSpec Bool

/-- An IND-CPA adversary `MakesAtMostQueries q` when, for every public key, it makes at most `q`
queries to the challenge oracle on every execution path. Every query counts, repeated pairs
included. Uniform-sampling queries are unrestricted.

It is `OracleComp.IsQueryBoundP` with the predicate that selects the challenge-oracle queries. -/
def IND_CPA_Adversary.MakesAtMostQueries {encAlg : AsymmEncAlg ProbComp M PK SK C}
    (adversary : encAlg.IND_CPA_Adversary) (q : ℕ) : Prop :=
  ∀ pk, (adversary pk).IsQueryBoundP (· matches .inr _) q

/-- Cache state for the cached left/right oracle implementations. -/
abbrev IND_CPA_Cache (_encAlg : AsymmEncAlg ProbComp M PK SK C) :=
  (M × M →ₒ C).QueryCache

/-- The full IND-CPA oracle implementation built from a challenge-oracle implementation:
uniform-sampling queries are answered by lifting them into `StateT σ ProbComp`, and challenge
queries are answered by `challenge`. -/
def IND_CPA_queryImplFromChallenge
    (encAlg : AsymmEncAlg ProbComp M PK SK C)
    {σ : Type}
    (challenge : QueryImpl (M × M →ₒ C) (StateT σ ProbComp)) :
    QueryImpl encAlg.IND_CPA_oracleSpec (StateT σ ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + challenge

/-- The cached left/right challenge oracle under public key `pk`: a repeated message pair is
answered with its cached ciphertext, and a fresh pair `mm` is answered by encrypting the message
`select mm` and caching the result. -/
@[simps]
def IND_CPA_cachedChallengeOracle
    (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (pk : PK) (select : M × M → M) :
    QueryImpl (M × M →ₒ C) (StateT encAlg.IND_CPA_Cache ProbComp) where
  toFun mm := do
    let cache ← get
    match cache mm with
    | some c => return c
    | none =>
        let c ← encAlg.encrypt pk (select mm)
        set (cache.cacheQuery mm c)
        return c

/-- The oracles of the IND-CPA experiment at bit `b` under public key `pk`: uniform sampling is
answered by sampling, a repeated LR pair is answered from the cache, and a fresh pair `(m₀, m₁)` is
answered by encrypting `m₀` if `b = true` and `m₁` otherwise. -/
def IND_CPA_queryImpl' (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (pk : PK) (b : Bool) : QueryImpl encAlg.IND_CPA_oracleSpec
      (StateT encAlg.IND_CPA_Cache ProbComp) :=
  IND_CPA_queryImplFromChallenge encAlg
    (IND_CPA_cachedChallengeOracle encAlg pk
      (fun mm => if b then mm.1 else mm.2))

/-- The oracles `IND_CPA_queryImpl' pk b` as a `ProbResponder`, a challenger with the cache as its
state, for running `OracleMachine` adversaries. It is a wrapper of `IND_CPA_queryImpl'`, which is
the handler that `IND_CPA_Game` uses. -/
@[reducible] noncomputable def IND_CPA_responder (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (pk : PK) (b : Bool) : ProbResponder encAlg.IND_CPA_oracleSpec :=
  .ofQueryImpl (encAlg.IND_CPA_queryImpl' pk b)

@[simp] theorem IND_CPA_responder_state (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (pk : PK) (b : Bool) : (encAlg.IND_CPA_responder pk b).State = encAlg.IND_CPA_Cache := rfl

/-- A machine that implements the adversary within fuel `k`, run against `IND_CPA_responder pk b`
from cache `cache`, is the run of the adversary with `IND_CPA_queryImpl' pk b` from `cache`, with
the guess wrapped in `some`: the guess and the final cache agree. -/
theorem runAgainst_IND_CPA_responder_eq (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (adversary : encAlg.IND_CPA_Adversary)
    (machine : OracleMachine encAlg.IND_CPA_oracleSpec PK Bool) {k : ℕ}
    (himp : machine.ImplementsWithin adversary k) (pk : PK) (b : Bool)
    (cache : encAlg.IND_CPA_Cache) :
    machine.runAgainst (encAlg.IND_CPA_responder pk b) k (cache, machine.init pk) =
      (fun p => (some p.1, p.2)) <$>
        (simulateQ (encAlg.IND_CPA_queryImpl' pk b) (adversary pk)).run cache :=
  calc machine.runAgainst (encAlg.IND_CPA_responder pk b) k (cache, machine.init pk)
      = (machine.runWithInput (encAlg.IND_CPA_responder pk b).toQueryImpl.toHandler k pk).run
          cache :=
        rfl
    _ = (some <$> simulateQ (encAlg.IND_CPA_queryImpl' pk b) (adversary pk)).run cache := by
        rw [himp.simulateQ_run_eq (encAlg.IND_CPA_responder pk b).toQueryImpl pk]
        rfl
    _ = (fun p => (some p.1, p.2)) <$>
          (simulateQ (encAlg.IND_CPA_queryImpl' pk b) (adversary pk)).run cache :=
        StateT.run_map _ _ _

/-! ## The game and the fixed-bit experiments -/

/-- The multi-query IND-CPA game: sample a uniform bit `b` and a key pair, run the adversary on
the public key with the oracles `IND_CPA_queryImpl' pk b` from an empty cache, and return `true`
when its guess equals `b`. -/
def IND_CPA_Game {encAlg : AsymmEncAlg ProbComp M PK SK C}
    (adversary : encAlg.IND_CPA_Adversary) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let (pk, _sk) ← encAlg.keygen
  let b' ← (simulateQ (encAlg.IND_CPA_queryImpl' pk b) (adversary pk)).run' ∅
  return (b == b')

/-- The IND-CPA experiment at the fixed bit `b`: generate keys and run the adversary with the
oracles `IND_CPA_queryImpl' pk b`, which encrypt the left message of each fresh pair if `b = true`
and the right one otherwise. It returns the adversary's guess. -/
def IND_CPA_LR_Experiment {encAlg : AsymmEncAlg ProbComp M PK SK C}
    (adversary : encAlg.IND_CPA_Adversary) (b : Bool) : ProbComp Bool := do
  let (pk, _sk) ← encAlg.keygen
  (simulateQ (encAlg.IND_CPA_queryImpl' pk b) (adversary pk)).run' ∅

variable {encAlg' : AsymmEncAlg ProbComp M PK SK C}

/-- Cached IND-CPA state extended with a query counter. -/
abbrev IND_CPA_CountedState (_encAlg : AsymmEncAlg ProbComp M PK SK C) :=
  _encAlg.IND_CPA_Cache × ℕ

/-- The cached left/right challenge oracle with a counter of fresh queries. A repeated message
pair is answered from the cache. A fresh pair `mm`, met when the counter reads `n`, is answered by
encrypting `select n mm`; the ciphertext is cached and the counter incremented. -/
@[simps]
def IND_CPA_countedChallengeOracle
    (pk : PK) (select : ℕ → M × M → M) :
    QueryImpl (M × M →ₒ C)
      (StateT encAlg'.IND_CPA_CountedState ProbComp) where
  toFun mm := do
    let st ← get
    match st.1 mm with
    | some c => return c
    | none =>
        let c ← encAlg'.encrypt pk (select st.2 mm)
        let cache' := st.1.cacheQuery mm c
        set (cache', st.2 + 1)
        return c

private lemma IND_CPA_countedChallengeOracle_run_eq_of_select_eq
    (pk : PK) (select₁ select₂ : ℕ → M × M → M) (mm : M × M)
    (st : encAlg'.IND_CPA_CountedState)
    (h : select₁ st.2 mm = select₂ st.2 mm) :
    (IND_CPA_countedChallengeOracle (encAlg' := encAlg') pk select₁ mm).run st =
      (IND_CPA_countedChallengeOracle (encAlg' := encAlg') pk select₂ mm).run st := by
  simp [IND_CPA_countedChallengeOracle_apply, h]

/-- The real IND-CPA challenge oracle, but with an explicit counter that increments on cache
misses. -/
def IND_CPA_challengeOracle'_counted
    (pk : PK) (b : Bool) :
    QueryImpl (M × M →ₒ C)
      (StateT encAlg'.IND_CPA_CountedState ProbComp) :=
  IND_CPA_countedChallengeOracle (encAlg' := encAlg') pk
    (fun _ mm => if b then mm.1 else mm.2)

/-- The cached real IND-CPA query implementation, extended with an explicit query counter. -/
def IND_CPA_queryImpl'_counted
    (pk : PK) (b : Bool) : QueryImpl encAlg'.IND_CPA_oracleSpec
      (StateT encAlg'.IND_CPA_CountedState ProbComp) :=
  IND_CPA_queryImplFromChallenge encAlg'
    (IND_CPA_challengeOracle'_counted (encAlg' := encAlg') pk b)

/-- Counted left/right hybrid oracle: the first `leftUntil` fresh LR queries use the left
message and all later fresh queries use the right message. Repeated queries are answered from
the cache. -/
def IND_CPA_hybridChallengeOracleLR_counted
    (pk : PK) (leftUntil : ℕ) :
    QueryImpl (M × M →ₒ C)
      (StateT encAlg'.IND_CPA_CountedState ProbComp) :=
  IND_CPA_countedChallengeOracle (encAlg' := encAlg') pk
    (fun n mm => if n < leftUntil then mm.1 else mm.2)

/-- Full counted query implementation for the generic left-prefix/right-suffix hybrid family. -/
def IND_CPA_queryImpl_hybridLR_counted
    (pk : PK) (leftUntil : ℕ) : QueryImpl encAlg'.IND_CPA_oracleSpec
      (StateT encAlg'.IND_CPA_CountedState ProbComp) :=
  IND_CPA_queryImplFromChallenge encAlg'
    (IND_CPA_hybridChallengeOracleLR_counted (encAlg' := encAlg') pk leftUntil)

/-- The generic left/right hybrid family: the first `leftUntil` fresh LR queries use the left
branch, and all later fresh queries use the right branch. -/
def IND_CPA_LR_hybrid
    (adversary : encAlg'.IND_CPA_Adversary) (leftUntil : ℕ) : ProbComp Bool := do
  let (pk, _sk) ← encAlg'.keygen
  (simulateQ (encAlg'.IND_CPA_queryImpl_hybridLR_counted pk leftUntil) (adversary pk)).run'
    (∅, 0)

/-- One-step counter monotonicity for the counted real IND-CPA implementation. -/
lemma IND_CPA_queryImpl'_counted_counter_le_succ
    (pk : PK) (b : Bool)
    (t : encAlg'.IND_CPA_oracleSpec.Domain)
    (st : encAlg'.IND_CPA_CountedState)
    (p : encAlg'.IND_CPA_oracleSpec.Range t × encAlg'.IND_CPA_CountedState)
    (hp : p ∈ support ((encAlg'.IND_CPA_queryImpl'_counted pk b t).run st)) :
    p.2.2 ≤ st.2 + 1 := by
  cases t with
  | inl tu =>
      change unifSpec.Range tu × encAlg'.IND_CPA_CountedState at p
      simp only [IND_CPA_queryImpl'_counted, IND_CPA_queryImplFromChallenge,
        QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
        liftM, monadLift] at hp
      change p ∈ support ((StateT.lift _).run st) at hp
      rw [StateT.run_lift, mem_support_bind_iff] at hp
      simp only [mem_support_pure_iff] at hp
      obtain ⟨a, _, rfl⟩ := hp
      simp
  | inr mm =>
      change C × encAlg'.IND_CPA_CountedState at p
      change p ∈ support ((encAlg'.IND_CPA_challengeOracle'_counted pk b mm).run st) at hp
      revert hp
      rcases hcache : st.1 mm with _ | c <;> intro hp
      · simp only [IND_CPA_challengeOracle'_counted, IND_CPA_countedChallengeOracle_apply, hcache,
          StateT.run_bind, StateT.run_get, pure_bind] at hp
        rw [mem_support_bind_iff] at hp
        obtain ⟨c, _, hp⟩ := hp
        simp only [StateT.run_set, StateT.run_pure, pure_bind, mem_support_pure_iff] at hp
        subst p
        simp
      · simp_all [IND_CPA_challengeOracle'_counted, IND_CPA_countedChallengeOracle_apply]

private lemma IND_CPA_countedChallengeOracle_proj_eq_cached
    (pk : PK)
    (selectCount : ℕ → M × M → M)
    (select : M × M → M)
    (hselect : ∀ n mm, selectCount n mm = select mm)
    (mm : M × M) (st : encAlg'.IND_CPA_CountedState) :
    Prod.map id Prod.fst <$>
      (IND_CPA_countedChallengeOracle (encAlg' := encAlg') pk selectCount mm).run st =
      (IND_CPA_cachedChallengeOracle encAlg' pk select mm).run st.1 := by
  rcases hcache : st.1 mm with _ | c <;>
    simp [IND_CPA_countedChallengeOracle_apply, IND_CPA_cachedChallengeOracle_apply, hcache,
      hselect]

/-- Projecting away the counter from the counted real IND-CPA implementation recovers the
ordinary cached real implementation. -/
lemma IND_CPA_queryImpl'_counted_proj_eq_queryImpl'
    (pk : PK) (b : Bool) (t : encAlg'.IND_CPA_oracleSpec.Domain)
    (st : encAlg'.IND_CPA_CountedState) :
    Prod.map id Prod.fst <$> (encAlg'.IND_CPA_queryImpl'_counted pk b t).run st =
      ((encAlg'.IND_CPA_queryImpl' pk b) t).run st.1 := by
  cases t with
  | inl tu => simp [IND_CPA_queryImpl'_counted, IND_CPA_queryImpl', IND_CPA_queryImplFromChallenge]
  | inr mm =>
      exact IND_CPA_countedChallengeOracle_proj_eq_cached (encAlg' := encAlg') pk
        (fun _ mm => if b then mm.1 else mm.2) (fun mm => if b then mm.1 else mm.2)
        (fun _ _ => rfl) mm st

/-- The `leftUntil = 0` left/right hybrid is exactly the all-right endpoint game once the
counter is projected away. -/
lemma IND_CPA_queryImpl_hybridLR_counted_proj_eq_queryImpl'_false
    (pk : PK) (t : encAlg'.IND_CPA_oracleSpec.Domain) (st : encAlg'.IND_CPA_CountedState) :
    Prod.map id Prod.fst <$> (encAlg'.IND_CPA_queryImpl_hybridLR_counted pk 0 t).run st =
      ((encAlg'.IND_CPA_queryImpl' pk false) t).run st.1 := by
  cases t with
  | inl tu =>
      simp [IND_CPA_queryImpl_hybridLR_counted, IND_CPA_queryImpl', IND_CPA_queryImplFromChallenge]
  | inr mm =>
      exact IND_CPA_countedChallengeOracle_proj_eq_cached (encAlg' := encAlg') pk
        (fun n mm => if n < 0 then mm.1 else mm.2) (fun mm => mm.2)
        (fun _ _ => rfl) mm st

/-- The counted real IND-CPA implementation preserves the budget-indexed invariant
`st.2 + budget ≤ q`: after answering a query that the structural bound permits, the spent counter
plus the decremented budget still fits under `q`. This is the per-query preservation obligation
fed to `evalDistEq_simulateQ_run_of_impl_eq_queryBound`. -/
private lemma IND_CPA_queryImpl'_counted_run_invariant_le
    (pk : PK) (b : Bool) (q : ℕ) (t : encAlg'.IND_CPA_oracleSpec.Domain)
    (st : encAlg'.IND_CPA_CountedState) (budget : ℕ) (hInv : st.2 + budget ≤ q)
    (hcan : ¬ (Sum.isRight t = true) ∨ 0 < budget)
    (z : encAlg'.IND_CPA_oracleSpec.Range t × encAlg'.IND_CPA_CountedState)
    (hz : z ∈ support ((encAlg'.IND_CPA_queryImpl'_counted pk b t).run st)) :
    z.2.2 + (if Sum.isRight t = true then budget - 1 else budget) ≤ q := by
  cases t with
  | inl tu =>
      change unifSpec.Range tu × encAlg'.IND_CPA_CountedState at z
      simp only [IND_CPA_queryImpl'_counted, IND_CPA_queryImplFromChallenge,
        QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
        liftM, monadLift] at hz
      change z ∈ support ((StateT.lift _).run st) at hz
      rw [StateT.run_lift, mem_support_bind_iff] at hz
      simp only [mem_support_pure_iff] at hz
      obtain ⟨a, _, rfl⟩ := hz
      simpa using hInv
  | inr mm =>
      have hsucc :=
        encAlg'.IND_CPA_queryImpl'_counted_counter_le_succ pk b (Sum.inr mm) st z hz
      simp only [Sum.isRight, not_true, reduceIte, false_or] at hcan ⊢
      omega

/-- If a counted IND-CPA hybrid implementation agrees with the counted real implementation
through the first `q` fresh LR queries, then any adversary making at most `q` LR queries sees
the same output distribution as in the real IND-CPA game. -/
theorem IND_CPA_run'_evalDistEq_queryImpl'_of_bounded
    (implCounted : PK → Bool → ℕ →
      QueryImpl encAlg'.IND_CPA_oracleSpec (StateT encAlg'.IND_CPA_CountedState ProbComp))
    (hsame : ∀ (pk : PK) (b : Bool) (realUntil : ℕ)
      (t : encAlg'.IND_CPA_oracleSpec.Domain) (st : encAlg'.IND_CPA_CountedState),
      (match t with | .inl _ => True | .inr _ => st.2 < realUntil) →
      (encAlg'.IND_CPA_queryImpl'_counted pk b t).run st =
        (implCounted pk b realUntil t).run st)
    (pk : PK) (b : Bool) (q : ℕ)
    {α : Type} (comp : OracleComp encAlg'.IND_CPA_oracleSpec α)
    (budget : ℕ)
    (hbound : comp.IsQueryBoundP (· matches .inr _) budget)
    (cache : (M × M →ₒ C).QueryCache) (n : ℕ) (hn : n + budget ≤ q) :
    (simulateQ (implCounted pk b q) comp).run' (cache, n) =ᵈ
      (simulateQ (encAlg'.IND_CPA_queryImpl' pk b) comp).run' cache := by
  refine evalDistEq_iff_evalDist_eq.mpr ?_
  let : MeasurableSpace α := ⊤
  have hrun := OracleComp.ProgramLogic.Relational.evalDistEq_simulateQ_run_of_impl_eq_queryBound
        (impl₁ := implCounted pk b q) (impl₂ := encAlg'.IND_CPA_queryImpl'_counted pk b)
        (Inv := fun st budget => st.2 + budget ≤ q)
        (canQuery := fun t n => ¬ (Sum.isRight t = true) ∨ 0 < n)
        (cost := fun t n => if Sum.isRight t = true then n - 1 else n)
        (oa := comp) (budget := budget)
        (hbound := (OracleComp.isQueryBoundP_congr_pred (fun t => by cases t <;> simp)).mp hbound)
        (himpl_eq := fun t st budget hInv hcan => (hsame pk b q t st (by
          cases t with
          | inl _ => trivial
          | inr _ => simp only [Sum.isRight, not_true, false_or] at hcan; omega)).symm)
        (hpres₂ := IND_CPA_queryImpl'_counted_run_invariant_le pk b q)
        (s := (cache, n)) (hs := hn)
  have hcounted_run' :
      𝒟[(simulateQ (implCounted pk b q) comp).run' (cache, n)] =
      𝒟[(simulateQ (encAlg'.IND_CPA_queryImpl'_counted pk b) comp).run'
        (cache, n)] := by
    simp only [StateT.run'_eq]
    exact (hrun.map Prod.fst).evalDist_eq
  refine hcounted_run'.trans ?_
  simpa using congrArg (fun mx => 𝒟[mx]) (OracleComp.run'_simulateQ_eq_of_query_map_eq
      (impl₁ := encAlg'.IND_CPA_queryImpl'_counted pk b)
      (impl₂ := encAlg'.IND_CPA_queryImpl' pk b)
      (proj := Prod.fst)
      (hproj := encAlg'.IND_CPA_queryImpl'_counted_proj_eq_queryImpl' pk b)
      comp (cache, n))

/-- A counted IND-CPA hybrid game agrees with the real IND-CPA experiment whenever the hybrid
implementation matches the real counted implementation on all states that stay below the query
budget. -/
theorem IND_CPA_countedGame_eq_game_of_MakesAtMostQueries
    (implCounted : PK → Bool → ℕ →
      QueryImpl encAlg'.IND_CPA_oracleSpec (StateT encAlg'.IND_CPA_CountedState ProbComp))
    (hsame : ∀ (pk : PK) (b : Bool) (realUntil : ℕ)
      (t : encAlg'.IND_CPA_oracleSpec.Domain) (st : encAlg'.IND_CPA_CountedState),
      (match t with | .inl _ => True | .inr _ => st.2 < realUntil) →
      (encAlg'.IND_CPA_queryImpl'_counted pk b t).run st =
        (implCounted pk b realUntil t).run st)
    (adversary : encAlg'.IND_CPA_Adversary) (q : ℕ)
    (hq : adversary.MakesAtMostQueries q) :
    𝒟[do
      let b ← ($ᵗ Bool)
      let (pk, _sk) ← encAlg'.keygen
      let b' ← (simulateQ (implCounted pk b q) (adversary pk)).run' (∅, 0)
      pure (b == b')] =
    𝒟[IND_CPA_Game (encAlg := encAlg') adversary] := by
  unfold IND_CPA_Game
  refine evalDist_bind_congr _ _ _ fun b => evalDist_bind_congr _ _ _ fun ⟨pk, _sk⟩ => ?_
  exact ((IND_CPA_run'_evalDistEq_queryImpl'_of_bounded (encAlg' := encAlg')
      implCounted hsame pk b q (adversary pk) q (hq pk) ∅ 0 (by omega)).bind_left _).evalDist_eq

/-- The multi-query IND-CPA advantage: the Boolean bias `|Pr[b' = b] - Pr[b' ≠ b]|` of
`IND_CPA_Game` (`Measure.boolBias`). This is `2 * |Pr[b' = b] - 1/2|`, twice the textbook
advantage. An adversary that always guesses wrong has advantage `1`. -/
noncomputable def IND_CPA_Advantage {encAlg : AsymmEncAlg ProbComp M PK SK C}
    (adversary : encAlg.IND_CPA_Adversary) : ℝ≥0∞ :=
  𝒟[IND_CPA_Game adversary].boolBias

end IND_CPA_Oracle

section MultiQueryHybrid

variable [DecidableEq M]
variable {encAlg' : AsymmEncAlg ProbComp M PK SK C}

/-- The `leftUntil = 0` LR-hybrid is the all-right endpoint game. -/
theorem IND_CPA_LR_hybrid_zero_evalDist_eq_right
    (adversary : encAlg'.IND_CPA_Adversary) :
    𝒟[encAlg'.IND_CPA_LR_hybrid adversary 0] =
      𝒟[encAlg'.IND_CPA_LR_Experiment adversary false] := by
  unfold IND_CPA_LR_hybrid IND_CPA_LR_Experiment
  refine evalDist_bind_congr _ _ _ fun ⟨pk, _sk⟩ => ?_
  simpa using congrArg (fun mx => 𝒟[mx]) (OracleComp.run'_simulateQ_eq_of_query_map_eq
      (impl₁ := encAlg'.IND_CPA_queryImpl_hybridLR_counted pk 0)
      (impl₂ := encAlg'.IND_CPA_queryImpl' pk false)
      (proj := Prod.fst)
      (hproj := encAlg'.IND_CPA_queryImpl_hybridLR_counted_proj_eq_queryImpl'_false pk)
      (adversary pk) (∅, 0))

/-- If an adversary makes at most `q` LR queries, repeated pairs included, then hybrid `q` has the
same distribution as the experiment at `b = true`, which encrypts every left message. -/
theorem IND_CPA_LR_hybrid_q_evalDist_eq_left_of_MakesAtMostQueries
    (adversary : encAlg'.IND_CPA_Adversary) (q : ℕ)
    (hq : adversary.MakesAtMostQueries q) :
    𝒟[encAlg'.IND_CPA_LR_hybrid adversary q] =
      𝒟[encAlg'.IND_CPA_LR_Experiment adversary true] := by
  unfold IND_CPA_LR_hybrid IND_CPA_LR_Experiment
  refine evalDist_bind_congr _ _ _ fun ⟨pk, _sk⟩ => ?_
  refine EvalDistEq.evalDist_eq ?_
  exact IND_CPA_run'_evalDistEq_queryImpl'_of_bounded
    (encAlg' := encAlg')
    (implCounted := fun pk b realUntil =>
      if b then encAlg'.IND_CPA_queryImpl_hybridLR_counted pk realUntil
      else encAlg'.IND_CPA_queryImpl_hybridLR_counted pk 0)
    (hsame := by
      intro pk b realUntil t st hcond
      cases t with
      | inl _ =>
          cases b <;>
            simp [IND_CPA_queryImpl'_counted, IND_CPA_queryImpl_hybridLR_counted,
              IND_CPA_queryImplFromChallenge]
      | inr mm =>
          have hcond' : st.2 < realUntil := by simpa using hcond
          cases b <;>
            simp only [IND_CPA_queryImpl'_counted, IND_CPA_challengeOracle'_counted,
              IND_CPA_queryImpl_hybridLR_counted, IND_CPA_hybridChallengeOracleLR_counted,
              IND_CPA_queryImplFromChallenge, QueryImpl.add_apply_inr,
              Bool.false_eq_true, ite_true, ite_false] <;>
            exact IND_CPA_countedChallengeOracle_run_eq_of_select_eq pk _ _ mm st
              (by simp [hcond']))
    pk true q (adversary pk) q (hq pk) ∅ 0 (by omega)

/-- The standard random-bit IND-CPA experiment is the uniform-bit branch over the all-left and
all-right endpoint games. -/
private lemma IND_CPA_Game_evalDist_eq_branch
    (adversary : encAlg'.IND_CPA_Adversary) :
    𝒟[IND_CPA_Game (encAlg := encAlg') adversary] =
      𝒟[do
        let bit ← ($ᵗ Bool)
        let z ← if bit then encAlg'.IND_CPA_LR_Experiment adversary true
                 else encAlg'.IND_CPA_LR_Experiment adversary false
        pure (bit == z)] := by
  unfold IND_CPA_Game IND_CPA_LR_Experiment
  refine evalDist_bind_congr _ _ _ ?_
  rintro (_ | _) <;> simp

/-- The IND-CPA advantage is the distinguishing advantage between the all-left and all-right
endpoint games. -/
theorem IND_CPA_Advantage_eq_boolDist_LR (adversary : encAlg'.IND_CPA_Adversary) :
    IND_CPA_Advantage (encAlg := encAlg') adversary =
      𝒟[encAlg'.IND_CPA_LR_Experiment adversary true].boolDist
        𝒟[encAlg'.IND_CPA_LR_Experiment adversary false] := by
  rw [IND_CPA_Advantage, IND_CPA_Game_evalDist_eq_branch, evalDist_boolBias_bind_uniformBool]

/-- When the counter is above both thresholds, two hybrid LR counted oracles agree pointwise. -/
lemma IND_CPA_hybridLR_counted_run_eq_of_le
    (pk : PK) (k : ℕ)
    (t : encAlg'.IND_CPA_oracleSpec.Domain)
    (st : encAlg'.IND_CPA_CountedState)
    (hst : k + 1 ≤ st.2) :
    (encAlg'.IND_CPA_queryImpl_hybridLR_counted pk k t).run st =
      (encAlg'.IND_CPA_queryImpl_hybridLR_counted pk (k + 1) t).run st := by
  cases t with
  | inl tu => rfl
  | inr mm =>
    exact IND_CPA_countedChallengeOracle_run_eq_of_select_eq pk
      (fun n mm => if n < k then mm.1 else mm.2)
      (fun n mm => if n < k + 1 then mm.1 else mm.2) mm st
      (by simp [show ¬(st.2 < k) from by omega, show ¬(st.2 < k + 1) from by omega])

/-- Counter monotonicity for the hybrid LR counted oracle: the counter never decreases. -/
lemma IND_CPA_hybridLR_counted_counter_le
    (pk : PK) (k : ℕ)
    (t : encAlg'.IND_CPA_oracleSpec.Domain)
    (st : encAlg'.IND_CPA_CountedState)
    (p : encAlg'.IND_CPA_oracleSpec.Range t × encAlg'.IND_CPA_CountedState)
    (hp : p ∈ support ((encAlg'.IND_CPA_queryImpl_hybridLR_counted pk k t).run st)) :
    st.2 ≤ p.2.2 := by
  cases t with
  | inl tu =>
    change unifSpec.Range tu × encAlg'.IND_CPA_CountedState at p
    simp only [IND_CPA_queryImpl_hybridLR_counted, IND_CPA_queryImplFromChallenge,
      QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
      liftM, monadLift] at hp
    change p ∈ support ((StateT.lift _).run st) at hp
    rw [StateT.run_lift, mem_support_bind_iff] at hp
    simp only [mem_support_pure_iff] at hp
    obtain ⟨a, _, rfl⟩ := hp
    simp
  | inr mm =>
    change C × encAlg'.IND_CPA_CountedState at p
    change p ∈ support
      ((IND_CPA_hybridChallengeOracleLR_counted (encAlg' := encAlg') pk k mm).run st) at hp
    revert hp
    simp only [IND_CPA_hybridChallengeOracleLR_counted, IND_CPA_countedChallengeOracle_apply]
    rcases hcache : st.1 mm with _ | c <;> intro hp <;> simp_all
    obtain ⟨x, _, hp⟩ := hp
    subst p
    simp

/-- Behavior of the hybrid challenge oracle on a cache miss. -/
lemma IND_CPA_hybridChallengeOracleLR_counted_run_none
    (pk : PK) (k : ℕ) (mm : M × M)
    (st : encAlg'.IND_CPA_CountedState)
    (hcache : st.1 mm = none) :
    (encAlg'.IND_CPA_hybridChallengeOracleLR_counted pk k mm).run st =
      (do
        let c ← encAlg'.encrypt pk (if st.2 < k then mm.1 else mm.2)
        pure (c, (st.1.cacheQuery mm c, st.2 + 1))) := by
  simp [IND_CPA_hybridChallengeOracleLR_counted, IND_CPA_countedChallengeOracle_apply, hcache]

/-- Behavior of the hybrid challenge oracle on a cache hit. -/
lemma IND_CPA_hybridChallengeOracleLR_counted_run_some
    (pk : PK) (k : ℕ) (mm : M × M) (c : C)
    (st : encAlg'.IND_CPA_CountedState)
    (hcache : st.1 mm = some c) :
    (encAlg'.IND_CPA_hybridChallengeOracleLR_counted pk k mm).run st =
      pure (c, st) := by
  simp [IND_CPA_hybridChallengeOracleLR_counted, IND_CPA_countedChallengeOracle_apply, hcache]

end MultiQueryHybrid

end AsymmEncAlg
