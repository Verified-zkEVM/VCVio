/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module
public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.OracleComp.Constructions.UniformFinMeasure
public import VCVio.OracleComp.EvalDist.AnswerMeasure
public import VCVio.OracleComp.QueryTracking.Birthday

/-!
# Collision-Resistant Hash Functions

This file defines collision resistance for a single hash function, for keyed hash families and
for a hash modelled as a random oracle, together with their experiments. A collision for
`f : X → Y` is a pair `x ≠ x'` with `f x = f x'`. A function is collision-resistant when every
adversary outputs a collision only with small probability. In a keyed hash family the
experiment samples a public key `k` and the adversary must find a collision for the function
under `k`. This is the form of practical constructions, and of Merkle-tree and FRI commitment
schemes where the hash key is a protocol parameter.

Every advantage in this file is a success probability: the probability that the adversary's
output is a collision.

## Main definitions

* `CollisionResistance.crExperiment f adversary`: run the adversary and return whether its pair
  `(x, x')` satisfies `x ≠ x'` and `f x = f x'`.
* `CollisionResistance.crAdvantage f adversary`: `Pr[crExperiment f adversary = true]`.
* `CollisionResistance.KeyedHashFamily K X Y`: a key sampler and a hash `K → X → Y`.
* `CollisionResistance.keyedCRExperiment H adversary`: sample a key `k`, run the adversary on
  `k` and return whether its pair is a collision for `H.hash k`.
* `CollisionResistance.keyedCRAdvantage H adversary`:
  `Pr[keyedCRExperiment H adversary = true]`.
* `CollisionResistance.ROMHashSpec X Y`: the random-oracle specification the adversary queries.
  It carries no answer distribution.
* `CollisionResistance.ROMHashSpec.cached X Y`: the same specification under another name. The
  uniform answer distribution is attached to this one.
* `CollisionResistance.ROMHashSpec.cachingOracle`: the handler that answers queries to
  `ROMHashSpec X Y` through `cachingOracle` on `ROMHashSpec.cached X Y`.
* `CollisionResistance.ROMCRAdversary X Y`, `CollisionResistance.BoundedROMCRAdversary X Y t`: an
  adversary in the random-oracle model, and one bundled with a bound of `t` total queries.
* `CollisionResistance.romCRExperiment A`: run the adversary with a caching random oracle, query
  the oracle on both of its candidates and return whether they are distinct with equal answers.
* `CollisionResistance.romCRAdvantage A`: the probability that `romCRExperiment A` returns `true`
  when every oracle answer is uniform on `Y`.

## Main statements

* `CollisionResistance.romCRAdvantage_le_birthday`: a `t`-query adversary has advantage at most
  `(t + 2) * (t + 1) / (2 * |Y|)`.

## See also

- `VCVio/CryptoFoundations/CommitmentScheme.lean`: binding for commitment schemes. Collision
  resistance of the underlying hash is the standard-model source of binding for hash-based
  commitments.
- `VCVio/OracleComp/QueryTracking/Collision.lean`: the predicate `CacheHasCollision` on query
  caches.
- `VCVio/OracleComp/QueryTracking/Birthday.lean`: the birthday bounds on the probability of a
  cache collision, in particular `prEvent_cacheCollision_le_birthday_total_tight`.
-/

@[expose] public section


open OracleComp OracleSpec ENNReal

namespace CollisionResistance

variable {X Y : Type}

/-! ## Unkeyed Collision Resistance -/

/-- A collision-resistance adversary outputs a candidate pair of inputs
that it hopes form a collision under the target hash function. -/
def CRAdversary (X : Type) := ProbComp (X × X)

/-- Collision-resistance experiment: the adversary proposes a pair `(x, x')`,
and the experiment returns `true` iff the two inputs are distinct and map to
the same image under `f`. -/
def crExperiment [DecidableEq X] [DecidableEq Y]
    (f : X → Y) (adversary : CRAdversary X) : ProbComp Bool := do
  let (x, x') ← adversary
  return decide (x ≠ x' ∧ f x = f x')

/-- Collision-resistance advantage: the probability that the adversary
produces a valid collision for `f`. -/
noncomputable def crAdvantage [DecidableEq X] [DecidableEq Y]
    (f : X → Y) (adversary : CRAdversary X) : ℝ≥0∞ :=
  𝒟[crExperiment f adversary] {true}

/-! ## Keyed Hash Function Families -/

variable {K : Type}

/-- A keyed hash family with key space `K`, domain `X`, and range `Y`.
The key-sampling algorithm is probabilistic; the hash itself is a
deterministic function of the key and input. -/
structure KeyedHashFamily (K X Y : Type) where
  /-- Sample a hash key. -/
  keygen : ProbComp K
  /-- Hash an input under a key. -/
  hash : K → X → Y

/-- A keyed CR adversary receives the public key and outputs a candidate
collision pair. -/
def KeyedCRAdversary (K X : Type) := K → ProbComp (X × X)

/-- Keyed collision-resistance experiment: sample a key, run the adversary on
the key, and return `true` iff the adversary's pair is a valid collision
under `H.hash k`. -/
def keyedCRExperiment [DecidableEq X] [DecidableEq Y]
    (H : KeyedHashFamily K X Y) (adversary : KeyedCRAdversary K X) :
    ProbComp Bool := do
  let k ← H.keygen
  let (x, x') ← adversary k
  return decide (x ≠ x' ∧ H.hash k x = H.hash k x')

/-- Keyed collision-resistance advantage: the probability of producing a
valid collision under the sampled key. -/
noncomputable def keyedCRAdvantage [DecidableEq X] [DecidableEq Y]
    (H : KeyedHashFamily K X Y) (adversary : KeyedCRAdversary K X) : ℝ≥0∞ :=
  𝒟[keyedCRExperiment H adversary] {true}

/-! ## Collision Resistance in the Random-Oracle Model

This section models the hash function as a random oracle. A ROM-CR adversary is an oracle
computation that outputs a candidate collision `(x, x')`. It is written against
`ROMHashSpec X Y`, which carries no answer distribution. The experiment translates it with
`simulateQ` into a computation on `ROMHashSpec.cached X Y`, which is definitionally equal but a
different constant, and to which the uniform answer distribution is attached. The handler is
`cachingOracle`: it answers an input that is not in the cache by querying
`ROMHashSpec.cached X Y` and storing the answer, and it answers a cached input from the cache.
After the adversary returns, the experiment queries the oracle on `x` and on `x'` with the same
cache. The adversary wins when `x ≠ x'` and the two answers are equal.

For a `t`-query adversary the advantage is at most the birthday term
`(t + 2) * (t + 1) / (2 * |Y|)`: with the two verification queries the experiment makes at most
`t + 2` queries.
-/

/-- The random-oracle spec with domain `X` and range `Y`, as seen by the
adversary. Each input `x : X` is a distinct oracle index returning a value in
`Y`. This spec carries no answer distribution: a ROM-CR adversary is only the
syntax of its queries, and the answer distribution is attached to
`ROMHashSpec.cached`, which is definitionally equal but a different constant. -/
@[reducible] def ROMHashSpec (X Y : Type) : OracleSpec X := fun _ => Y

/-- The spec that the experiment runs on after simulation. It is definitionally the same
`OracleSpec X` as `ROMHashSpec X Y` but a different constant, which marks where the uniform
answer distribution is attached. A computation on `ROMHashSpec X Y` becomes a computation on
this spec only through `simulateQ ROMHashSpec.cachingOracle`. -/
@[reducible] def ROMHashSpec.cached (X Y : Type) : OracleSpec X := fun _ => Y

/-- The caching random oracle for ROM-CR: a `QueryImpl` that answers queries to
`ROMHashSpec X Y` with the generic `cachingOracle` on `ROMHashSpec.cached X Y`. Its state is
the cache of answers given so far. Simulating with this handler is the only step that moves a
computation from `ROMHashSpec X Y` to `ROMHashSpec.cached X Y`. -/
@[inline, reducible]
def ROMHashSpec.cachingOracle {X Y : Type} [DecidableEq X] :
    QueryImpl (ROMHashSpec X Y)
      (StateT (QueryCache (ROMHashSpec.cached X Y))
        (OracleComp (ROMHashSpec.cached X Y))) :=
  OracleSpec.cachingOracle (spec := ROMHashSpec.cached X Y)

/-- Specialised `simulateQ_query` lemma for `ROMHashSpec.cachingOracle`: simulating a single
query to `ROMHashSpec X Y` is the generic `cachingOracle` query on `ROMHashSpec.cached X Y`.
The two specs are definitionally equal as `OracleSpec X`, and the proof is
`cachingOracle.simulateQ_query` on `ROMHashSpec.cached X Y`. -/
lemma ROMHashSpec.simulateQ_cachingOracle_query {X Y : Type} [DecidableEq X] (x : X) :
    simulateQ ROMHashSpec.cachingOracle (liftM ((ROMHashSpec X Y).query x)) =
      OracleSpec.cachingOracle (spec := ROMHashSpec.cached X Y) x :=
  cachingOracle.simulateQ_query x

/-- A ROM-CR adversary is an oracle computation outputting a candidate
collision pair under the random oracle. -/
@[reducible] def ROMCRAdversary (X Y : Type) : Type :=
  OracleComp (ROMHashSpec X Y) (X × X)

/-- A ROM-CR adversary bundled with a total query bound. -/
structure BoundedROMCRAdversary (X Y : Type) (t : ℕ) where
  /-- The adversary's oracle computation. -/
  run : ROMCRAdversary X Y
  /-- The adversary makes at most `t` total queries. -/
  queryBound : IsTotalQueryBound run t

/-- ROM collision-resistance experiment: run the adversary with
`ROMHashSpec.cachingOracle` from the empty cache, then query the random oracle on both candidate
inputs with the same cache. The result is `true` when the inputs are distinct and the two
answers are equal; the experiment also returns the final cache. A single `simulateQ` moves the
whole computation from `OracleComp (ROMHashSpec X Y)` to `OracleComp (ROMHashSpec.cached X Y)`. -/
def romCRExperiment [DecidableEq X] [DecidableEq Y]
    {t : ℕ} (A : BoundedROMCRAdversary X Y t) :
    OracleComp (ROMHashSpec.cached X Y)
      (Bool × QueryCache (ROMHashSpec.cached X Y)) :=
  (simulateQ ROMHashSpec.cachingOracle (do
    let (x, x') ← A.run
    let y ← (ROMHashSpec X Y).query x
    let y' ← (ROMHashSpec X Y).query x'
    return decide (x ≠ x' ∧ y = y'))).run ∅

/-- ROM collision-resistance advantage: the probability that `romCRExperiment A` returns `true`
when every random-oracle answer is uniform on `Y`. The definition gives `Y` the measurable
structure in which every subset is measurable, and attaches the uniform answer distribution
`UniformAnswerMeasure.ofFiniteNonempty` to `ROMHashSpec.cached X Y`. -/
noncomputable def romCRAdvantage [DecidableEq X] [DecidableEq Y]
    [Fintype Y] [Nonempty Y]
    {t : ℕ} (A : BoundedROMCRAdversary X Y t) : ℝ≥0∞ :=
  letI : MeasurableSpace Y := ⊤
  letI : UniformAnswerMeasure (ROMHashSpec.cached X Y) :=
    UniformAnswerMeasure.ofFiniteNonempty _
  Pr{let z ← romCRExperiment A}[z.1 = true]

/-- The oracle computation inside `romCRExperiment`, before `simulateQ`. It is a computation on
`ROMHashSpec X Y`; the move to `ROMHashSpec.cached X Y` happens at the step
`simulateQ ROMHashSpec.cachingOracle`. -/
private def romCRInner [DecidableEq X] [DecidableEq Y]
    {t : ℕ} (A : BoundedROMCRAdversary X Y t) :
    OracleComp (ROMHashSpec X Y) Bool := do
  let (x, x') ← A.run
  let y ← (ROMHashSpec X Y).query x
  let y' ← (ROMHashSpec X Y).query x'
  return decide (x ≠ x' ∧ y = y')

private lemma romCRExperiment_eq [DecidableEq X] [DecidableEq Y]
    {t : ℕ} (A : BoundedROMCRAdversary X Y t) :
    romCRExperiment A = (simulateQ ROMHashSpec.cachingOracle (romCRInner A)).run ∅ := rfl

/-- The total query bound on `romCRInner` is `t + 2`: `t` from the adversary
plus the two verification queries. -/
private lemma romCRInner_totalBound [DecidableEq X] [DecidableEq Y]
    {t : ℕ} (A : BoundedROMCRAdversary X Y t) :
    IsTotalQueryBound (romCRInner A) (t + 2) := by
  refine isTotalQueryBound_bind A.queryBound fun ⟨_x, _x'⟩ => ?_
  simp only [isTotalQueryBound_query_bind_iff]
  exact ⟨by lia, fun _y => ⟨Nat.one_pos, fun _ => isTotalQueryBound_pure _ _⟩⟩

/-- A win in the ROM-CR experiment implies a collision in the final cache:
the verification queries cache `x ↦ y` and `x' ↦ y'` with `x ≠ x'` and
`y = y'`, which is exactly `CacheHasCollision`. -/
private lemma romCRWin_implies_collision [DecidableEq X] [DecidableEq Y]
    {t : ℕ} (A : BoundedROMCRAdversary X Y t) :
  ∀ z ∈ support ((simulateQ ROMHashSpec.cachingOracle (romCRInner A)).run ∅),
      z.1 = true → CacheHasCollision z.2 := by
  intro z hz hwin
  unfold romCRInner at hz
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨⟨x, x'⟩, cache₁⟩, _hmem₁, hz⟩ := hz
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨y, cache₂⟩, hmem₂, hz⟩ := hz
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨y', cache₃⟩, hmem₃, hz⟩ := hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hz
  rw [hz] at hwin ⊢
  simp only [decide_eq_true_eq] at hwin
  obtain ⟨hne, hyy⟩ := hwin
  rw [ROMHashSpec.simulateQ_cachingOracle_query] at hmem₂ hmem₃
  exact ⟨x, x', y, y', hne,
    QueryImpl.withCaching_cache_le _ x' cache₂ (y', cache₃) hmem₃
      (cachingOracle_query_caches x cache₁ y cache₂ hmem₂),
    cachingOracle_query_caches x' cache₂ y' cache₃ hmem₃, heq_of_eq hyy⟩

/-- **ROM Collision Resistance birthday bound**: for any `t`-query ROM-CR
adversary `A` over a finite nonempty hash range `Y`, the advantage is at most
`(t + 2) * (t + 1) / (2 * |Y|)`. The two extra queries are the experiment's verification
queries, which share the adversary's cache. -/
theorem romCRAdvantage_le_birthday [DecidableEq X] [DecidableEq Y] [Fintype Y] [Inhabited X]
    [Nonempty Y] {t : ℕ} (A : BoundedROMCRAdversary X Y t) :
    romCRAdvantage A ≤ (((t + 2) * (t + 1) : ℕ) : ℝ≥0∞) / (2 * Fintype.card Y) := by
  let : MeasurableSpace Y := ⊤
  let : UniformAnswerMeasure (ROMHashSpec.cached X Y) := UniformAnswerMeasure.ofFiniteNonempty _
  change Pr{let z ← romCRExperiment A}[z.1 = true] ≤ _
  rw [romCRExperiment_eq]
  exact (prEvent_mono_of_support _ _ _ (romCRWin_implies_collision A)).trans <|
    prEvent_cacheCollision_le_birthday_total_tight (spec := ROMHashSpec.cached X Y)
      (romCRInner A) (t + 2) (romCRInner_totalBound A) fun _ => le_rfl

end CollisionResistance
