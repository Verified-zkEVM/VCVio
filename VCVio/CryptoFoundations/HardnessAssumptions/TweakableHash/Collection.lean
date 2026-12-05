/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import VCVio.CryptoFoundations.TweakableHash

/-!
# The collection oracle for the single-function, distinct-tweak, multi-target games

This file defines the collection oracle of the single-function, distinct-tweak, multi-target
(SM-DT) games for tweakable hashes, and the tweak rules those games enforce. A reduction that
attacks one member of a tweakable-hash family must still evaluate other members of the family to
simulate the rest of the scheme: SLH-DSA's `F`, `H` and `T_ℓ` share one public seed and one
address space. Because the games withhold the seed while the adversary selects targets, the
reduction can evaluate those members only through an oracle. The collection oracle is that oracle:
it answers a query `(i, t, m)` with member `i` of the collection evaluated at the game's seed, tweak
`t` and message `m`.

Each game takes the collection as a parameter, and instantiating the game fixes which members the
oracle covers. `TweakableHashCollection.cons` puts the attacked member in the collection. This
oracle then also evaluates the attacked member at tweaks that are not targets.
That is the case `Th_m ∈ Th_λ` of HK22, and a reduction against SLH-DSA needs it, since only a few
of the addresses at which `F` runs are targets. The stand-alone notion is the game at the empty
collection `TweakableHashCollection.empty`, where the query type of this oracle is uninhabited
(`TweakableHash.isEmpty_domain_collectionSpec_empty`). Each game's `standalone` constructor builds
that instance.

The *tweak discipline* is the rule that target tweaks are distinct from each other and from every
tweak submitted to the collection oracle. The games in this directory whose file names lack the
`FinalValidity` suffix enforce it when a query arrives ("rejection on arrival"): the collection
oracle rejects a tweak that already occurs in the challenge history, and each game's challenge
oracle rejects a tweak that already occurs in its own history or in the collection oracle's. This
follows the presentation of DKKW25 and extends it to the collection oracle. BDHMS24 instead record
every query and check their predicate `VQS_t` only in the final winning condition. That is a
different adaptive experiment, not another way of writing this one. The files with the
`FinalValidity` suffix define it on top of the monitor `TweakableHash.SourceFinalValidity.State`.
Neither presentation accepts the other's adversaries directly, because their adversary types
differ. `HardnessAssumptions/TweakableHash/ToFinalValidity.lean` gives, for each game, an
explicit conversion from an adversary against the rejection-on-arrival game to one against the
matching final-validity game with exactly the same advantage.
`TweakableHash.SM_DT_TCR_advantage_toSourceFinalValidity` is the SM-DT-TCR case.

## Main definitions

* `TweakableHash.TweakReserved tweakOf qsChal t`: the tweak `t` already occurs in the challenge
  history `qsChal`, read through `tweakOf`.
* `TweakableHash.TweakFresh tweakOf qsChal twsColl t`: `t` occurs neither in the challenge history
  nor in the list `twsColl` of collection tweaks. A challenge oracle accepts only such tweaks.
* `TweakableHash.collectionSpec thColl`: the collection oracle's interface. A query names a
  member, a tweak and a message of that member's type, and the answer is an `Option Y`.
* `TweakableHash.collectionOracle tweakOf thColl pk`: the collection oracle at the public seed
  `pk`. It answers `none` on a reserved tweak and otherwise evaluates the member and records the
  tweak.

## Main statements

* `TweakableHash.isEmpty_domain_collectionSpec_empty`: at the empty collection the collection
  oracle has no queries.
* `TweakableHash.collectionOracle_run_of_fresh`: a query at an unreserved tweak is answered with the
  member's hash, and its tweak is appended to the collection tweaks.
* `TweakableHash.collectionOracle_run_of_challenge_clash`: a query at a reserved tweak is rejected
  and leaves the state unchanged.
* `TweakableHash.collectionOracle_run_of_repeated_tweak`: the collection oracle accepts a repeated
  collection tweak.

## Implementation notes

Module names in this directory name the property, not its stand-alone or collection instance.
Because the collection instance contains the stand-alone one, there is no separate collection
module and no `C` suffix, unlike the EasyCrypt development these games are transcribed from. Where a
property has both presentations, the `FinalValidity` suffix marks the one built on the monitor of
`HardnessAssumptions/TweakableHash/FinalValidity.lean`, and the unsuffixed name is the
rejection-on-arrival game.

## References

* [HK22] Hülsing and Kudinov, *Recovering the Tight Security Proof of SPHINCS+*,
  [ePrint 2022/346](https://eprint.iacr.org/2022/346), Def. 7 and Thm. 3.
* [BDHMS24] Barbosa, Dupressoir, Hülsing, Meijers and Strub, *A Tight Security Proof for SPHINCS+,
  Formally Verified*, [ePrint 2024/910](https://eprint.iacr.org/2024/910), Fig. 5 and Fig. 7.
* [DKKW25] Drake, Khovratovich, Kudinov and Wagner, *Hash-Based Multi-Signatures for Post-Quantum
  Ethereum*, [ePrint 2025/055](https://eprint.iacr.org/2025/055), §3.1, for the
  rejection-on-arrival presentation.
-/

@[expose] public section

namespace TweakableHash

open OracleComp OracleSpec

variable {ι PkSeed Tweak Y Q : Type}

/-! ## The tweak discipline

Both oracles test a queried tweak against the two histories, and the predicates below are that test.
`Q` is the type of one recorded challenge query and `tweakOf` reads its tweak. So neither predicate,
nor `collectionOracle`, which uses the first of them, fixes the rest of a query's shape. SM-TCR
records `Tweak × M` and SM-PRE records `Tweak × M'`, both at `tweakOf := Prod.fst`; a game whose
history is tweaks alone takes `Q := Tweak` and `tweakOf := id`. -/

/-- The tweak `t` is reserved by the challenge oracle: it already occurs in the challenge history.
This is what `collectionOracle` rejects on. -/
def TweakReserved (tweakOf : Q → Tweak) (qsChal : List Q) (t : Tweak) : Prop :=
  ∃ e ∈ qsChal, tweakOf e = t

instance [DecidableEq Tweak] (tweakOf : Q → Tweak) (qsChal : List Q) (t : Tweak) :
    Decidable (TweakReserved tweakOf qsChal t) :=
  inferInstanceAs (Decidable (∃ e ∈ qsChal, tweakOf e = t))

/-- `t` is fresh for both histories: it does not occur in the challenge history, and no collection
query has used it. Each game's challenge oracle requires this of a query, in addition to its target
cap. -/
def TweakFresh (tweakOf : Q → Tweak) (qsChal : List Q) (twsColl : List Tweak) (t : Tweak) : Prop :=
  ¬ TweakReserved tweakOf qsChal t ∧ t ∉ twsColl

instance [DecidableEq Tweak] (tweakOf : Q → Tweak) (qsChal : List Q) (twsColl : List Tweak)
    (t : Tweak) : Decidable (TweakFresh tweakOf qsChal twsColl t) :=
  inferInstanceAs (Decidable (¬ TweakReserved tweakOf qsChal t ∧ t ∉ twsColl))

/-- Freshness in the challenge history, in the elementwise form a caller holding a history of known
entries will have. -/
theorem not_tweakReserved_iff (tweakOf : Q → Tweak) (qsChal : List Q) (t : Tweak) :
    ¬ TweakReserved tweakOf qsChal t ↔ ∀ e ∈ qsChal, tweakOf e ≠ t := by
  simp [TweakReserved]

/-! ## The oracle -/

/-- The collection oracle's signature: a query names a member `i`, a tweak, and a message of *that
member's* type, and the response is `Option Y`, with `none` the rejection of a tweak reserved by the
challenge oracle. -/
abbrev collectionSpec (thColl : TweakableHashCollection ι PkSeed Tweak Y) :
    OracleSpec ((i : ι) × Tweak × thColl.Msg i) :=
  _ →ₒ Option Y

/-- The collection oracle at a public seed, over the two-part game state
`(challenge history, collection tweaks)`.

A query is rejected with `none` exactly when its tweak is reserved by the challenge oracle; the
state is then untouched. Otherwise the answer is the queried member evaluated at the game's seed,
and the tweak is appended to the collection tweak list. Repeated collection tweaks are accepted.

The challenge history is a list of `Q`, read only through `tweakOf`. A game records whatever its
winning condition needs (`Tweak × M` for SM-TCR, `Tweak × M'` for SM-PRE, `Tweak` alone for a game
that needs nothing else), and this oracle is the same for every choice. -/
@[simps]
def collectionOracle [DecidableEq Tweak] (tweakOf : Q → Tweak)
    (thColl : TweakableHashCollection ι PkSeed Tweak Y) (pk : PkSeed) :
    QueryImpl (collectionSpec thColl) (StateT (List Q × List Tweak) ProbComp) where
  toFun q := do
    let (qsChal, twsColl) ← get
    if TweakReserved tweakOf qsChal q.2.1 then
      return none
    else
      set (qsChal, twsColl ++ [q.2.1])
      return some (thColl.eval q.1 pk q.2.1 q.2.2)

/-- At the empty collection (`ι := Empty`) the oracle's query type is uninhabited, so a game
instantiated there cannot issue a collection query at all. The game at the empty collection is
therefore exactly the stand-alone notion, not an approximation of it. -/
theorem isEmpty_domain_collectionSpec_empty :
    IsEmpty (collectionSpec (TweakableHashCollection.empty PkSeed Tweak Y)).Domain :=
  ⟨fun q => q.1.elim⟩

/-! ## Basic properties and conventions -/

variable [DecidableEq Tweak] (tweakOf : Q → Tweak)
  {thColl : TweakableHashCollection ι PkSeed Tweak Y} {pk : PkSeed} {qsChal : List Q}
  {twsColl : List Tweak}

/-- A collection query whose tweak the challenge oracle has not reserved is answered with that
member's hash, and its tweak is appended to the end of the collection tweak list. -/
theorem collectionOracle_run_of_fresh (q : ((i : ι) × Tweak × thColl.Msg i))
    (hnew : ¬ TweakReserved tweakOf qsChal q.2.1) :
    (collectionOracle tweakOf thColl pk q).run (qsChal, twsColl) =
      pure (some (thColl.eval q.1 pk q.2.1 q.2.2), (qsChal, twsColl ++ [q.2.1])) := by
  simp [collectionOracle_apply, hnew]

/-- A collection query at a tweak the challenge oracle has already issued is rejected, and the state
is unchanged. This is one half of the disjointness of the two tweak sets; the other half is each
game's challenge oracle rejecting a tweak already in the collection list. -/
theorem collectionOracle_run_of_challenge_clash (q : ((i : ι) × Tweak × thColl.Msg i))
    (hres : TweakReserved tweakOf qsChal q.2.1) :
    (collectionOracle tweakOf thColl pk q).run (qsChal, twsColl) =
      pure (none, (qsChal, twsColl)) := by
  simp [collectionOracle_apply, hres]

/-- Repeating a collection tweak is **accepted**: querying the same tweak twice in a row is answered
both times, and both occurrences are appended. The tweak discipline requires collection tweaks to be
disjoint from the target tweaks, not distinct from each other, and a reduction may evaluate one
address more than once.

The statement uses two consecutive queries because a one-query statement follows from
`collectionOracle_run_of_fresh` and would stay true even if the oracle also required collection
tweaks to be distinct. The two-query statement would then be false. It also fixes the order in
which the tweaks are appended. -/
theorem collectionOracle_run_of_repeated_tweak (q : ((i : ι) × Tweak × thColl.Msg i))
    (hnew : ¬ TweakReserved tweakOf qsChal q.2.1) :
    ((collectionOracle tweakOf thColl pk q).run (qsChal, twsColl) >>= fun r =>
        (collectionOracle tweakOf thColl pk q).run r.2) =
      pure (some (thColl.eval q.1 pk q.2.1 q.2.2), (qsChal, twsColl ++ [q.2.1, q.2.1])) := by
  simp [collectionOracle_apply, hnew]

end TweakableHash
