/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.HardnessAssumptions.TweakableHash.Collection
public import VCVio.OracleComp.SimSemantics.StateT.PreservesInv

/-!
# The final-validity monitor for the multi-target tweakable-hash games

The *source-final-validity* games of this directory present each security notion as its sources
do: they answer and record every challenge and collection query, and only the final winning
condition checks the three validity conditions. These are: at most `numTargets` targets, pairwise
distinct target tweaks, and no target tweak used in a collection query. This file provides the
state that those games share and the oracle that answers collection queries. The state records the
challenge history, the collection tweaks and a validity bit. The first query that breaks a
condition sets the bit to `false`, and no later query sets it back (the bit is *sticky*). Every
query is still answered and recorded. A game conjoins the bit into its winning condition, and the
invariant `TweakableHash.SourceFinalValidity.Invariant` makes the bit equal to the final predicate
`TweakableHash.SourceFinalValidity.Valid` on every reachable state.

The monitor is separate from `TweakableHash.collectionOracle`, which rejects an invalid query when
it arrives and so defines a different adaptive experiment.
`HardnessAssumptions/TweakableHash/ToFinalValidity.lean` relates the two presentations, one
conversion per game: each sends an adversary against a rejection-on-arrival game to an adversary
against the matching source-final-validity game with exactly the same advantage. A bound on the
source-final-validity advantage of every adversary therefore also bounds the rejection-on-arrival
advantage.

## Main definitions

* `TweakableHash.SourceFinalValidity.State`: the challenge history, the collection tweaks and the
  validity bit. `TweakableHash.SourceFinalValidity.State.initial` is the empty, valid state.
* `TweakableHash.SourceFinalValidity.Valid`: the final predicate, the three validity conditions.
* `TweakableHash.SourceFinalValidity.validBool`: the Boolean decision procedure for `Valid`.
* `TweakableHash.SourceFinalValidity.State.recordTarget`,
  `TweakableHash.SourceFinalValidity.State.recordCollection`: record a challenge query or a
  collection tweak, and clear the bit if the query breaks a condition.
* `TweakableHash.SourceFinalValidity.Invariant`: the bit equals `validBool` of the state.
* `TweakableHash.SourceFinalValidity.collectionSpec`,
  `TweakableHash.SourceFinalValidity.collectionOracle`: the collection oracle that answers every
  query with the member's hash and records its tweak.

## Main statements

* `TweakableHash.SourceFinalValidity.validBool_eq_true_iff`: `validBool` decides `Valid`.
* `TweakableHash.SourceFinalValidity.invariant_initial`,
  `TweakableHash.SourceFinalValidity.Invariant.recordTarget`,
  `TweakableHash.SourceFinalValidity.Invariant.recordCollection`: the invariant holds initially and
  after each recording step.
* `TweakableHash.SourceFinalValidity.Invariant.eq_decide`: under the invariant, the bit is
  `decide (Valid …)`.
* `TweakableHash.SourceFinalValidity.preservesInv_privateRandomness`,
  `TweakableHash.SourceFinalValidity.preservesInv_collectionOracle`: the private-randomness and
  collection parts of a game's oracles preserve the invariant.
-/

@[expose] public section

namespace TweakableHash.SourceFinalValidity

open OracleComp OracleSpec

variable {ι PkSeed Tweak Y Q : Type}

/-- The state shared by the challenge oracle and the collection oracle of a source-final-validity
game: both histories and the sticky validity bit. -/
structure State (Q Tweak : Type) where
  /-- Every target query, including queries issued after the game became invalid. -/
  challenges : List Q
  /-- Every collection tweak, including queries issued after the game became invalid. -/
  collectionTweaks : List Tweak
  /-- Sticky validity bit for the target cap and tweak-separation conditions. -/
  valid : Bool

/-- The initially valid empty source-final-validity state. -/
def State.initial : State Q Tweak := ⟨[], [], true⟩

/-- The final predicate: no more than `numTargets` targets, pairwise-distinct target tweaks, and no
target tweak used by the collection oracle. -/
def Valid (numTargets : ℕ) (tweakOf : Q → Tweak) (st : State Q Tweak) : Prop :=
  st.challenges.length ≤ numTargets ∧
    (st.challenges.map tweakOf).Nodup ∧
    (st.challenges.map tweakOf).Disjoint st.collectionTweaks

instance [DecidableEq Tweak] (numTargets : ℕ) (tweakOf : Q → Tweak) (st : State Q Tweak) :
    Decidable (Valid numTargets tweakOf st) :=
  decidable_of_iff
    (st.challenges.length ≤ numTargets ∧
      (st.challenges.map tweakOf).Nodup ∧
      ∀ a ∈ st.challenges.map tweakOf, ∀ b ∈ st.collectionTweaks, a ≠ b)
    (and_congr Iff.rfl (and_congr Iff.rfl List.disjoint_iff_ne.symm))

/-- Executable form of `Valid`. The disjointness conjunct is expanded elementwise so the decision
procedure is explicit. -/
def validBool [DecidableEq Tweak] (numTargets : ℕ) (tweakOf : Q → Tweak)
    (st : State Q Tweak) : Bool :=
  decide (st.challenges.length ≤ numTargets) &&
    decide (st.challenges.map tweakOf).Nodup &&
    decide (∀ a ∈ st.challenges.map tweakOf, ∀ b ∈ st.collectionTweaks, a ≠ b)

/-- The monitor invariant: the sticky bit is exactly the decision procedure for the final
predicate, rather than merely a one-way soundness flag. -/
def Invariant [DecidableEq Tweak] (numTargets : ℕ) (tweakOf : Q → Tweak)
    (st : State Q Tweak) : Prop :=
  st.valid = validBool numTargets tweakOf st

/-- Record a target query and poison the state if the target cap or tweak discipline is violated.
The query is always recorded; hashing and returning its answer is the caller's responsibility. -/
def State.recordTarget [DecidableEq Tweak] (numTargets : ℕ) (tweakOf : Q → Tweak)
    (st : State Q Tweak) (q : Q) : State Q Tweak where
  challenges := st.challenges ++ [q]
  collectionTweaks := st.collectionTweaks
  valid := st.valid && st.challenges.length < numTargets &&
    decide (TweakFresh tweakOf st.challenges st.collectionTweaks (tweakOf q))

/-- Record a collection tweak and poison the state if it was already reserved by a target query.
Repeated collection tweaks are valid and remain recorded. -/
def State.recordCollection [DecidableEq Tweak] (tweakOf : Q → Tweak)
    (st : State Q Tweak) (t : Tweak) : State Q Tweak where
  challenges := st.challenges
  collectionTweaks := st.collectionTweaks ++ [t]
  valid := st.valid && decide (¬TweakReserved tweakOf st.challenges t)

/-! ## Correspondence to the final predicate -/

section Correspondence

variable [DecidableEq Tweak]

/-- The executable check recognizes exactly the final predicate. -/
theorem validBool_eq_true_iff (numTargets : ℕ) (tweakOf : Q → Tweak) (st : State Q Tweak) :
    validBool numTargets tweakOf st = true ↔ Valid numTargets tweakOf st := by
  simp [validBool, Valid, List.disjoint_iff_ne]
  tauto

/-- The invariant has the literal `decide (Valid …)` form. -/
theorem Invariant.eq_decide (numTargets : ℕ) (tweakOf : Q → Tweak) (st : State Q Tweak)
    (hinv : Invariant numTargets tweakOf st) :
    st.valid = decide (Valid numTargets tweakOf st) := by
  rw [hinv]
  apply Bool.eq_iff_iff.mpr
  simp [validBool_eq_true_iff]

/-- The initial monitor satisfies the exact final predicate. -/
theorem invariant_initial (numTargets : ℕ) (tweakOf : Q → Tweak) :
    Invariant numTargets tweakOf (.initial : State Q Tweak) := by
  simp [Invariant, State.initial, validBool]

/-- Recording a target query preserves exact correspondence between the poison bit and the final
predicate. -/
theorem Invariant.recordTarget (numTargets : ℕ) (tweakOf : Q → Tweak) (st : State Q Tweak)
    (q : Q) (hinv : Invariant numTargets tweakOf st) :
    Invariant numTargets tweakOf (st.recordTarget numTargets tweakOf q) := by
  rcases st with ⟨challenges, collectionTweaks, valid⟩
  simp only [Invariant, State.recordTarget] at hinv ⊢
  rw [hinv]
  apply Bool.eq_iff_iff.mpr
  have hcore :
      ((((challenges.length ≤ numTargets ∧ (challenges.map tweakOf).Nodup) ∧
          ∀ a ∈ challenges, ∀ b ∈ collectionTweaks, tweakOf a ≠ b) ∧
          challenges.length < numTargets) ∧
        (∀ x ∈ challenges, tweakOf x ≠ tweakOf q) ∧
          tweakOf q ∉ collectionTweaks) ↔
        ((challenges.length < numTargets ∧ (challenges.map tweakOf).Nodup ∧
            ∀ x ∈ challenges, tweakOf x ≠ tweakOf q) ∧
          ∀ a : Tweak, (∃ x ∈ challenges, tweakOf x = a) ∨ a = tweakOf q →
            ∀ b ∈ collectionTweaks, a ≠ b) := by
    constructor
    · rintro ⟨⟨⟨⟨hlen, hnodup⟩, hdisjoint⟩, hlt⟩, hfresh, hnotColl⟩
      refine ⟨⟨hlt, hnodup, hfresh⟩, ?_⟩
      intro a ha b hb
      rcases ha with ⟨x, hx, rfl⟩ | rfl
      · exact hdisjoint x hx b hb
      · intro heq
        exact hnotColl (heq ▸ hb)
    · rintro ⟨⟨hlt, hnodup, hfresh⟩, hdisjoint⟩
      refine ⟨⟨⟨⟨Nat.le_of_lt hlt, hnodup⟩, ?_⟩, hlt⟩, hfresh, ?_⟩
      · intro x hx b hb
        exact hdisjoint (tweakOf x) (Or.inl ⟨x, hx, rfl⟩) b hb
      · intro hmem
        exact hdisjoint (tweakOf q) (Or.inr rfl) (tweakOf q) hmem rfl
  simpa [validBool, TweakFresh, TweakReserved, List.nodup_append] using hcore

/-- Recording a collection query preserves exact correspondence between the poison bit and the
final predicate. -/
theorem Invariant.recordCollection (numTargets : ℕ) (tweakOf : Q → Tweak) (st : State Q Tweak)
    (t : Tweak) (hinv : Invariant numTargets tweakOf st) :
    Invariant numTargets tweakOf (st.recordCollection tweakOf t) := by
  rcases st with ⟨challenges, collectionTweaks, valid⟩
  simp only [Invariant, State.recordCollection] at hinv ⊢
  rw [hinv]
  apply Bool.eq_iff_iff.mpr
  have hcore :
      (((challenges.length ≤ numTargets ∧ (challenges.map tweakOf).Nodup) ∧
          ∀ a ∈ challenges, ∀ b ∈ collectionTweaks, tweakOf a ≠ b) ∧
        ∀ x ∈ challenges, tweakOf x ≠ t) ↔
        ((challenges.length ≤ numTargets ∧ (challenges.map tweakOf).Nodup) ∧
          ∀ a ∈ challenges, ∀ b : Tweak, (b ∈ collectionTweaks ∨ b = t) →
            tweakOf a ≠ b) := by
    constructor
    · rintro ⟨⟨⟨hlen, hnodup⟩, hdisjoint⟩, hunreserved⟩
      refine ⟨⟨hlen, hnodup⟩, ?_⟩
      intro x hx b hb
      rcases hb with hb | rfl
      · exact hdisjoint x hx b hb
      · exact hunreserved x hx
    · rintro ⟨⟨hlen, hnodup⟩, hdisjoint⟩
      refine ⟨⟨⟨hlen, hnodup⟩, ?_⟩, ?_⟩
      · intro x hx b hb
        exact hdisjoint x hx b (Or.inl hb)
      · intro x hx
        exact hdisjoint x hx t (Or.inr rfl)
  simpa [validBool, TweakReserved] using hcore

end Correspondence

/-- Source-final-validity collection queries return a digest directly: invalid queries poison the
monitor but are never rejected. -/
abbrev collectionSpec (thColl : TweakableHashCollection ι PkSeed Tweak Y) :
    OracleSpec ((i : ι) × Tweak × thColl.Msg i) :=
  _ →ₒ Y

/-- The always-answering collection oracle for source-final-validity games. -/
@[simps]
def collectionOracle [DecidableEq Tweak] (tweakOf : Q → Tweak)
    (thColl : TweakableHashCollection ι PkSeed Tweak Y) (pk : PkSeed) :
    QueryImpl (collectionSpec thColl) (StateT (State Q Tweak) ProbComp) where
  toFun q := do
    let st ← get
    set (st.recordCollection tweakOf q.2.1)
    return thColl.eval q.1 pk q.2.1 q.2.2

/-- Every collection query returns its real digest and is appended to the history, even when the
incoming state is already poisoned. -/
theorem collectionOracle_run [DecidableEq Tweak] (tweakOf : Q → Tweak)
    (thColl : TweakableHashCollection ι PkSeed Tweak Y) (pk : PkSeed)
    (q : (i : ι) × Tweak × thColl.Msg i) (st : State Q Tweak) :
    (collectionOracle tweakOf thColl pk q).run st =
      pure (thColl.eval q.1 pk q.2.1 q.2.2, st.recordCollection tweakOf q.2.1) := by
  simp [collectionOracle_apply]

/-- At the empty collection (`ι := Empty`) the oracle's query type is uninhabited, so a game
instantiated there cannot issue a collection query at all. The game at the empty collection is
therefore exactly the stand-alone notion, not an approximation of it. -/
theorem isEmpty_domain_collectionSpec_empty :
    IsEmpty (collectionSpec (TweakableHashCollection.empty PkSeed Tweak Y)).Domain :=
  ⟨fun q => q.1.elim⟩

/-! ## Invariant preservation -/

/-- The private-randomness summand of a game's oracle implementation answers by lifting its query
into the state monad, so it never writes the monitor state and preserves every invariant. The state
belongs to the target and collection summands, which record through `State.recordTarget` and
`State.recordCollection`. -/
theorem preservesInv_privateRandomness {σ : Type} (Inv : σ → Prop) :
    QueryImpl.PreservesInv
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp)) Inv := fun t => by
  rw [QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply]
  exact StateT.preservesInv_monadLift _ Inv

/-- The collection summand records its query's tweak and writes nothing else, so it maintains the
monitor invariant at the collection-recording step. -/
theorem preservesInv_collectionOracle [DecidableEq Tweak] (numTargets : ℕ) (tweakOf : Q → Tweak)
    (thColl : TweakableHashCollection ι PkSeed Tweak Y) (pk : PkSeed) :
    QueryImpl.PreservesInv (collectionOracle tweakOf thColl pk) (Invariant numTargets tweakOf) :=
  fun q st hst z hz => by
    rw [collectionOracle_run, support_pure, Set.mem_singleton_iff] at hz
    exact hz ▸ hst.recordCollection numTargets tweakOf st q.2.1

/-! ## Semantic pins -/

variable [DecidableEq Tweak] (tweakOf : Q → Tweak)
  {st : State Q Tweak} {q : Q} {t : Tweak}

/-- Target queries are still recorded after violating the cap; the validity bit is poisoned. -/
theorem recordTarget_at_cap :
    (st.recordTarget 0 tweakOf q).challenges = st.challenges ++ [q] ∧
      (st.recordTarget 0 tweakOf q).valid = false := by
  simp [State.recordTarget]

/-- Repeating a collection tweak does not poison an otherwise valid state when no target reserved
it. This fails if collection tweaks are incorrectly required to be distinct. -/
theorem recordCollection_repeated_of_unreserved (hvalid : st.valid = true)
    (hunreserved : ¬TweakReserved tweakOf st.challenges t) :
    ((st.recordCollection tweakOf t).recordCollection tweakOf t).valid = true := by
  simp [State.recordCollection, hvalid, hunreserved]

end TweakableHash.SourceFinalValidity
