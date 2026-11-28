/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

/-!
# Coordinate-wise special soundness

A challenge is a vector `x : ι → S`, and two challenges are *coordinate-`j` neighbours* when they
differ in coordinate `j` and agree everywhere else (`Function.DiffersOnlyAt`). A finite set of
challenges is *coordinate-wise `k`-special sound* (`IsCoordSpecialSound`) when it contains a
central vector having `k - 1` neighbours in **every** coordinate, and has exactly the
`ℓ * (k - 1) + 1` members the paper's `SS(S, ℓ, k)` prescribes.

`coordFamily` builds such a set from a centre and a family of per-coordinate replacement values,
which is the output shape targeted by coordinate-wise rewinding. `card_coordFamily` records its
exact size `Fintype.card ι * (k - 1) + 1`, and `isCoordSpecialSound_iff_of_unique` records
that a single coordinate recovers ordinary `k`-special soundness.

The neighbour relation and the column counts take an alphabet per coordinate: a challenge is
`c : (i : ι) → S i`, and each coordinate `j` has its own threshold `k j`. A *block star*
(`IsBlockSpecialSound`) is a centre with `k j - 1` neighbours at every `j`, and `neighbourFamily`
builds one from a centre and per-coordinate neighbour sets. The one-alphabet predicates are its
constant case: `HasCoordNeighbours k` is `HasBlockNeighbours (fun _ => k)`, and the bridges
`isCoordSpecialSound_iff_isBlockSpecialSound` and `coordFamily_eq_neighbourFamily` say so for the
other two.

## Main definitions

* `Function.DiffersOnlyAt j x y` — `x` and `y` differ in coordinate `j` and only there.
* `Function.instDecidableDiffersOnlyAt` — decides this relation over finitely many coordinates.
* `CoordinateWise.HasCoordNeighbours k X` — `X` has a centre with `k - 1` neighbours in every
  coordinate.
* `CoordinateWise.IsCoordSpecialSound k X` — that, plus the cardinality: `X ∈ SS(S, ℓ, k)`.
* `CoordinateWise.IsCoordSpecialSoundTranscripts verify k T` — transcripts a verifier accepts,
  whose challenges form such a set.
* `CoordinateWise.coordFamily e A` — the challenge set with centre `e` whose coordinate-`j`
  neighbours replace `e j` by each value of `A j`.
* `CoordinateWise.HasBlockNeighbours k X`, `CoordinateWise.IsBlockSpecialSound k X` — the same
  with an alphabet `S j` and a threshold `k j` per coordinate.
* `CoordinateWise.neighbourFamily e N` — the block star with centre `e` and neighbours `N j`.
* `CoordinateWise.columnCount accept j c` — how many values of coordinate `j` keep `c` accepting.

`HasCoordNeighbours` unfolds to a nested existential, so both predicates carry accessors — `centre`,
`neighbours j`, and `exists_pair` — that hand back the structure without unfolding. `exists_pair`
is the one a consumer wants: at `2 ≤ k` it produces, in any prescribed coordinate, two accepting
transcripts whose challenges differ there and nowhere else. That pair is what a reduction turning
two openings of a commitment into a hardness witness takes as input, and it is why the verifier
enters `IsCoordSpecialSoundTranscripts` as a bare `(ι → S) → Resp → Bool` rather than as part of a
protocol structure.

## Main results

Together these are the combinatorial ingredients used in Lemma 7.1 of
Fenzi–Moghaddas–Nguyen. In the pre-sampled-table model, success means that `c` accepts and every
column of `c` holds at least `k` accepting values. The operational resampling loop and its running
time are outside this file.

* `CoordinateWise.sub_div_le_div_card_filter` — the table success condition holds for at least an
  `ε - ℓ * (k - 1) / N` fraction of challenges, where `ε` is the accepting fraction. This is the
  counting inequality used in Lemma 7.1; it does not construct or cost an oracle extractor.
* `CoordinateWise.div_card_filter_le_affine_pi` — with an alphabet and a threshold per
  coordinate, the accepted fraction is at most `κ + (1 - κ) p`, where
  `κ = ∑ j, (k j - 1) / |S j|` and `p` is the fraction of challenges that satisfy the table
  success condition. `CoordinateWise.div_card_filter_le_affine` is its constant case.
* `CoordinateWise.isCoordSpecialSound_coordFamily` and `CoordinateWise.card_coordFamily` — what
  the table core's candidate output must satisfy to be an `SS(S, ℓ, k)` set.
* `CoordinateWise.le_card_of_hasCoordNeighbours` — the paper's cardinality is already forced as a
  lower bound by the neighbour condition alone.

Only the identification of these cardinality ratios with probabilities under uniform sampling is
left to the probability layer.
-/

public section

open Finset

open scoped ENNReal NNReal

namespace Function

variable {ι : Type*} {S : ι → Type*}

/-- `x` and `y` differ in coordinate `j`, and agree in every other coordinate. Coordinate `i`
ranges over its own type `S i`; vectors `ι → S` over one type are the case of a constant `S`. -/
@[expose] def DiffersOnlyAt (j : ι) (x y : (i : ι) → S i) : Prop :=
  x j ≠ y j ∧ ∀ j', j' ≠ j → x j' = y j'

/-- Decide whether two vectors differ exactly at `j` by checking each coordinate. -/
instance instDecidableDiffersOnlyAt [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (S i)]
    (j : ι) (x y : (i : ι) → S i) : Decidable (DiffersOnlyAt j x y) :=
  inferInstanceAs (Decidable (x j ≠ y j ∧ ∀ j', j' ≠ j → x j' = y j'))

namespace DiffersOnlyAt

variable {j j' : ι} {x y : (i : ι) → S i}

theorem symm (h : DiffersOnlyAt j x y) : DiffersOnlyAt j y x :=
  ⟨h.1.symm, fun j' hj' => (h.2 j' hj').symm⟩

theorem irrefl (x : (i : ι) → S i) (j : ι) : ¬ DiffersOnlyAt j x x := fun h => h.1 rfl

theorem ne (h : DiffersOnlyAt j x y) : x ≠ y := fun hxy => h.1 (congrFun hxy j)

/-- Differing in only one coordinate pins that coordinate down. -/
theorem coord_eq (h : DiffersOnlyAt j x y) (h' : DiffersOnlyAt j' x y) : j = j' := by
  by_contra hne
  exact h.1 (h'.2 j hne)

end DiffersOnlyAt

variable [DecidableEq ι]

theorem differsOnlyAt_update {j : ι} {x : (i : ι) → S i} {u : S j} (hu : x j ≠ u) :
    DiffersOnlyAt j x (Function.update x j u) :=
  ⟨by simpa using hu, fun j' hj' => (Function.update_of_ne hj' _ _).symm⟩

theorem differsOnlyAt_iff_exists_update {j : ι} {x y : (i : ι) → S i} :
    DiffersOnlyAt j x y ↔ ∃ u, x j ≠ u ∧ y = Function.update x j u := by
  refine ⟨fun h => ⟨y j, h.1, funext fun j' => ?_⟩,
    fun ⟨_, hu, hy⟩ => hy ▸ differsOnlyAt_update hu⟩
  by_cases hj : j' = j
  · subst hj; simp
  · rw [Function.update_of_ne hj, h.2 j' hj]

end Function

namespace CoordinateWise

open Function

/-! ## Neighbour families with a threshold per coordinate

A challenge `(j : ι) → S j` has an alphabet `S j` at every coordinate, and a *block star* with
thresholds `k` has a centre and, at every coordinate `j`, `k j - 1` further members that differ from
the centre at `j` and nowhere else. With one alphabet and one threshold this is
`IsCoordSpecialSound` (`isCoordSpecialSound_iff_isBlockSpecialSound`). -/

section BlockNeighbours

variable {ι : Type*} [Fintype ι] {S : ι → Type*} [∀ j, DecidableEq (S j)]

/-- The neighbour condition for thresholds `k`: some *centre* of `X` has, at every coordinate `j`,
`k j - 1` further members of `X` that differ from it at `j` and nowhere else. -/
@[expose] def HasBlockNeighbours (k : ι → ℕ) (X : Finset ((i : ι) → S i)) : Prop :=
  ∃ e ∈ X, ∀ j : ι, ∃ J ⊆ X.erase e, J.card = k j - 1 ∧ ∀ y ∈ J, DiffersOnlyAt j e y

/-- A set of challenges is a **block star** with thresholds `k` when it has the neighbour structure
and exactly `∑ j, (k j - 1) + 1` members. -/
@[expose] def IsBlockSpecialSound (k : ι → ℕ) (X : Finset ((i : ι) → S i)) : Prop :=
  HasBlockNeighbours k X ∧ X.card = ∑ j, (k j - 1) + 1

/-- The set made of a centre `e` and the given neighbours at each coordinate. -/
@[expose] def neighbourFamily (e : (i : ι) → S i) (N : ι → Finset ((i : ι) → S i)) :
    Finset ((i : ι) → S i) :=
  insert e (Finset.univ.biUnion N)

variable {k : ι → ℕ} {e : (i : ι) → S i} {N : ι → Finset ((i : ι) → S i)}

theorem mem_neighbourFamily {x : (i : ι) → S i} :
    x ∈ neighbourFamily e N ↔ x = e ∨ ∃ j, x ∈ N j := by
  simp [neighbourFamily]

theorem centre_notMem_biUnion_of_differsOnlyAt (hN : ∀ j, ∀ y ∈ N j, DiffersOnlyAt j e y) :
    e ∉ Finset.univ.biUnion N := by
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  rintro ⟨j, hj⟩
  exact (hN j e hj).ne rfl

omit [∀ j, DecidableEq (S j)] in
/-- Neighbours at different coordinates are different. -/
theorem pairwiseDisjoint_of_differsOnlyAt (hN : ∀ j, ∀ y ∈ N j, DiffersOnlyAt j e y) :
    ∀ j ∈ (Finset.univ : Finset ι), ∀ j' ∈ (Finset.univ : Finset ι), j ≠ j' →
      Disjoint (N j) (N j') := by
  intro j _ j' _ hjj'
  refine Finset.disjoint_left.mpr fun y hy hy' => hjj' ?_
  exact (hN j y hy).coord_eq (hN j' y hy')

/-- A neighbour family has exactly `∑ j, (k j - 1) + 1` challenges. -/
theorem card_neighbourFamily (hN : ∀ j, ∀ y ∈ N j, DiffersOnlyAt j e y)
    (hcard : ∀ j, (N j).card = k j - 1) :
    (neighbourFamily e N).card = ∑ j, (k j - 1) + 1 := by
  rw [neighbourFamily, Finset.card_insert_of_notMem (centre_notMem_biUnion_of_differsOnlyAt hN),
    Finset.card_biUnion (pairwiseDisjoint_of_differsOnlyAt hN)]
  simp [hcard]

/-- **A neighbour family with thresholds `k` is a block star.** -/
theorem isBlockSpecialSound_neighbourFamily (hN : ∀ j, ∀ y ∈ N j, DiffersOnlyAt j e y)
    (hcard : ∀ j, (N j).card = k j - 1) : IsBlockSpecialSound k (neighbourFamily e N) := by
  refine ⟨⟨e, Finset.mem_insert_self _ _, fun j => ⟨N j, ?_, hcard j, hN j⟩⟩,
    card_neighbourFamily hN hcard⟩
  intro y hy
  exact Finset.mem_erase.mpr ⟨(hN j y hy).ne.symm, mem_neighbourFamily.mpr (Or.inr ⟨j, hy⟩)⟩

end BlockNeighbours

section Families

variable {ι S : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq S]
variable {k : ℕ} {X : Finset (ι → S)} {e : ι → S} {A : ι → Finset S}

/-- The neighbour condition: some *central* vector of `X` has, in every coordinate, `k - 1`
further members of `X` differing from it in that coordinate and only there. It is the block
neighbour condition with the constant threshold `k`. -/
@[expose] def HasCoordNeighbours (k : ℕ) (X : Finset (ι → S)) : Prop :=
  HasBlockNeighbours (fun _ => k) X

/-- A finite set of challenge vectors is coordinate-wise `k`-special sound when it has the
neighbour structure *and* exactly `ℓ * (k - 1) + 1` members.

This is `SS(S, ℓ, k)` of Fenzi–Moghaddas–Nguyen, with `ι` playing the role of `[ℓ]`; the paper's
sets are indexed by `[K]` with `K = ℓ(k - 1) + 1`, so the cardinality is part of the notion. By
`le_card_of_hasCoordNeighbours` the neighbour condition already forces `K ≤ X.card`, so the
conjunct below only rules out sets carrying extra challenges beyond the `K` the extractor
produces. -/
@[expose] def IsCoordSpecialSound (k : ℕ) (X : Finset (ι → S)) : Prop :=
  HasCoordNeighbours k X ∧ X.card = Fintype.card ι * (k - 1) + 1

omit [DecidableEq ι] in
/-- The neighbour condition alone forces the paper's cardinality as a lower bound: a vector
differing from the centre in only one coordinate determines that coordinate
(`Function.DiffersOnlyAt.coord_eq`), so the `ℓ` neighbour blocks are pairwise disjoint. -/
theorem le_card_of_hasCoordNeighbours (h : HasCoordNeighbours k X) :
    Fintype.card ι * (k - 1) + 1 ≤ X.card := by
  classical
  obtain ⟨e, heX, hJ⟩ := h
  choose J hJsub hJcard hJdiff using hJ
  have hdisj : ∀ j ∈ (Finset.univ : Finset ι), ∀ j' ∈ (Finset.univ : Finset ι), j ≠ j' →
      Disjoint (J j) (J j') := fun j _ j' _ hjj' =>
    Finset.disjoint_left.mpr fun y hy hy' => hjj' ((hJdiff j y hy).coord_eq (hJdiff j' y hy'))
  have hblocks : (Finset.univ.biUnion J).card = Fintype.card ι * (k - 1) := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl fun j _ => hJcard j, Finset.sum_const,
      Finset.card_univ]
    simp
  have hle := Finset.card_le_card
    (Finset.biUnion_subset.mpr fun j _ => hJsub j : Finset.univ.biUnion J ⊆ X.erase e)
  have hpos : 1 ≤ X.card := Finset.card_pos.mpr ⟨e, heX⟩
  rw [hblocks, Finset.card_erase_of_mem heX] at hle
  omega

/-! ### Reading a coordinate-wise special sound set

`HasCoordNeighbours` is a nested existential, so using one means digging the centre and the
neighbour blocks back out. The accessors below do that once. They are what a downstream reduction
consumes: such a reduction is typically given *two* accepting transcripts differing in a single
coordinate, and `IsCoordSpecialSound.exists_differsOnlyAt` is exactly that, per coordinate. -/

section Accessors

omit [DecidableEq ι]

namespace HasCoordNeighbours

/-- The central vector the neighbour condition provides. Well defined by proof irrelevance. -/
noncomputable def centre (h : HasCoordNeighbours k X) : ι → S := h.choose

theorem centre_mem (h : HasCoordNeighbours k X) : h.centre ∈ X := h.choose_spec.1

/-- The `k - 1` members of `X` differing from the centre in coordinate `j` and nowhere else. -/
noncomputable def neighbours (h : HasCoordNeighbours k X) (j : ι) : Finset (ι → S) :=
  (h.choose_spec.2 j).choose

theorem neighbours_subset (h : HasCoordNeighbours k X) (j : ι) :
    h.neighbours j ⊆ X.erase h.centre := (h.choose_spec.2 j).choose_spec.1

@[simp] theorem card_neighbours (h : HasCoordNeighbours k X) (j : ι) :
    (h.neighbours j).card = k - 1 := (h.choose_spec.2 j).choose_spec.2.1

theorem differsOnlyAt_of_mem_neighbours (h : HasCoordNeighbours k X) {j : ι} {y : ι → S}
    (hy : y ∈ h.neighbours j) : DiffersOnlyAt j h.centre y :=
  (h.choose_spec.2 j).choose_spec.2.2 y hy

theorem mem_of_mem_neighbours (h : HasCoordNeighbours k X) {j : ι} {y : ι → S}
    (hy : y ∈ h.neighbours j) : y ∈ X :=
  Finset.mem_of_mem_erase (h.neighbours_subset j hy)

theorem ne_centre_of_mem_neighbours (h : HasCoordNeighbours k X) {j : ι} {y : ι → S}
    (hy : y ∈ h.neighbours j) : y ≠ h.centre :=
  Finset.ne_of_mem_erase (h.neighbours_subset j hy)

/-- Below `k = 2` the neighbour blocks are empty, so this is the hypothesis every two-transcript
consumer needs. -/
theorem neighbours_nonempty (h : HasCoordNeighbours k X) (hk : 2 ≤ k) (j : ι) :
    (h.neighbours j).Nonempty :=
  Finset.card_pos.mp (by rw [h.card_neighbours j]; omega)

end HasCoordNeighbours

namespace IsCoordSpecialSound

/-- The central vector, from the neighbour condition. -/
noncomputable def centre (h : IsCoordSpecialSound k X) : ι → S := h.1.centre

theorem centre_mem (h : IsCoordSpecialSound k X) : h.centre ∈ X := h.1.centre_mem

/-- The `k - 1` members of `X` differing from the centre in coordinate `j` and nowhere else. -/
noncomputable def neighbours (h : IsCoordSpecialSound k X) (j : ι) : Finset (ι → S) :=
  h.1.neighbours j

theorem neighbours_subset (h : IsCoordSpecialSound k X) (j : ι) :
    h.neighbours j ⊆ X.erase h.centre := h.1.neighbours_subset j

@[simp] theorem card_neighbours (h : IsCoordSpecialSound k X) (j : ι) :
    (h.neighbours j).card = k - 1 := h.1.card_neighbours j

theorem differsOnlyAt_of_mem_neighbours (h : IsCoordSpecialSound k X) {j : ι} {y : ι → S}
    (hy : y ∈ h.neighbours j) : DiffersOnlyAt j h.centre y :=
  h.1.differsOnlyAt_of_mem_neighbours hy

theorem mem_of_mem_neighbours (h : IsCoordSpecialSound k X) {j : ι} {y : ι → S}
    (hy : y ∈ h.neighbours j) : y ∈ X := h.1.mem_of_mem_neighbours hy

theorem ne_centre_of_mem_neighbours (h : IsCoordSpecialSound k X) {j : ι} {y : ι → S}
    (hy : y ∈ h.neighbours j) : y ≠ h.centre := h.1.ne_centre_of_mem_neighbours hy

theorem card_eq (h : IsCoordSpecialSound k X) :
    X.card = Fintype.card ι * (k - 1) + 1 := h.2

/-- **The two-transcript reading.** In every coordinate the set holds a member differing from the
centre there and nowhere else. This is the form a reduction that turns two openings into a witness
consumes, one coordinate at a time. -/
theorem exists_differsOnlyAt (h : IsCoordSpecialSound k X) (hk : 2 ≤ k) (j : ι) :
    ∃ y ∈ X, DiffersOnlyAt j h.centre y := by
  obtain ⟨y, hy⟩ := h.1.neighbours_nonempty hk j
  exact ⟨y, h.mem_of_mem_neighbours hy, h.differsOnlyAt_of_mem_neighbours hy⟩

/-- The unpaired form: two members of `X` differing only at `j`. -/
theorem exists_pair_differsOnlyAt (h : IsCoordSpecialSound k X) (hk : 2 ≤ k) (j : ι) :
    ∃ e ∈ X, ∃ y ∈ X, DiffersOnlyAt j e y := by
  obtain ⟨y, hyX, hdiff⟩ := h.exists_differsOnlyAt hk j
  exact ⟨h.centre, h.centre_mem, y, hyX, hdiff⟩

end IsCoordSpecialSound

end Accessors

/-! ### Accepting transcripts

The shape a coordinate-wise extractor is handed, and the shape a rewinding argument produces: a
finite set of transcripts the verifier accepts, whose challenges form an `SS(S, ℓ, k)` set. The
verifier enters only as a `Bool`-valued function of the challenge and the response, so nothing here
commits to a particular protocol formalization. -/

/-- Transcripts a verifier accepts, whose challenges are coordinate-wise `k`-special sound. -/
@[expose] def IsCoordSpecialSoundTranscripts {Resp : Type*} (verify : (ι → S) → Resp → Bool) (k : ℕ)
    (T : Finset ((ι → S) × Resp)) : Prop :=
  (∀ p ∈ T, verify p.1 p.2 = true) ∧ IsCoordSpecialSound k (T.image Prod.fst)

section TranscriptAccessors

omit [DecidableEq ι]

namespace IsCoordSpecialSoundTranscripts

variable {Resp : Type*} {verify : (ι → S) → Resp → Bool} {T : Finset ((ι → S) × Resp)}

theorem verify_of_mem (h : IsCoordSpecialSoundTranscripts verify k T) {p : (ι → S) × Resp}
    (hp : p ∈ T) : verify p.1 p.2 = true := h.1 p hp

theorem isCoordSpecialSound (h : IsCoordSpecialSoundTranscripts verify k T) :
    IsCoordSpecialSound k (T.image Prod.fst) := h.2

/-- **The two-transcript reading.** In every coordinate the set holds two accepting transcripts
whose challenges differ there and nowhere else.

This is what a reduction consuming a pair of openings needs: one such pair per coordinate, with
both halves verified. -/
theorem exists_pair (h : IsCoordSpecialSoundTranscripts verify k T) (hk : 2 ≤ k) (j : ι) :
    ∃ p ∈ T, ∃ q ∈ T, DiffersOnlyAt j p.1 q.1 ∧ verify p.1 p.2 = true ∧ verify q.1 q.2 = true := by
  classical
  obtain ⟨e, heX, y, hyX, hdiff⟩ := h.isCoordSpecialSound.exists_pair_differsOnlyAt hk j
  obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp heX
  obtain ⟨q, hq, hqy⟩ := Finset.mem_image.mp hyX
  exact ⟨p, hp, q, hq, hpe ▸ hqy ▸ hdiff, h.verify_of_mem hp, h.verify_of_mem hq⟩

end IsCoordSpecialSoundTranscripts

end TranscriptAccessors

/-- The challenge set centred at `e` whose coordinate-`j` neighbours replace `e j` by each value
of `A j`. This is the output shape targeted by coordinate-wise rewinding. -/
@[expose] def coordFamily (e : ι → S) (A : ι → Finset S) : Finset (ι → S) :=
  insert e (Finset.univ.biUnion fun j => (A j).image fun u => Function.update e j u)

theorem mem_coordFamily {x : ι → S} :
    x ∈ coordFamily e A ↔ x = e ∨ ∃ j, ∃ u ∈ A j, x = Function.update e j u := by
  simp [coordFamily, eq_comm]

omit [Fintype ι] [DecidableEq S] in
/-- Every non-central member of `coordFamily e A` is a coordinate neighbour of the centre. -/
theorem differsOnlyAt_of_mem (hA : ∀ j, e j ∉ A j) {j : ι} {u : S} (hu : u ∈ A j) :
    DiffersOnlyAt j e (Function.update e j u) :=
  differsOnlyAt_update fun h => hA j (h ▸ hu)

theorem centre_notMem_biUnion (hA : ∀ j, e j ∉ A j) :
    e ∉ Finset.univ.biUnion fun j => (A j).image fun u => Function.update e j u := by
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  rintro ⟨j, u, hu, hupd⟩
  exact (differsOnlyAt_of_mem hA hu).ne hupd.symm

/-- Distinct coordinates contribute disjoint neighbour blocks: a vector in the `j` block has its
`j`-th coordinate changed, while a vector in the `j'` block leaves it alone. -/
theorem pairwiseDisjoint_neighbours (hA : ∀ j, e j ∉ A j) :
    ∀ j ∈ (Finset.univ : Finset ι), ∀ j' ∈ (Finset.univ : Finset ι), j ≠ j' →
      Disjoint ((A j).image fun u => Function.update e j u)
        ((A j').image fun u => Function.update e j' u) := by
  intro j _ j' _ hjj'
  refine Finset.disjoint_left.mpr ?_
  simp only [Finset.mem_image]
  rintro x ⟨u, hu, rfl⟩ ⟨u', hu', hx⟩
  have key : e j = u := by
    have h := congrFun hx j
    rwa [Function.update_of_ne hjj' _ _, Function.update_self] at h
  exact hA j (by rw [key]; exact hu)

/-- A coordinate family has exactly `ℓ * (k - 1) + 1` challenges. -/
theorem card_coordFamily (hA : ∀ j, e j ∉ A j) (hcard : ∀ j, (A j).card = k - 1) :
    (coordFamily e A).card = Fintype.card ι * (k - 1) + 1 := by
  rw [coordFamily, Finset.card_insert_of_notMem (centre_notMem_biUnion hA),
    Finset.card_biUnion (pairwiseDisjoint_neighbours hA)]
  have himg : ∀ j : ι, ((A j).image fun u => Function.update e j u).card = k - 1 := fun j => by
    rw [Finset.card_image_of_injective _ (Function.update_injective e j), hcard j]
  rw [Finset.sum_congr rfl fun j _ => himg j, Finset.sum_const, Finset.card_univ]
  simp

theorem hasCoordNeighbours_coordFamily
    (hA : ∀ j, e j ∉ A j) (hcard : ∀ j, (A j).card = k - 1) :
    HasCoordNeighbours k (coordFamily e A) := by
  refine ⟨e, Finset.mem_insert_self _ _, fun j => ?_⟩
  refine ⟨(A j).image fun u => Function.update e j u, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    exact Finset.mem_erase.mpr ⟨(differsOnlyAt_of_mem hA hu).ne.symm,
      mem_coordFamily.mpr (Or.inr ⟨j, u, hu, rfl⟩)⟩
  · rw [Finset.card_image_of_injective _ (Function.update_injective e j), hcard j]
  · intro y hy
    simp only [Finset.mem_image] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    exact differsOnlyAt_of_mem hA hu

theorem isCoordSpecialSound_coordFamily
    (hA : ∀ j, e j ∉ A j) (hcard : ∀ j, (A j).card = k - 1) :
    IsCoordSpecialSound k (coordFamily e A) :=
  ⟨hasCoordNeighbours_coordFamily hA hcard, card_coordFamily hA hcard⟩

omit [DecidableEq ι] in
/-- With a single coordinate, coordinate-wise `k`-special soundness is ordinary `k`-special
soundness: exactly `k` distinct challenges. -/
theorem isCoordSpecialSound_iff_of_unique [Unique ι] (hk : 1 ≤ k) :
    IsCoordSpecialSound k X ↔ X.card = k := by
  have hcard : Fintype.card ι * (k - 1) + 1 = k := by rw [Fintype.card_unique]; omega
  constructor
  · rintro ⟨-, hc⟩
    rw [hc, hcard]
  · intro hX
    obtain ⟨e, heX⟩ : X.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨⟨e, heX, fun j => ?_⟩, by rw [hcard, hX]⟩
    refine ⟨X.erase e, Finset.Subset.refl _, ?_, fun y hy => ?_⟩
    · rw [Finset.card_erase_of_mem heX, hX]
    · have hyne : y ≠ e := (Finset.mem_erase.mp hy).1
      exact ⟨fun h => hyne (funext fun j' => by rw [Subsingleton.elim j' j, ← h]),
        fun j' hj' => absurd (Subsingleton.elim j' j) hj'⟩

end Families

section Bridges

variable {ι : Type*} [Fintype ι]

/-- With one alphabet and one threshold, a block star is a coordinate-wise special sound set. -/
theorem isCoordSpecialSound_iff_isBlockSpecialSound {S : Type*} [DecidableEq S] {k : ℕ}
    {X : Finset (ι → S)} : IsCoordSpecialSound k X ↔ IsBlockSpecialSound (fun _ => k) X := by
  unfold IsCoordSpecialSound IsBlockSpecialSound
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rfl

/-- A coordinate family is the neighbour family of its centre and the replaced challenges. -/
theorem coordFamily_eq_neighbourFamily [DecidableEq ι] {S : Type*} [DecidableEq S] (e : ι → S)
    (A : ι → Finset S) :
    coordFamily e A = neighbourFamily e fun j => (A j).image fun u => Function.update e j u :=
  rfl

end Bridges

/-! ## Column counts

Coordinate `j` of a challenge ranges over its own alphabet `S j`. Fixing every coordinate except
`j` leaves a *column* of `Fintype.card (S j)` challenges. The number of accepting challenges in
that column is what limits how often coordinate `j` can be resampled, and
`card_mul_card_filter_columnCount_lt` is the whole content of the union-bound step in Lemma 7.1 of
Fenzi–Moghaddas–Nguyen — stated as a counting inequality, with no probability anywhere. The union
bound over all coordinates, `div_card_filter_le_affine_pi`, allows a threshold `k j` per
coordinate; the bounds with one alphabet and one threshold follow from it. -/

section ColumnCount

variable {ι : Type*} [DecidableEq ι] {S : ι → Type*}

/-- A challenge is recovered from its column representative by refilling coordinate `j`. -/
theorem update_coord_self {j : ι} {c r : (i : ι) → S i} {d : S j} (h : Function.update c j d = r) :
    Function.update r j (c j) = c := by
  subst h; simp

variable [∀ j, Fintype (S j)] (accept : ((i : ι) → S i) → Prop) [DecidablePred accept]

/-- The number of values of coordinate `j` that keep `c` accepting. -/
@[expose] def columnCount (j : ι) (c : (i : ι) → S i) : ℕ :=
  (Finset.univ.filter fun x : S j => accept (Function.update c j x)).card

variable {accept}

/-- A column count depends only on the coordinates other than `j`. -/
@[simp] theorem columnCount_update (j : ι) (c : (i : ι) → S i) (y : S j) :
    columnCount accept j (Function.update c j y) = columnCount accept j c := by
  simp [columnCount, Function.update_idem]

/-- The challenges sharing a column representative are exactly the refillings of coordinate
`j`. -/
theorem filter_update_eq_image [Fintype ι] [∀ j, DecidableEq (S j)] {j : ι} {d : S j}
    {r : (i : ι) → S i} (hrj : r j = d) :
    (Finset.univ.filter fun c : (i : ι) → S i => Function.update c j d = r)
      = Finset.univ.image fun x : S j => Function.update r j x := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  refine ⟨fun hc => ⟨c j, update_coord_self hc⟩, ?_⟩
  rintro ⟨x, hx⟩
  rw [← hx, Function.update_idem, ← hrj, Function.update_eq_self]

variable {c : (i : ι) → S i}

/-- An accepting challenge is one of the accepting values of each of its own columns. -/
theorem mem_filter_coord_self (hacc : accept c) (j : ι) :
    c j ∈ Finset.univ.filter fun x : S j => accept (Function.update c j x) := by
  simpa [Function.update_eq_self] using hacc

/-- Restricting acceptance to the challenges whose column at `j` holds fewer than `k` accepting
values keeps the count of such a sparse column and empties every other column, since a column
count is constant along its column. -/
theorem columnCount_restrict (j : ι) (k : ℕ) (c : (i : ι) → S i) :
    columnCount (fun c => accept c ∧ columnCount accept j c < k) j c =
      if columnCount accept j c < k then columnCount accept j c else 0 := by
  change (Finset.univ.filter fun x : S j =>
      accept (Function.update c j x) ∧ columnCount accept j (Function.update c j x) < k).card = _
  simp only [columnCount_update]
  by_cases h : columnCount accept j c < k
  · simp only [h, and_true, ite_true]
    rfl
  · simp [h]

variable [Fintype ι]

/-- Scaled by `Fintype.card (S j)`, the accepting challenges whose column at `j` holds fewer than
`k` accepting values take up at most a `(k - 1) / Fintype.card (S j)` fraction of all challenges.

Fixing the coordinates other than `j` leaves `Fintype.card (S j)` challenges, of which exactly
`columnCount accept j c` are accepting; when that count is below `k` it contributes at most
`k - 1`. -/
theorem card_mul_card_filter_columnCount_lt (j : ι) [Nonempty (S j)] (k : ℕ) :
    Fintype.card (S j) *
        (Finset.univ.filter fun c : (i : ι) → S i => accept c ∧ columnCount accept j c < k).card
      ≤ (k - 1) * Fintype.card ((i : ι) → S i) := by
  classical
  obtain ⟨d⟩ := (inferInstance : Nonempty (S j))
  have hmaps : Set.MapsTo (fun c : (i : ι) → S i => Function.update c j d)
      ↑(Finset.univ : Finset ((i : ι) → S i))
      ↑((Finset.univ : Finset ((i : ι) → S i)).image fun c => Function.update c j d) := fun c _ =>
    Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ c))
  -- Column representatives have their `j`-th coordinate pinned to `d`.
  have hrj : ∀ r ∈ (Finset.univ : Finset ((i : ι) → S i)).image fun c => Function.update c j d,
      r j = d := by
    rintro r hr
    obtain ⟨c₀, -, rfl⟩ := Finset.mem_image.mp hr
    simp
  have hcard_fiber :
      ∀ r ∈ (Finset.univ : Finset ((i : ι) → S i)).image fun c => Function.update c j d,
      (Finset.univ.filter fun c : (i : ι) → S i => Function.update c j d = r).card =
        Fintype.card (S j) :=
    fun r hr => by
      rw [filter_update_eq_image (hrj r hr),
        Finset.card_image_of_injective _ (Function.update_injective r j), Finset.card_univ]
  -- Every challenge lies in exactly one column, so the columns partition the whole space.
  have htotal : Fintype.card ((i : ι) → S i) =
      ((Finset.univ : Finset ((i : ι) → S i)).image fun c => Function.update c j d).card *
        Fintype.card (S j) := by
    have hsum := Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.card_univ] at hsum
    rw [hsum, Finset.sum_const_nat hcard_fiber]
  -- A column contributes only when it is thin, and then it contributes its own count.
  have hbad : ∀ r ∈ (Finset.univ : Finset ((i : ι) → S i)).image fun c => Function.update c j d,
      ((Finset.univ.filter fun c : (i : ι) → S i => accept c ∧ columnCount accept j c < k).filter
        fun c => Function.update c j d = r).card ≤ k - 1 := by
    intro r _
    rcases Finset.eq_empty_or_nonempty
        ((Finset.univ.filter fun c : (i : ι) → S i => accept c ∧ columnCount accept j c < k).filter
          fun c => Function.update c j d = r) with hempty | ⟨w, hw⟩
    · simp [hempty]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨⟨-, hcol⟩, hwrep⟩ := hw
      -- The column count is constant on a column, so the representative is thin too.
      have hcolr : columnCount accept j r < k := by rw [← hwrep]; simpa using hcol
      have hsub : ((Finset.univ.filter fun c : (i : ι) → S i =>
          accept c ∧ columnCount accept j c < k).filter fun c => Function.update c j d = r) ⊆
          (Finset.univ.filter fun x : S j => accept (Function.update r j x)).image
            fun x => Function.update r j x := by
        intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        obtain ⟨⟨hacc, -⟩, hcrep⟩ := hc
        refine Finset.mem_image.mpr ⟨c j, ?_, update_coord_self hcrep⟩
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, update_coord_self hcrep]
      calc ((Finset.univ.filter fun c : (i : ι) → S i =>
              accept c ∧ columnCount accept j c < k).filter
                fun c => Function.update c j d = r).card
          ≤ ((Finset.univ.filter fun x : S j => accept (Function.update r j x)).image
              fun x => Function.update r j x).card := Finset.card_le_card hsub
        _ = columnCount accept j r :=
            Finset.card_image_of_injective _ (Function.update_injective r j)
        _ ≤ k - 1 := by omega
  -- Assemble: at most `k - 1` per column, and there are `|(i : ι) → S i| / |S j|` columns.
  calc Fintype.card (S j) *
        (Finset.univ.filter fun c : (i : ι) → S i => accept c ∧ columnCount accept j c < k).card
      = Fintype.card (S j) * ∑ r ∈ (Finset.univ : Finset ((i : ι) → S i)).image
            (fun c => Function.update c j d),
          ((Finset.univ.filter fun c : (i : ι) → S i =>
              accept c ∧ columnCount accept j c < k).filter
            fun c => Function.update c j d = r).card := by
        rw [← Finset.card_eq_sum_card_fiberwise (fun c _ => hmaps (Finset.mem_univ c))]
    _ ≤ Fintype.card (S j) * ∑ _r ∈ (Finset.univ : Finset ((i : ι) → S i)).image
            (fun c => Function.update c j d), (k - 1) :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum hbad)
    _ = (k - 1) * (((Finset.univ : Finset ((i : ι) → S i)).image
            fun c => Function.update c j d).card * Fintype.card (S j)) := by
        rw [Finset.sum_const_nat (m := k - 1) fun _ _ => rfl]; ring
    _ = (k - 1) * Fintype.card ((i : ι) → S i) := by rw [htotal]

/-- **Weighted column counting.** Give every accepting challenge a weight of `w` divided by its own
column count at `j`. Each column then contributes at most `w` in total, whatever its count, because
a column with `l` accepting values gives each of them weight `w / l`. Summed over the
`|(i : ι) → S i| / |S j|` columns this is at most `w * |(i : ι) → S i| / |S j|`, which is the
statement below with the division cleared.

This is the counting content of the `𝔼[Tᵢ] ≤ k - 1` step in Lemma 7.1 of
Fenzi–Moghaddas–Nguyen: there `w = (k - 1) * |S j|`, and the weight attached to an accepting
challenge is the expected number of draws its coordinate resampling makes. -/
theorem card_mul_sum_div_columnCount_le (j : ι) [Nonempty (S j)] (w : ℝ≥0∞) :
    (Fintype.card (S j) : ℝ≥0∞) *
        ∑ c : (i : ι) → S i, (if accept c then w / columnCount accept j c else 0)
      ≤ w * (Finset.univ.filter fun c : (i : ι) → S i => 0 < columnCount accept j c).card := by
  classical
  obtain ⟨d⟩ := (inferInstance : Nonempty (S j))
  set good : Finset ((i : ι) → S i) :=
    (Finset.univ : Finset ((i : ι) → S i)).filter fun c => 0 < columnCount accept j c with hgood
  set reps : Finset ((i : ι) → S i) :=
    (Finset.univ : Finset ((i : ι) → S i)).image fun c => Function.update c j d with hreps
  have hmaps : ∀ c ∈ (Finset.univ : Finset ((i : ι) → S i)), Function.update c j d ∈ reps :=
      fun c _ =>
    Finset.mem_image_of_mem _ (Finset.mem_univ c)
  have hrj : ∀ r ∈ reps, r j = d := by
    rintro r hr
    obtain ⟨c₀, -, rfl⟩ := Finset.mem_image.mp hr
    simp
  -- Each column contributes `w` exactly when it holds an accepting challenge, and its whole
  -- `Fintype.card (S j)` challenges are then counted on the right.
  have hcol : ∀ r ∈ reps,
      (Fintype.card (S j) : ℝ≥0∞) *
          (∑ c ∈ (Finset.univ : Finset ((i : ι) → S i)).filter fun c => Function.update c j d = r,
            (if accept c then w / columnCount accept j c else 0))
        ≤ w * ((good.filter fun c => Function.update c j d = r).card : ℝ≥0∞) := by
    intro r hr
    have himage := filter_update_eq_image (hrj r hr)
    have hconst : ∀ x : S j,
        columnCount accept j (Function.update r j x) = columnCount accept j r :=
      fun x => columnCount_update j r x
    rcases Nat.eq_zero_or_pos (columnCount accept j r) with hzero | hpos
    · -- An empty column has no accepting challenge: one would occupy a slot of its own column.
      have hnone : ∀ c ∈ (Finset.univ : Finset ((i : ι) → S i)).filter
          fun c => Function.update c j d = r, ¬ accept c := by
        intro c hc hacc
        rw [Finset.mem_filter] at hc
        have hcc : columnCount accept j c = columnCount accept j r := by
          rw [← update_coord_self hc.2, hconst]
        have hself : c j ∈ Finset.univ.filter fun x : S j => accept (Function.update c j x) := by
          simpa [Function.update_eq_self] using hacc
        have hpos' : 0 < columnCount accept j c := Finset.card_pos.mpr ⟨c j, hself⟩
        omega
      rw [Finset.sum_congr rfl fun c hc => ite_eq_right (hnone c hc)]
      simp
    · -- A nonempty column contributes `w`, and all `Fintype.card (S j)` of its challenges are good.
      have hsum : (∑ c ∈ (Finset.univ : Finset ((i : ι) → S i)).filter
          fun c => Function.update c j d = r,
            (if accept c then w / columnCount accept j c else 0)) = w := by
        rw [himage, Finset.sum_image fun x _ y _ h => Function.update_injective r j h,
          Finset.sum_congr rfl fun x _ => by rw [hconst x], ← Finset.sum_filter, Finset.sum_const,
          nsmul_eq_mul, ← columnCount]
        exact ENNReal.mul_div_cancel (by exact_mod_cast hpos.ne') (by finiteness)
      have hset : (good.filter fun c => Function.update c j d = r)
          = ((Finset.univ : Finset ((i : ι) → S i)).filter fun c => Function.update c j d = r) := by
        refine Finset.ext fun c => ?_
        simp only [hgood, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
        rw [← update_coord_self h, hconst]
        exact hpos
      have hcard : (good.filter fun c => Function.update c j d = r).card = Fintype.card (S j) := by
        rw [hset, himage, Finset.card_image_of_injective _ (Function.update_injective r j),
          Finset.card_univ]
      rw [hsum, hcard]
      exact le_of_eq (mul_comm _ _)
  calc (Fintype.card (S j) : ℝ≥0∞) *
        ∑ c : (i : ι) → S i, (if accept c then w / columnCount accept j c else 0)
      = ∑ r ∈ reps, (Fintype.card (S j) : ℝ≥0∞) *
          ∑ c ∈ (Finset.univ : Finset ((i : ι) → S i)).filter fun c => Function.update c j d = r,
            (if accept c then w / columnCount accept j c else 0) := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to hmaps]
    _ ≤ ∑ r ∈ reps, w * ((good.filter fun c => Function.update c j d = r).card : ℝ≥0∞) :=
        Finset.sum_le_sum hcol
    _ = w * (good.card : ℝ≥0∞) := by
        rw [← Finset.mul_sum, ← Nat.cast_sum,
          ← Finset.card_eq_sum_card_fiberwise fun c _ => hmaps c (Finset.mem_univ c)]

/-- The cruder form: a column contributes at most `w` whether or not it holds an accepting
challenge, so the whole space bounds the count of columns that do. -/
theorem card_mul_sum_div_columnCount_le_card (j : ι) [Nonempty (S j)] (w : ℝ≥0∞) :
    (Fintype.card (S j) : ℝ≥0∞) *
        ∑ c : (i : ι) → S i, (if accept c then w / columnCount accept j c else 0)
      ≤ w * Fintype.card ((i : ι) → S i) :=
  (card_mul_sum_div_columnCount_le j w).trans <| mul_le_mul' le_rfl <| by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

/-- **The refined column bound.** A column holding fewer than `k` accepting challenges contributes
at most `k - 1` of them, and an *empty* column contributes none, so the count is proportional to
the number of challenges whose column is nonempty rather than to the whole space.

`card_mul_card_filter_columnCount_lt` is the cruder statement, with `Fintype.card ((i : ι) → S i)`
on the right. The refinement is what lets the loss term of §8 of Fenzi–Moghaddas–Nguyen carry
the factor `P` — the chance that a block holds a hit at all — instead of collapsing to one. -/
theorem card_mul_card_filter_columnCount_lt_le (j : ι) [Nonempty (S j)] (k : ℕ) :
    (Fintype.card (S j) : ℝ≥0∞) *
        (Finset.univ.filter fun c : (i : ι) → S i => accept c ∧ columnCount accept j c < k).card
      ≤ ((k - 1 : ℕ) : ℝ≥0∞) *
          (Finset.univ.filter fun c : (i : ι) → S i => 0 < columnCount accept j c).card := by
  classical
  refine le_trans (mul_le_mul' le_rfl ?_) (card_mul_sum_div_columnCount_le j ((k - 1 : ℕ) : ℝ≥0∞))
  rw [← Finset.sum_boole]
  refine Finset.sum_le_sum fun c _ => ?_
  by_cases hc : accept c ∧ columnCount accept j c < k
  · rw [ite_eq_left hc, ite_eq_left hc.1]
    have hpos : 0 < columnCount accept j c :=
      Finset.card_pos.mpr ⟨c j, mem_filter_coord_self hc.1 j⟩
    refine (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hpos.ne'))
      (Or.inl (by finiteness))).mpr ?_
    rw [one_mul]
    exact_mod_cast Nat.le_sub_one_of_lt hc.2
  · rw [ite_eq_right hc]
    exact zero_le

/-- **The sparse column bound.** A column holding fewer than `k` accepting challenges contributes
at most `k - 1` of them, and every one of its `Fintype.card (S j)` challenges has a sparse column
at `j`. So the accepting challenges with a sparse column are bounded by a
`(k - 1) / Fintype.card (S j)` fraction of the challenges with a sparse column, not of the whole
space. -/
theorem card_mul_card_filter_columnCount_lt_le_sparse (j : ι) [Nonempty (S j)] (k : ℕ) :
    (Fintype.card (S j) : ℝ≥0∞) *
        (Finset.univ.filter fun c : (i : ι) → S i => accept c ∧ columnCount accept j c < k).card
      ≤ ((k - 1 : ℕ) : ℝ≥0∞) *
          (Finset.univ.filter fun c : (i : ι) → S i => columnCount accept j c < k).card := by
  classical
  have h := card_mul_card_filter_columnCount_lt_le
    (accept := fun c => accept c ∧ columnCount accept j c < k) j k
  simp only [columnCount_restrict] at h
  have hleft : (Finset.univ.filter fun c : (i : ι) → S i =>
        (accept c ∧ columnCount accept j c < k) ∧
        (if columnCount accept j c < k then columnCount accept j c else 0) < k) =
      Finset.univ.filter fun c : (i : ι) → S i => accept c ∧ columnCount accept j c < k := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.1
    · intro hc
      exact ⟨hc, by rw [ite_eq_left hc.2]; exact hc.2⟩
  have hright : (Finset.univ.filter fun c : (i : ι) → S i =>
        0 < if columnCount accept j c < k then columnCount accept j c else 0) ⊆
      Finset.univ.filter fun c : (i : ι) → S i => columnCount accept j c < k := by
    intro c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hc
    · exact fun _ => hc
    · exact fun h => absurd h (lt_irrefl 0)
  rw [hleft] at h
  exact h.trans (mul_le_mul' le_rfl (by exact_mod_cast Finset.card_le_card hright))

/-- **The affine union bound**, with an alphabet and a threshold per coordinate. The accepted
challenges exceed the good ones by at most `κ` times the challenges that are not good, where
`κ = ∑ j, (k j - 1) / |S j|`.

An accepted challenge that is not good has a sparse column at some coordinate `j`. Such challenges
are charged to the challenges with a sparse column at `j`
(`card_mul_card_filter_columnCount_lt_le_sparse`), and a sparse column holds no good challenge. -/
theorem card_filter_accept_le_affine_pi [∀ j, Nonempty (S j)] (k : ι → ℕ) :
    ((Finset.univ.filter fun c : (i : ι) → S i => accept c).card : ℝ≥0∞)
      ≤ ((Finset.univ.filter fun c : (i : ι) → S i =>
            accept c ∧ ∀ j, k j ≤ columnCount accept j c).card : ℝ≥0∞)
        + (∑ j, ((k j - 1 : ℕ) : ℝ≥0∞) / (Fintype.card (S j) : ℝ≥0∞)) *
          ((Finset.univ.filter fun c : (i : ι) → S i =>
            ¬ (accept c ∧ ∀ j, k j ≤ columnCount accept j c)).card : ℝ≥0∞) := by
  classical
  set good : ((i : ι) → S i) → Prop := fun c => accept c ∧ ∀ j, k j ≤ columnCount accept j c
    with hgood
  have hcover : (Finset.univ.filter fun c : (i : ι) → S i => accept c) ⊆
      (Finset.univ.filter fun c : (i : ι) → S i => good c) ∪
        Finset.univ.biUnion fun j =>
          Finset.univ.filter fun c : (i : ι) → S i => accept c ∧ columnCount accept j c < k j := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    by_cases hall : ∀ j, k j ≤ columnCount accept j c
    · exact Finset.mem_union_left _ (by simp [hgood, hc, hall])
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp [hc, hj]⟩)
  have hcard : (Finset.univ.filter fun c : (i : ι) → S i => accept c).card ≤
      (Finset.univ.filter fun c : (i : ι) → S i => good c).card
        + ∑ j : ι, (Finset.univ.filter fun c : (i : ι) → S i =>
            accept c ∧ columnCount accept j c < k j).card :=
    le_trans (Finset.card_le_card hcover)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hthin : ∀ j, (Finset.univ.filter fun c : (i : ι) → S i =>
        columnCount accept j c < k j) ⊆
      Finset.univ.filter fun c : (i : ι) → S i => ¬ good c := by
    intro j c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hgood] at hc ⊢
    exact fun h => absurd (h.2 j) (not_le.mpr hc)
  have hj : ∀ j, ((Finset.univ.filter fun c : (i : ι) → S i =>
        accept c ∧ columnCount accept j c < k j).card : ℝ≥0∞)
      ≤ ((k j - 1 : ℕ) : ℝ≥0∞) / (Fintype.card (S j) : ℝ≥0∞) *
          ((Finset.univ.filter fun c : (i : ι) → S i => ¬ good c).card : ℝ≥0∞) := by
    intro j
    have hN0 : (Fintype.card (S j) : ℝ≥0∞) ≠ 0 := by simp
    have hNtop : (Fintype.card (S j) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have h' := (card_mul_card_filter_columnCount_lt_le_sparse (accept := accept) j (k j)).trans
      (mul_le_mul' le_rfl (Nat.cast_le.mpr (Finset.card_le_card (hthin j))))
    have hrw : ((k j - 1 : ℕ) : ℝ≥0∞) / (Fintype.card (S j) : ℝ≥0∞) *
        ((Finset.univ.filter fun c : (i : ι) → S i => ¬ good c).card : ℝ≥0∞)
        = ((k j - 1 : ℕ) : ℝ≥0∞) *
          ((Finset.univ.filter fun c : (i : ι) → S i => ¬ good c).card : ℝ≥0∞)
          / (Fintype.card (S j) : ℝ≥0∞) := by
      simp only [div_eq_mul_inv]; ring
    rw [hrw]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hN0) (Or.inl hNtop)).mpr (by rw [mul_comm]; exact h')
  calc ((Finset.univ.filter fun c : (i : ι) → S i => accept c).card : ℝ≥0∞)
      ≤ (((Finset.univ.filter fun c : (i : ι) → S i => good c).card
          + ∑ j : ι, (Finset.univ.filter fun c : (i : ι) → S i =>
            accept c ∧ columnCount accept j c < k j).card : ℕ) : ℝ≥0∞) := by
        exact_mod_cast hcard
    _ = ((Finset.univ.filter fun c : (i : ι) → S i => good c).card : ℝ≥0∞)
          + ∑ j : ι, ((Finset.univ.filter fun c : (i : ι) → S i =>
            accept c ∧ columnCount accept j c < k j).card : ℝ≥0∞) := by
        push_cast; rfl
    _ ≤ ((Finset.univ.filter fun c : (i : ι) → S i => good c).card : ℝ≥0∞)
          + ∑ j : ι, ((k j - 1 : ℕ) : ℝ≥0∞) / (Fintype.card (S j) : ℝ≥0∞) *
            ((Finset.univ.filter fun c : (i : ι) → S i => ¬ good c).card : ℝ≥0∞) :=
        add_le_add le_rfl (Finset.sum_le_sum fun j _ => hj j)
    _ = _ := by rw [Finset.sum_mul]

/-- **The affine table bound**, with an alphabet and a threshold per coordinate. Write `ε` for the
fraction of accepted challenges, `p` for the fraction of good ones, and
`κ = ∑ j, (k j - 1) / |S j|`. Then `ε ≤ κ + (1 - κ) p`.

When `κ ≥ 1` it holds because `ε ≤ 1`. Below one, `p + κ (1 - p)` and `κ + (1 - κ) p` are both
`κ + p - κ p`. -/
theorem div_card_filter_le_affine_pi [∀ j, Nonempty (S j)] (k : ι → ℕ) :
    ((Finset.univ.filter fun c : (i : ι) → S i => accept c).card : ℝ≥0∞)
        / Fintype.card ((i : ι) → S i)
      ≤ (∑ j, ((k j - 1 : ℕ) : ℝ≥0∞) / (Fintype.card (S j) : ℝ≥0∞))
        + (1 - ∑ j, ((k j - 1 : ℕ) : ℝ≥0∞) / (Fintype.card (S j) : ℝ≥0∞))
          * (((Finset.univ.filter fun c : (i : ι) → S i =>
              accept c ∧ ∀ j, k j ≤ columnCount accept j c).card : ℝ≥0∞)
            / Fintype.card ((i : ι) → S i)) := by
  classical
  set T : ℝ≥0∞ := (Fintype.card ((i : ι) → S i) : ℝ≥0∞) with hT
  set A : ℝ≥0∞ := ((Finset.univ.filter fun c : (i : ι) → S i => accept c).card : ℝ≥0∞) with hA
  set G : ℝ≥0∞ := ((Finset.univ.filter fun c : (i : ι) → S i =>
    accept c ∧ ∀ j, k j ≤ columnCount accept j c).card : ℝ≥0∞) with hG
  set B : ℝ≥0∞ := ((Finset.univ.filter fun c : (i : ι) → S i =>
    ¬ (accept c ∧ ∀ j, k j ≤ columnCount accept j c)).card : ℝ≥0∞) with hB
  set κ : ℝ≥0∞ := ∑ j, ((k j - 1 : ℕ) : ℝ≥0∞) / (Fintype.card (S j) : ℝ≥0∞) with hκ
  have hT0 : T ≠ 0 := by rw [hT]; exact_mod_cast Fintype.card_ne_zero
  have hTtop : T ≠ ⊤ := ENNReal.natCast_ne_top _
  have hGB : G + B = T := by
    rw [hG, hB, hT, ← Nat.cast_add, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hAT : A ≤ T := by
    rw [hA, hT]
    exact_mod_cast (Finset.card_filter_le _ _).trans Finset.card_univ.le
  have hGtop : G ≠ ⊤ := ENNReal.natCast_ne_top _
  have hg1 : G / T ≤ 1 :=
    (ENNReal.div_le_iff hT0 hTtop).mpr (by rw [one_mul, ← hGB]; exact le_self_add)
  have hε1 : A / T ≤ 1 := (ENNReal.div_le_iff hT0 hTtop).mpr (by rwa [one_mul])
  have hBT : B / T = 1 - G / T := by
    have hBeq : B = T - G := ENNReal.eq_sub_of_add_eq hGtop (by rw [add_comm]; exact hGB)
    rw [hBeq, ENNReal.sub_div fun _ _ => hT0, ENNReal.div_self hT0 hTtop]
  have hmain : A / T ≤ G / T + κ * (1 - G / T) := by
    have hc := card_filter_accept_le_affine_pi (accept := accept) k
    rw [← hA, ← hG, ← hB, ← hκ] at hc
    rw [← hBT]
    calc A / T ≤ (G + κ * B) / T := ENNReal.div_le_div_right hc _
      _ = G / T + κ * (B / T) := by rw [ENNReal.add_div, mul_div_assoc]
  rcases le_or_gt 1 κ with hκ1 | hκ1
  · exact hε1.trans (hκ1.trans le_self_add)
  · have hκtop : κ ≠ ⊤ := (hκ1.trans ENNReal.one_lt_top).ne
    have hgtop : G / T ≠ ⊤ := (hg1.trans_lt ENNReal.one_lt_top).ne
    have hκg_le_κ : κ * (G / T) ≤ κ := mul_le_of_le_one_right zero_le hg1
    have hκg_le_g : κ * (G / T) ≤ G / T := mul_le_of_le_one_left zero_le hκ1.le
    have hκgtop : κ * (G / T) ≠ ⊤ := ENNReal.mul_ne_top hκtop hgtop
    refine hmain.trans (le_of_eq ?_)
    rw [ENNReal.mul_sub fun _ _ => hκtop, mul_one, ENNReal.sub_mul fun _ _ => hgtop, one_mul,
      ← (ENNReal.cancel_of_ne hκgtop).add_tsub_assoc_of_le hκg_le_κ,
      ← (ENNReal.cancel_of_ne hκgtop).add_tsub_assoc_of_le hκg_le_g, add_comm]

/-- Summing over the members `x` of a set `A` the weight of the other members counts each member
`A.card - 1` times. -/
theorem _root_.Finset.sum_sum_erase {α : Type*} [DecidableEq α] (A : Finset α) (a : α → ℝ≥0) :
    ∑ x ∈ A, ∑ y ∈ A.erase x, a y = ((A.card - 1 : ℕ) : ℝ≥0) * ∑ y ∈ A, a y := by
  have h : ∀ x ∈ A, ∑ y ∈ A.erase x, a y + a x = ∑ y ∈ A, a y := fun x hx =>
    Finset.sum_erase_add A a hx
  have htot : ∑ x ∈ A, ∑ y ∈ A.erase x, a y + ∑ x ∈ A, a x = (A.card : ℝ≥0) * ∑ y ∈ A, a y := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · rw [Finset.card_eq_zero.mp h0]; simp
  · have hc : (A.card : ℝ≥0) = ((A.card - 1 : ℕ) : ℝ≥0) + 1 := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hpos]
    rw [hc, add_mul, one_mul] at htot
    exact add_right_cancel htot

/-- **The weighted count of one column.** Let `A` be the accepted values of a column, `H = |A|`. For
each accepted value `x`, a search that inspects every other accepted value with probability
`R / (H - 1)` and every rejected value with probability `R / H` has expected weight at most
`R / (H - 1)` times the other accepted weight plus `R / H` times the rejected weight. Summed over
the accepted values, this is at most `R` times the weight of the column. -/
theorem _root_.Finset.sum_filter_weight_le {α : Type*} [Fintype α] [DecidableEq α] (p : α → Prop)
    [DecidablePred p] (a : α → ℝ≥0) (R : ℝ≥0) :
    ∑ x ∈ Finset.univ.filter p,
        (R / (((Finset.univ.filter p).card - 1 : ℕ) : ℝ≥0) *
            ∑ y ∈ (Finset.univ.filter p).erase x, a y +
          R / ((Finset.univ.filter p).card : ℝ≥0) * ∑ y ∈ Finset.univ.filter (¬ p ·), a y)
      ≤ R * ∑ y, a y := by
  set A := Finset.univ.filter p with hA
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sum_erase, Finset.sum_const,
    nsmul_eq_mul, ← Finset.sum_filter_add_sum_filter_not Finset.univ p, mul_add]
  have key : ∀ R n : ℝ≥0, R / n * n ≤ R := fun R n => by
    rcases eq_or_ne n 0 with h | h
    · simp [h]
    · rw [div_mul_cancel₀ R h]
  refine add_le_add ?_ ?_
  · rw [← mul_assoc]
    exact mul_le_mul_left (key R _) _
  · calc (A.card : ℝ≥0) * (R / (A.card : ℝ≥0) * ∑ y ∈ Finset.univ.filter (¬ p ·), a y)
        = R / (A.card : ℝ≥0) * (A.card : ℝ≥0) * ∑ y ∈ Finset.univ.filter (¬ p ·), a y := by ring
      _ ≤ R * ∑ y ∈ Finset.univ.filter (¬ p ·), a y := mul_le_mul_left (key R _) _

/-- **The weighted count over all columns.** For every accepted challenge `c`, weigh the other
accepted challenges of its column at coordinate `j` by `R / (N - 1)` and the rejected ones by
`R / N`, where `N` is the number of accepted challenges of the column. Summed over the accepted
challenges, this is at most `R` times the total weight. -/
theorem sum_accept_column_weight_le [∀ j, DecidableEq (S j)] (j : ι)
    [Nonempty (S j)] (w : ((i : ι) → S i) → ℝ≥0) (R : ℝ≥0) :
    ∑ c, (if accept c then
        R / ((columnCount accept j c - 1 : ℕ) : ℝ≥0) *
            ∑ y ∈ (Finset.univ.filter fun y => accept (Function.update c j y)).erase (c j),
              w (Function.update c j y) +
          R / (columnCount accept j c : ℝ≥0) *
            ∑ y ∈ Finset.univ.filter (fun y => ¬ accept (Function.update c j y)),
              w (Function.update c j y)
      else 0) ≤ R * ∑ c, w c := by
  classical
  obtain ⟨d⟩ := (inferInstance : Nonempty (S j))
  set reps : Finset ((i : ι) → S i) :=
    (Finset.univ : Finset ((i : ι) → S i)).image fun c => Function.update c j d with hreps
  have hmaps : ∀ c ∈ (Finset.univ : Finset ((i : ι) → S i)), Function.update c j d ∈ reps :=
    fun c _ => Finset.mem_image_of_mem _ (Finset.mem_univ c)
  have hrj : ∀ r ∈ reps, r j = d := by
    rintro r hr
    obtain ⟨c₀, -, rfl⟩ := Finset.mem_image.mp hr
    simp
  -- the weight of a column is the weight of its refillings
  have hfib : ∀ (g : ((i : ι) → S i) → ℝ≥0) (r : (i : ι) → S i), r ∈ reps →
      ∑ c ∈ (Finset.univ : Finset ((i : ι) → S i)).filter (fun c => Function.update c j d = r),
        g c = ∑ x : S j, g (Function.update r j x) := by
    intro g r hr
    rw [filter_update_eq_image (hrj r hr),
      Finset.sum_image fun x _ y _ h => Function.update_injective r j h]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.sum_fiberwise_of_maps_to hmaps,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  rw [hfib _ r hr, hfib _ r hr]
  simp only [Function.update_idem, columnCount_update]
  rw [← Finset.sum_filter]
  have hcol : columnCount accept j r =
      (Finset.univ.filter fun y => accept (Function.update r j y)).card := rfl
  rw [hcol]
  simp only [Function.update_self]
  exact Finset.sum_filter_weight_le (fun y => accept (Function.update r j y))
    (fun y => w (Function.update r j y)) R

end ColumnCount

/-! ## Union bounds for one alphabet and one threshold -/

section Homogeneous

variable {ι S : Type*} [DecidableEq ι] [Fintype ι] [Fintype S] {accept : (ι → S) → Prop}
  [DecidablePred accept]

/-- The union-bound counting inequality used in Lemma 7.1: scaled by `Fintype.card S`, the
accepting challenges that fail somewhere exceed those that succeed everywhere by at most
`ℓ * (k - 1) * |ι → S|`.

Dividing through by `Fintype.card S * Fintype.card (ι → S)` turns this into the paper's
`ε - ℓ * (k - 1) / N`. -/
theorem card_mul_card_filter_accept_le [Nonempty S] (k : ℕ) :
    Fintype.card S * (Finset.univ.filter fun c : ι → S => accept c).card
      ≤ Fintype.card S * (Finset.univ.filter fun c : ι → S =>
            accept c ∧ ∀ j, k ≤ columnCount accept j c).card
          + Fintype.card ι * ((k - 1) * Fintype.card (ι → S)) := by
  classical
  -- Every accepting challenge either succeeds in every coordinate or fails in some coordinate.
  have hcover : (Finset.univ.filter fun c : ι → S => accept c) ⊆
      (Finset.univ.filter fun c : ι → S => accept c ∧ ∀ j, k ≤ columnCount accept j c) ∪
        Finset.univ.biUnion fun j =>
          Finset.univ.filter fun c : ι → S => accept c ∧ columnCount accept j c < k := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    by_cases hall : ∀ j, k ≤ columnCount accept j c
    · exact Finset.mem_union_left _ (by simp [hc, hall])
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp [hc, hj]⟩)
  have hcard : (Finset.univ.filter fun c : ι → S => accept c).card ≤
      (Finset.univ.filter fun c : ι → S =>
          accept c ∧ ∀ j, k ≤ columnCount accept j c).card
        + ∑ j : ι, (Finset.univ.filter fun c : ι → S =>
            accept c ∧ columnCount accept j c < k).card :=
    le_trans (Finset.card_le_card hcover)
      (le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add_left Finset.card_biUnion_le _))
  calc Fintype.card S * (Finset.univ.filter fun c : ι → S => accept c).card
      ≤ Fintype.card S * ((Finset.univ.filter fun c : ι → S =>
            accept c ∧ ∀ j, k ≤ columnCount accept j c).card
          + ∑ j : ι, (Finset.univ.filter fun c : ι → S =>
              accept c ∧ columnCount accept j c < k).card) := Nat.mul_le_mul_left _ hcard
    _ = Fintype.card S * (Finset.univ.filter fun c : ι → S =>
            accept c ∧ ∀ j, k ≤ columnCount accept j c).card
          + ∑ j : ι, Fintype.card S * (Finset.univ.filter fun c : ι → S =>
              accept c ∧ columnCount accept j c < k).card := by
        rw [Nat.mul_add, Finset.mul_sum]
    _ ≤ Fintype.card S * (Finset.univ.filter fun c : ι → S =>
            accept c ∧ ∀ j, k ≤ columnCount accept j c).card
          + ∑ _j : ι, (k - 1) * Fintype.card (ι → S) :=
        Nat.add_le_add_left
          (Finset.sum_le_sum fun j _ => card_mul_card_filter_columnCount_lt (S := fun _ => S) j k) _
    _ = _ := by rw [Finset.sum_const_nat (m := (k - 1) * Fintype.card (ι → S)) fun _ _ => rfl,
        Finset.card_univ]

/-- The union bound over a *chosen* set of coordinates, with the refined column bound.

`card_mul_card_filter_accept_le` is the case `T = Finset.univ` with each column count relaxed to
the whole space. §8 of Fenzi–Moghaddas–Nguyen instead takes `T` to be the coordinates of one
block, because there the success condition ranges only over those. -/
theorem card_mul_card_filter_accept_le_sum [Nonempty S] (k : ℕ) (T : Finset ι) :
    (Fintype.card S : ℝ≥0∞) * (Finset.univ.filter fun c : ι → S => accept c).card
      ≤ (Fintype.card S : ℝ≥0∞) * (Finset.univ.filter fun c : ι → S =>
            accept c ∧ ∀ j ∈ T, k ≤ columnCount accept j c).card
          + ∑ j ∈ T, ((k - 1 : ℕ) : ℝ≥0∞) *
              (Finset.univ.filter fun c : ι → S => 0 < columnCount accept j c).card := by
  classical
  have hcover : (Finset.univ.filter fun c : ι → S => accept c) ⊆
      (Finset.univ.filter fun c : ι → S => accept c ∧ ∀ j ∈ T, k ≤ columnCount accept j c) ∪
        T.biUnion fun j =>
          Finset.univ.filter fun c : ι → S => accept c ∧ columnCount accept j c < k := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    by_cases hall : ∀ j ∈ T, k ≤ columnCount accept j c
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hall⟩)
    · push Not at hall
      obtain ⟨j, hjT, hj⟩ := hall
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j, hjT, by simp [hc, hj]⟩)
  have hcard : ((Finset.univ.filter fun c : ι → S => accept c).card : ℝ≥0∞) ≤
      ((Finset.univ.filter fun c : ι → S =>
          accept c ∧ ∀ j ∈ T, k ≤ columnCount accept j c).card : ℝ≥0∞)
        + ∑ j ∈ T, ((Finset.univ.filter fun c : ι → S =>
            accept c ∧ columnCount accept j c < k).card : ℝ≥0∞) := by
    rw [← Nat.cast_sum, ← Nat.cast_add]
    exact_mod_cast le_trans (Finset.card_le_card hcover)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _))
  calc (Fintype.card S : ℝ≥0∞) * (Finset.univ.filter fun c : ι → S => accept c).card
      ≤ (Fintype.card S : ℝ≥0∞) * (((Finset.univ.filter fun c : ι → S =>
            accept c ∧ ∀ j ∈ T, k ≤ columnCount accept j c).card : ℝ≥0∞)
          + ∑ j ∈ T, ((Finset.univ.filter fun c : ι → S =>
              accept c ∧ columnCount accept j c < k).card : ℝ≥0∞)) := mul_le_mul' le_rfl hcard
    _ = (Fintype.card S : ℝ≥0∞) * ((Finset.univ.filter fun c : ι → S =>
            accept c ∧ ∀ j ∈ T, k ≤ columnCount accept j c).card : ℝ≥0∞)
          + ∑ j ∈ T, (Fintype.card S : ℝ≥0∞) * ((Finset.univ.filter fun c : ι → S =>
              accept c ∧ columnCount accept j c < k).card : ℝ≥0∞) := by
        rw [mul_add, Finset.mul_sum]
    _ ≤ _ := add_le_add le_rfl
        (Finset.sum_le_sum fun j _ => card_mul_card_filter_columnCount_lt_le (S := fun _ => S) j k)

/-- The table success bound used in Lemma 7.1, as a ratio of cardinalities.

Writing `ε` for the fraction of accepting challenges and `N = Fintype.card S`, the fraction of
challenges that both accept and have every column thick is at least `ε - ℓ * (k - 1) / N`.
Uniform sampling identifies each side with a probability, which is the only step left to the
probability layer. -/
theorem sub_div_le_div_card_filter [Nonempty S] (k : ℕ) :
    ((Finset.univ.filter fun c : ι → S => accept c).card : ℝ≥0∞) / Fintype.card (ι → S)
        - (Fintype.card ι : ℝ≥0∞) * (k - 1 : ℕ) / Fintype.card S
      ≤ ((Finset.univ.filter fun c : ι → S =>
            accept c ∧ ∀ j, k ≤ columnCount accept j c).card : ℝ≥0∞)
          / Fintype.card (ι → S) := by
  have hN : (Fintype.card S : ℝ≥0∞) ≠ 0 := by simp
  have hNtop : (Fintype.card S : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hT : (Fintype.card (ι → S) : ℝ≥0∞) ≠ 0 := by simp
  have hTtop : (Fintype.card (ι → S) : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hcN := ENNReal.mul_inv_cancel hN hNtop
  have hcT := ENNReal.mul_inv_cancel hT hTtop
  have hcast : (Fintype.card S : ℝ≥0∞) *
        ((Finset.univ.filter fun c : ι → S => accept c).card : ℝ≥0∞)
      ≤ (Fintype.card S : ℝ≥0∞) * ((Finset.univ.filter fun c : ι → S =>
            accept c ∧ ∀ j, k ≤ columnCount accept j c).card : ℝ≥0∞)
          + (Fintype.card ι : ℝ≥0∞) * ((k - 1 : ℕ) * Fintype.card (ι → S)) := by
    exact_mod_cast card_mul_card_filter_accept_le (accept := accept) k
  -- Scale the counting bound by `(N * |ι → S|)⁻¹`; both denominators then cancel.
  rw [tsub_le_iff_right, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  calc ((Finset.univ.filter fun c : ι → S => accept c).card : ℝ≥0∞) *
        ((Fintype.card (ι → S) : ℝ≥0∞))⁻¹
      = ((Fintype.card S : ℝ≥0∞) *
          ((Finset.univ.filter fun c : ι → S => accept c).card : ℝ≥0∞)) *
          (((Fintype.card S : ℝ≥0∞))⁻¹ * ((Fintype.card (ι → S) : ℝ≥0∞))⁻¹) := by
        rw [show ((Fintype.card S : ℝ≥0∞) *
              ((Finset.univ.filter fun c : ι → S => accept c).card : ℝ≥0∞)) *
              (((Fintype.card S : ℝ≥0∞))⁻¹ * ((Fintype.card (ι → S) : ℝ≥0∞))⁻¹)
            = ((Fintype.card S : ℝ≥0∞) * ((Fintype.card S : ℝ≥0∞))⁻¹) *
              (((Finset.univ.filter fun c : ι → S => accept c).card : ℝ≥0∞) *
                ((Fintype.card (ι → S) : ℝ≥0∞))⁻¹) from by ring, hcN, one_mul]
    _ ≤ ((Fintype.card S : ℝ≥0∞) * ((Finset.univ.filter fun c : ι → S =>
            accept c ∧ ∀ j, k ≤ columnCount accept j c).card : ℝ≥0∞)
          + (Fintype.card ι : ℝ≥0∞) * ((k - 1 : ℕ) * Fintype.card (ι → S))) *
          (((Fintype.card S : ℝ≥0∞))⁻¹ * ((Fintype.card (ι → S) : ℝ≥0∞))⁻¹) := by
        gcongr
    _ = _ := by
        rw [add_mul,
          show ((Fintype.card S : ℝ≥0∞) * ((Finset.univ.filter fun c : ι → S =>
                accept c ∧ ∀ j, k ≤ columnCount accept j c).card : ℝ≥0∞)) *
              (((Fintype.card S : ℝ≥0∞))⁻¹ * ((Fintype.card (ι → S) : ℝ≥0∞))⁻¹)
            = ((Fintype.card S : ℝ≥0∞) * ((Fintype.card S : ℝ≥0∞))⁻¹) *
              (((Finset.univ.filter fun c : ι → S =>
                  accept c ∧ ∀ j, k ≤ columnCount accept j c).card : ℝ≥0∞) *
                ((Fintype.card (ι → S) : ℝ≥0∞))⁻¹) from by ring,
          show ((Fintype.card ι : ℝ≥0∞) * ((k - 1 : ℕ) * Fintype.card (ι → S))) *
              (((Fintype.card S : ℝ≥0∞))⁻¹ * ((Fintype.card (ι → S) : ℝ≥0∞))⁻¹)
            = ((Fintype.card (ι → S) : ℝ≥0∞) * ((Fintype.card (ι → S) : ℝ≥0∞))⁻¹) *
              ((Fintype.card ι : ℝ≥0∞) * ((k - 1 : ℕ) : ℝ≥0∞) *
                ((Fintype.card S : ℝ≥0∞))⁻¹) from by ring,
          hcN, hcT, one_mul, one_mul]

/-- **The affine union bound.** Scaled by `Fintype.card S`, the accepting challenges exceed those
whose every column is thick by at most `ℓ * (k - 1)` times the challenges that are *not* of that
kind.

`card_mul_card_filter_accept_le` charges the whole space instead. Charging only the complement of
the successful set is what turns the bound `ε - ℓ (k - 1) / N ≤ p` into the affine form
`ε ≤ κ + (1 - κ) p`. -/
theorem card_mul_card_filter_accept_le_affine [Nonempty S] (k : ℕ) :
    (Fintype.card S : ℝ≥0∞) * (Finset.univ.filter fun c : ι → S => accept c).card
      ≤ (Fintype.card S : ℝ≥0∞) * (Finset.univ.filter fun c : ι → S =>
            accept c ∧ ∀ j, k ≤ columnCount accept j c).card
          + (Fintype.card ι : ℝ≥0∞) * ((k - 1 : ℕ) : ℝ≥0∞) *
            (Finset.univ.filter fun c : ι → S =>
              ¬ (accept c ∧ ∀ j, k ≤ columnCount accept j c)).card := by
  classical
  have h := card_filter_accept_le_affine_pi (accept := accept) (fun _ => k)
  have hN0 : (Fintype.card S : ℝ≥0∞) ≠ 0 := by simp
  have hNtop : (Fintype.card S : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hκ : (∑ _j : ι, ((k - 1 : ℕ) : ℝ≥0∞) / (Fintype.card S : ℝ≥0∞))
      = (Fintype.card ι : ℝ≥0∞) * ((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card S := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
  rw [hκ] at h
  refine (mul_le_mul' le_rfl h).trans (le_of_eq ?_)
  rw [mul_add, ← mul_assoc, ENNReal.mul_div_cancel hN0 hNtop]

/-- **The affine table bound** of Lemma 7.1. Write `ε` for the fraction of accepting challenges,
`p` for the fraction that accept and have every column thick, and `κ = ℓ (k - 1) / N` with
`N = Fintype.card S`. Then `ε ≤ κ + (1 - κ) p`.

This is the success form of a black-box finder contract, and it is stronger than
`sub_div_le_div_card_filter`'s `ε - κ ≤ p`. Charging the sparse columns only against the
challenges outside the successful set (`card_mul_card_filter_accept_le_affine`) gives
`ε ≤ p + κ (1 - p)`, which is `κ + (1 - κ) p` when `κ ≤ 1`; when `κ ≥ 1` the bound holds
because `ε ≤ 1`. -/
theorem div_card_filter_le_affine [Nonempty S] (k : ℕ) :
    ((Finset.univ.filter fun c : ι → S => accept c).card : ℝ≥0∞) / Fintype.card (ι → S)
      ≤ (Fintype.card ι : ℝ≥0∞) * (k - 1 : ℕ) / Fintype.card S
        + (1 - (Fintype.card ι : ℝ≥0∞) * (k - 1 : ℕ) / Fintype.card S)
          * (((Finset.univ.filter fun c : ι → S =>
              accept c ∧ ∀ j, k ≤ columnCount accept j c).card : ℝ≥0∞)
            / Fintype.card (ι → S)) := by
  have h := div_card_filter_le_affine_pi (accept := accept) (fun _ => k)
  have hκ : (∑ _j : ι, ((k - 1 : ℕ) : ℝ≥0∞) / (Fintype.card S : ℝ≥0∞))
      = (Fintype.card ι : ℝ≥0∞) * (k - 1 : ℕ) / Fintype.card S := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
  rw [hκ] at h
  exact h

end Homogeneous

/-! ## The worked example of Fenzi–Moghaddas–Nguyen §2.9

`(0, 0, 0)` differs in, and only in, each coordinate from two other vectors of the displayed
seven-element set, so that set lies in `SS(S, 3, 3)`. -/

section Example

private def centre : Fin 3 → Fin 7 := ![0, 0, 0]

private def replacements : Fin 3 → Finset (Fin 7) := ![{2, 3}, {1, 2}, {5, 4}]

example : coordFamily centre replacements =
    {![2, 0, 0], ![0, 1, 0], ![0, 0, 0], ![0, 0, 5], ![0, 0, 4], ![0, 2, 0], ![3, 0, 0]} := by
  decide

example : IsCoordSpecialSound 3 (coordFamily centre replacements) :=
  isCoordSpecialSound_coordFamily (by decide) (by decide)

example : (coordFamily centre replacements).card = 7 := by decide

example : (coordFamily centre replacements).card = Fintype.card (Fin 3) * (3 - 1) + 1 :=
  card_coordFamily (by decide) (by decide)

end Example

end CoordinateWise
