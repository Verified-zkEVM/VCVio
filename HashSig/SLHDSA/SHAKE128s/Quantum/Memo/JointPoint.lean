/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.ArrivalBudget
public import HashSig.SLHDSA.SHAKE128s.Quantum.Randomizer.Gate
public import HashSig.SLHDSA.SHAKE128s.Proof.CanonicalGraph.Parsing
public import HashSig.SLHDSA.SHAKE128s.Proof.AddressBounds
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.ArrivalBudget
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay

/-!
# Joint hidden-value and memo-key query points

A direct-query address is a *joint point* for a setup, a served history and a memo slice key
when it either guesses a graph value that the history has not opened, or lies outside the
public-seed block and names that key as its PRF seed. The first kind only occurs inside the
public-seed block, so the two kinds occupy complementary address domains.

* `jointPoint` is the row predicate on direct-query addresses.
* `jointArrivalMass` is the incoming diagonal weight on joint points at one query arrival,
  evaluated at the arrival's history. The runtime register `D` is arbitrary, so the same mass
  applies to table runtimes and to runtimes with a database register.
  `jointArrivalMass_direct` writes it as a sum over the incoming basis states of a direct call.
* `expect_twoBlock_weight_le` averages such a two-block support over graph labels and keys,
  charging one inverse key cardinality against a dominating reference weight.
  `expect_twoBlock_rows_le` charges hidden guesses against a mask and key guesses against a
  disjoint region, row by row.
* `framedJointPoint` keeps the key part only on inputs whose byte after the first two digest
  blocks is zero (`frameByte`), as on every pure-mode `PRF_msg` input; `framedChargeRow` is the
  support of the framed joint points over all keys and histories.
* `structuralRow`, `keyRow` and `messageRow` split the direct-query rows of a public key into
  three disjoint classes. The framed support meets the message rows only when the public root has
  a zero leading byte (`rootFrame`).
* `pointArrivalMass` is the incoming diagonal weight on any history-dependent set of points.
-/

public section

open scoped BigOperators

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open SLHDSA.SHAKE128s.CanonicalGraph RandomizerGate
open Quantum

/-! ## Two-block averaging -/

/-- Two query supports share one inverse key cardinality: hidden guesses inside a mask, charged
against the mask, and a key region disjoint from the mask, where each point has one possible key.
Both incidences use the same dominating reference weight, and the charge is that weight on the
mask and the region. -/
theorem expect_twoBlock_rows_le {C K X : Type*} [Fintype C] [Fintype K] [Nonempty K]
    [Fintype X] (mask region : X → Prop) [DecidablePred mask] [DecidablePred region]
    (hit : C → X → Prop) [∀ c, DecidablePred (hit c)] (keyOf : X → K) [DecidableEq K]
    (base : C → X → ℝ) (stopped : C → K → X → ℝ)
    (hit_mask : ∀ c x, hit c x → mask x) (disjoint : ∀ x, mask x → ¬ region x)
    (dominated : ∀ c k x, stopped c k x ≤ base c x)
    (hidden : (𝔼 c, ∑ x, if hit c x then base c x else 0) ≤
      (𝔼 c, ∑ x, if mask x then base c x else 0) / Fintype.card K) :
    (𝔼 c, 𝔼 k, ∑ x, if hit c x ∨ (region x ∧ keyOf x = k) then stopped c k x else 0) ≤
      (𝔼 c, ∑ x, if mask x ∨ region x then base c x else 0) / Fintype.card K := by
  classical
  have identity (c : C) (x : X) :
      (𝔼 k, if hit c x ∨ (region x ∧ keyOf x = k) then base c x else 0) =
        (if hit c x then base c x else 0) +
          (if region x then base c x else 0) / Fintype.card K := by
    by_cases hr : region x
    · have hh : ¬ hit c x := fun h => disjoint x (hit_mask c x h) hr
      simp only [hr, hh, false_or, true_and, ite_true, ite_false, zero_add,
        Fintype.expect_eq_sum_div_card]
      rw [Finset.sum_eq_single (keyOf x)]
      · simp
      · intro k _ hk
        exact ite_eq_right (Ne.symm hk)
      · simp
    · by_cases hh : hit c x <;> simp [hr, hh]
  calc
    _ ≤ 𝔼 c, 𝔼 k, ∑ x, if hit c x ∨ (region x ∧ keyOf x = k) then base c x else 0 := by
      gcongr with c _ k _ x _
      split_ifs
      · exact dominated _ _ _
      · exact le_rfl
    _ = (𝔼 c, ∑ x, if hit c x then base c x else 0) +
        (𝔼 c, ∑ x, if region x then base c x else 0) / Fintype.card K := by
      have hx (c : C) :
          (𝔼 k, ∑ x, if hit c x ∨ (region x ∧ keyOf x = k) then base c x else 0) =
          (∑ x, if hit c x then base c x else 0) +
            (∑ x, if region x then base c x else 0) / Fintype.card K := by
        simp_rw [Finset.expect_sum_comm, identity, Finset.sum_add_distrib, ← Finset.sum_div]
      simp_rw [hx, Finset.expect_add_distrib, ← Finset.expect_div]
    _ ≤ (𝔼 c, ∑ x, if mask x then base c x else 0) / Fintype.card K +
        (𝔼 c, ∑ x, if region x then base c x else 0) / Fintype.card K :=
      add_le_add hidden le_rfl
    _ = _ := by
      rw [← add_div, ← Finset.expect_add_distrib]
      congr 1
      apply Finset.expect_congr rfl
      intro c _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hm : mask x
      · simp [hm, disjoint x hm]
      · by_cases hr : region x <;> simp [hm, hr]

/-- Two query supports with complementary public address domains share one inverse-size
allowance. The first incidence estimate is over labels. The second has one possible key
per point and uses the same dominating reference weight. -/
theorem expect_twoBlock_weight_le {C K X : Type*} [Fintype C] [Fintype K] [Nonempty K]
    [Fintype X] (P : X → Prop) [DecidablePred P] (hit : C → X → Prop)
    [∀ c, DecidablePred (hit c)] (keyOf : X → K) [DecidableEq K]
    (base : C → X → ℝ) (stopped : C → K → X → ℝ)
    (hit_inside : ∀ c x, hit c x → P x)
    (dominated : ∀ c k x, stopped c k x ≤ base c x)
    (hidden : (𝔼 c, ∑ x, if hit c x then base c x else 0) ≤
      (𝔼 c, ∑ x, if P x then base c x else 0) / Fintype.card K) :
    (𝔼 c, 𝔼 k, ∑ x, if hit c x ∨ (¬ P x ∧ keyOf x = k) then stopped c k x else 0) ≤
      (𝔼 c, ∑ x, base c x) / Fintype.card K := by
  refine (expect_twoBlock_rows_le P (fun x => ¬ P x) hit keyOf base stopped hit_inside
    (fun _ h hn => hn h) dominated hidden).trans_eq ?_
  simp only [em, ite_true]

/-! ## Joint points -/

variable {X : Type}

/-- The address of query point `p` begins with the seed block `seed`. -/
@[expose] def seedPrefix (seed : Digest) (address : X → Bytes) (p : X) : Prop :=
  (address p).take n = bytesBE n seed

/-- Every address named by the hidden-cell locator begins with the public seed. -/
private theorem seedPrefix_of_locateGuess {publicSeed : Digest} {address : X → Bytes} {p : X}
    {i : Node} {v : Digest}
    (h : locateGuess publicSeed (address p) = some (i, v)) :
    seedPrefix publicSeed address p := by
  classical
  unfold seedPrefix
  unfold locateGuess at h
  cases hnode : CanonicalAvailability.locate publicSeed (address p) with
  | none => simp [hnode] at h
  | some node =>
    rw [hnode, Option.bind_some] at h
    split at h
    next hexists =>
      rw [← hexists.choose_spec]
      unfold CanonicalAvailability.inputOf Hashing.tweakableInput
      rw [List.append_assoc, List.take_left' (length_bytesBE n publicSeed)]
    next _ => simp at h

/-- At query point `p`, the address guesses a graph value that the served history has
not opened. -/
@[expose] def hiddenPoint (setup : Setup) (address : X → Bytes) (served : List HashOutput)
    (p : X) : Prop :=
  HiddenRelease.UnopenedMatch (opened setup served) setup.table.1
    (locateGuess setup.publicSeed (address p))

/-- A hidden-value guess lies inside the public-seed block. -/
theorem seedPrefix_of_hiddenPoint (setup : Setup) (address : X → Bytes)
    (served : List HashOutput) (p : X) (hit : hiddenPoint setup address served p) :
    seedPrefix setup.publicSeed address p := by
  obtain ⟨i, v, hlocate, _, _⟩ := hit
  exact seedPrefix_of_locateGuess hlocate

/-- At query point `p`, the address is either a hidden-value guess against the served
history or, outside the public-seed block, an input whose PRF seed is `key`. -/
@[expose] def jointPoint (setup : Setup) (address : X → Bytes) (key : Digest)
    (served : List HashOutput) (p : X) : Prop :=
  hiddenPoint setup address served p ∨
    (¬ seedPrefix setup.publicSeed address p ∧ prfGuess (address p) = key)

/-! ## Framed joint points

Pure-mode signing frames every message as `0 ‖ |ctx| ‖ ctx ‖ M` (`Message.frame`), so each
`PRF_msg` input the signer issues has a zero byte right after its key and seed blocks
(`frameByte_randomizerInput`). A framed joint point keeps the key part of a joint point only on
such inputs. On an `H_msg` input of a public key, that byte is the leading byte of the public root
(`frameByte_messageInput_iff`). -/

/-- At query point `p`, the byte following the first two digest blocks of the address is zero. -/
@[expose] def frameByte (address : X → Bytes) (p : X) : Prop :=
  ((address p).drop (n + n)).head? = some 0

/-- The leading byte of the public root is zero. -/
@[expose] def rootFrame (pk : PublicKey) : Prop :=
  (bytesBE n pk.root).head? = some 0

/-- At query point `p`, the address is either a hidden-value guess against the served history
or, outside the public-seed block, a framed input whose PRF seed is `key`. -/
@[expose] def framedJointPoint (setup : Setup) (address : X → Bytes) (key : Digest)
    (served : List HashOutput) (p : X) : Prop :=
  hiddenPoint setup address served p ∨
    (¬ seedPrefix setup.publicSeed address p ∧ frameByte address p ∧ prfGuess (address p) = key)

/-- The byte after the key and seed blocks of a `PRF_msg` input leads its message. -/
theorem frameByte_randomizerInput (address : X → Bytes) (p : X) (prf seed : Digest)
    (message : Bytes) (h : address p = Hashing.randomizerInput prf seed message) :
    frameByte address p ↔ message.head? = some 0 := by
  have hlen : (bytesBE n prf ++ bytesBE n seed).length = n + n := by simp
  rw [frameByte, h, Hashing.randomizerInput, List.drop_left' hlen]

/-- A pure-mode framed message leads with a zero byte. -/
theorem head?_eq_of_frame_eq_some {request : Message} {frame : Bytes}
    (h : request.frame = some frame) : frame.head? = some 0 := by
  unfold Message.frame at h
  split at h
  · cases h
    rfl
  · cases h

/-- The byte after the randomizer and seed blocks of an `H_msg` input leads the public root. -/
theorem frameByte_messageInput_iff (address : X → Bytes) (p : X) (nonce : Digest)
    (pk : PublicKey) (message : Bytes) (h : address p = Hashing.messageInput nonce pk message) :
    frameByte address p ↔ rootFrame pk := by
  have hlen : (bytesBE n nonce ++ bytesBE n pk.seed).length = n + n := by simp
  have hne : bytesBE n pk.root ≠ [] := by
    rw [← List.length_pos_iff, length_bytesBE]
    decide
  rw [frameByte, h, Hashing.messageInput, List.append_assoc, List.drop_left' hlen,
    List.head?_append_of_ne_nil _ hne, rootFrame]

/-! ## Row classes

The direct-query rows of a public key fall into three pairwise disjoint classes
(`structuralRow_or_keyRow_or_messageRow`): rows that parse as the canonical input of a structural
node, `H_msg` inputs outside them, and the remaining rows. On a publicly separated key the second
class is exactly the `H_msg` inputs (`messageRow_iff_of_separated`). The support of the framed
joint charge (`framedChargeRow`) meets the message rows only when the public root has a zero
leading byte (`rootFrame_of_messageRow_of_framedChargeRow`), and the hidden-cell locator names
only structural rows (`structuralRow_of_locateGuess`). -/

/-- At query point `p`, the address parses as the canonical input of a structural node under the
public seed of `pk`. -/
@[expose] def structuralRow (pk : PublicKey) (address : X → Bytes) (p : X) : Prop :=
  (parseInput pk.seed (address p)).isSome

/-- At query point `p`, the address is an `H_msg` input of `pk` and not a structural row. -/
@[expose] def messageRow (pk : PublicKey) (address : X → Bytes) (p : X) : Prop :=
  (∃ nonce message, address p = Hashing.messageInput nonce pk message) ∧
    ¬ structuralRow pk address p

/-- At query point `p`, the address is neither a structural row nor an `H_msg` input of `pk`. -/
@[expose] def keyRow (pk : PublicKey) (address : X → Bytes) (p : X) : Prop :=
  ¬ structuralRow pk address p ∧
    ¬ ∃ nonce message, address p = Hashing.messageInput nonce pk message

/-- At query point `p`, the address is named by the hidden-cell locator under the public seed of
`pk`, or lies outside the public-seed block and has a zero frame byte: the support of the framed
joint points over all keys and histories. -/
@[expose] def framedChargeRow (pk : PublicKey) (address : X → Bytes) (p : X) : Prop :=
  (locateGuess pk.seed (address p)).isSome ∨ (¬ seedPrefix pk.seed address p ∧ frameByte address p)

/-- Every row is a structural row, a key row or a message row. -/
theorem structuralRow_or_keyRow_or_messageRow (pk : PublicKey) (address : X → Bytes) (p : X) :
    structuralRow pk address p ∨ keyRow pk address p ∨ messageRow pk address p := by
  by_cases hs : structuralRow pk address p
  · exact .inl hs
  · by_cases hm : ∃ nonce message, address p = Hashing.messageInput nonce pk message
    · exact .inr (.inr ⟨hm, hs⟩)
    · exact .inr (.inl ⟨hs, hm⟩)

/-- A structural row is not a key row. -/
theorem not_keyRow_of_structuralRow {pk : PublicKey} {address : X → Bytes} {p : X}
    (h : structuralRow pk address p) : ¬ keyRow pk address p :=
  fun hk => hk.1 h

/-- A structural row is not a message row. -/
theorem not_messageRow_of_structuralRow {pk : PublicKey} {address : X → Bytes} {p : X}
    (h : structuralRow pk address p) : ¬ messageRow pk address p :=
  fun hm => hm.2 h

/-- A message row is not a key row. -/
theorem not_keyRow_of_messageRow {pk : PublicKey} {address : X → Bytes} {p : X}
    (h : messageRow pk address p) : ¬ keyRow pk address p :=
  fun hk => hk.2 h.1

open Classical in
/-- The three row classes split any row weight. -/
theorem ite_structuralRow_add_ite_keyRow_add_ite_messageRow {M : Type*} [AddCommMonoid M]
    (pk : PublicKey) (address : X → Bytes) (p : X) (w : M) :
    ((if structuralRow pk address p then w else 0) + (if keyRow pk address p then w else 0) +
      if messageRow pk address p then w else 0) = w := by
  rcases structuralRow_or_keyRow_or_messageRow pk address p with h | h | h
  · simp [h, not_keyRow_of_structuralRow h, not_messageRow_of_structuralRow h]
  · have hm : ¬ messageRow pk address p := fun hm => h.2 hm.1
    simp [h, h.1, hm]
  · simp [h, not_keyRow_of_messageRow h, h.2]

/-- On a publicly separated key, the message rows are exactly the `H_msg` inputs. -/
theorem messageRow_iff_of_separated {pk : PublicKey}
    (separated : ¬ HashSeparation.Possible (pk.seed, pk.root)) (address : X → Bytes) (p : X) :
    messageRow pk address p ↔
      ∃ nonce message, address p = Hashing.messageInput nonce pk message := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun hs => ?_⟩⟩
  obtain ⟨nonce, message, hm⟩ := h
  obtain ⟨parsed, hparse⟩ := Option.isSome_iff_exists.1 hs
  exact HashSeparation.message_tweakable_ne separated (withinBounds_structural parsed.parent)
    (hm.symm.trans (parseInput_sound hparse).symm)

/-- An address named by the hidden-cell locator is a structural row. -/
theorem structuralRow_of_locateGuess {pk : PublicKey} {address : X → Bytes} {p : X}
    {g : Node × Digest} (h : locateGuess pk.seed (address p) = some g) :
    structuralRow pk address p := by
  classical
  unfold locateGuess at h
  cases hnode : CanonicalAvailability.locate pk.seed (address p) with
  | none => simp [hnode] at h
  | some node =>
    rw [hnode, Option.bind_some] at h
    split at h
    next hexists =>
      obtain ⟨parsed, hparse, -⟩ := parseInput_canonical pk.seed (fun _ => hexists.choose)
        node.parent
      rw [structuralRow, ← hexists.choose_spec,
        CanonicalAvailability.inputOf_eq_canonicalInput pk.seed node (fun _ => hexists.choose),
        hparse]
      rfl
    next _ => simp at h

/-- The support of the framed charge meets the message rows only at a public root with a zero
leading byte. -/
theorem rootFrame_of_messageRow_of_framedChargeRow {pk : PublicKey} {address : X → Bytes} {p : X}
    (hm : messageRow pk address p) (hf : framedChargeRow pk address p) : rootFrame pk := by
  obtain ⟨⟨nonce, message, h⟩, hs⟩ := hm
  rcases hf with hl | ⟨-, hframe⟩
  · obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 hl
    exact absurd (structuralRow_of_locateGuess hg) hs
  · exact (frameByte_messageInput_iff address p nonce pk message h).1 hframe

/-- An address named by the hidden-cell locator lies outside the framed key region. -/
theorem not_frame_region_of_locateGuess {pk : PublicKey} {address : X → Bytes} {p : X}
    (h : (locateGuess pk.seed (address p)).isSome) :
    ¬ (¬ seedPrefix pk.seed address p ∧ frameByte address p) := by
  obtain ⟨⟨i, v⟩, hg⟩ := Option.isSome_iff_exists.1 h
  exact fun hr => hr.1 (seedPrefix_of_locateGuess hg)

/-! ## Joint arrival mass -/

variable [Fintype X] [DecidableEq X]

open Classical in
/-- Diagonal query weight, at the arrival's history, on the points selected by a predicate of the
history and the point. The runtime register `D` is not read. -/
@[expose] noncomputable def pointArrivalMass {D : Type*} [Fintype D]
    (point : List HashOutput → X → Prop) (a : QueryArrival (referenceSpec X) (List HashOutput))
    (ρ : SubState (a.input × D)) : ℝ :=
  ∑ p, if point a.history p then arrivalWeight a ρ p else 0

open Classical in
/-- Diagonal query weight, at the arrival's history, on either a hidden-value guess or the
off-prefix PRF key. The runtime register `D` is not read. -/
@[expose] noncomputable def jointArrivalMass {D : Type*} [Fintype D] (setup : Setup)
    (address : X → Bytes) (key : Digest) (a : QueryArrival (referenceSpec X) (List HashOutput))
    (ρ : SubState (a.input × D)) : ℝ :=
  ∑ point, if jointPoint setup address key a.history point then arrivalWeight a ρ point else 0

/-- Joint arrival mass is the point arrival mass of the joint points. -/
theorem jointArrivalMass_eq_pointArrivalMass {D : Type*} [Fintype D] (setup : Setup)
    (address : X → Bytes) (key : Digest) (a : QueryArrival (referenceSpec X) (List HashOutput))
    (ρ : SubState (a.input × D)) :
    jointArrivalMass setup address key a ρ =
      pointArrivalMass (jointPoint setup address key) a ρ := by
  unfold jointArrivalMass pointArrivalMass
  rfl

/-- Point arrival mass is nonnegative. -/
theorem pointArrivalMass_nonneg {D : Type*} [Fintype D] (point : List HashOutput → X → Prop)
    (a : QueryArrival (referenceSpec X) (List HashOutput)) (ρ : SubState (a.input × D)) :
    0 ≤ pointArrivalMass point a ρ := by
  classical
  unfold pointArrivalMass
  exact Finset.sum_nonneg fun p _ => ite_nonneg (arrivalWeight_nonneg a ρ p) le_rfl

/-- Point arrival mass is at most the trace of the incoming substate. -/
theorem pointArrivalMass_le_trace {D : Type*} [Fintype D] (point : List HashOutput → X → Prop)
    (a : QueryArrival (referenceSpec X) (List HashOutput)) (ρ : SubState (a.input × D)) :
    pointArrivalMass point a ρ ≤ ρ.matrix.trace.re := by
  classical
  unfold pointArrivalMass
  refine (Finset.sum_le_sum fun p _ => ?_).trans (sum_arrivalWeight_le a ρ)
  split_ifs
  · exact le_rfl
  · exact arrivalWeight_nonneg a ρ p

/-- Joint arrival mass is nonnegative. -/
theorem jointArrivalMass_nonneg {D : Type*} [Fintype D] (setup : Setup) (address : X → Bytes)
    (key : Digest) (a : QueryArrival (referenceSpec X) (List HashOutput))
    (ρ : SubState (a.input × D)) :
    0 ≤ jointArrivalMass setup address key a ρ := by
  rw [jointArrivalMass_eq_pointArrivalMass]
  exact pointArrivalMass_nonneg _ a ρ

/-- Joint arrival mass is at most the trace of the incoming substate. -/
theorem jointArrivalMass_le_trace {D : Type*} [Fintype D] (setup : Setup)
    (address : X → Bytes) (key : Digest) (a : QueryArrival (referenceSpec X) (List HashOutput))
    (ρ : SubState (a.input × D)) :
    jointArrivalMass setup address key a ρ ≤ ρ.matrix.trace.re := by
  rw [jointArrivalMass_eq_pointArrivalMass]
  exact pointArrivalMass_le_trace _ a ρ

open Classical in
/-- At a direct call, each incoming basis state exposes one address to the point test. -/
theorem pointArrivalMass_direct {D : Type*} [Fintype D] (point : List HashOutput → X → Prop)
    (h : List HashOutput) (B E : QReg)
    (e : B ≃ (referenceSpec X).In (.inl ()) × E) (ρ : SubState (B × D)) :
    pointArrivalMass point ⟨h, B, .inl (), E, e⟩ ρ =
      ∑ b : B × D, if point h (e b.1).1.1 then (ρ.matrix b b).re else 0 := by
  let a : QueryArrival (referenceSpec X) (List HashOutput) := ⟨h, B, .inl (), E, e⟩
  calc
    _ = ∑ p : X, ∑ b : B × D,
        if (e b.1).1.1 = p ∧ point h p then (ρ.matrix b b).re else 0 := by
      unfold pointArrivalMass
      refine Finset.sum_congr rfl fun p _ => ?_
      change (if point h p then arrivalWeight a ρ p else 0) = _
      by_cases hp : point h p <;> simp [hp, arrivalWeight, arrivalAddress, a]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single (e b.1).1.1]
      · simp
      · intro p _ hp
        exact ite_eq_right (fun h => hp h.1.symm)
      · simp

open Classical in
/-- At a direct call, each incoming basis state exposes one address to the joint-point test. -/
theorem jointArrivalMass_direct {D : Type*} [Fintype D] (setup : Setup) (address : X → Bytes)
    (key : Digest) (h : List HashOutput) (B E : QReg)
    (e : B ≃ (referenceSpec X).In (.inl ()) × E) (ρ : SubState (B × D)) :
    jointArrivalMass setup address key ⟨h, B, .inl (), E, e⟩ ρ =
      ∑ b : B × D, if jointPoint setup address key h (e b.1).1.1 then (ρ.matrix b b).re else 0 := by
  rw [jointArrivalMass_eq_pointArrivalMass]
  exact pointArrivalMass_direct _ h B E e ρ

/-- At a signing call, no point carries arrival mass. -/
theorem pointArrivalMass_inr {D : Type*} [Fintype D] (point : List HashOutput → X → Prop)
    (h : List HashOutput) (B : QReg) (request : Message) (E : QReg)
    (e : B ≃ (referenceSpec X).In (.inr request) × E) (ρ : SubState (B × D)) :
    pointArrivalMass point ⟨h, B, .inr request, E, e⟩ ρ = 0 := by
  classical
  unfold pointArrivalMass
  exact Finset.sum_eq_zero fun p _ => by simp [arrivalWeight, arrivalAddress]

/-- Over all arrivals of a prefix instrument, the point arrival masses of its incoming substates
are summable, for every runtime register `D`. -/
theorem summable_pointArrivalMass {A D : QReg} (point : List HashOutput → X → Prop)
    (run : QuantumComp.ArrivalInstrument (spec := referenceSpec X)
      (H := List HashOutput) A D) (initial : SubState (A × D)) :
    Summable (fun a => pointArrivalMass point a (run.post initial a)) :=
  Summable.of_nonneg_of_le
    (fun a => pointArrivalMass_nonneg point a _)
    (fun a => pointArrivalMass_le_trace point a (run.post initial a))
    (run.isCPTNIFamily.summable_trace_re_apply initial.posSemidef)

/-- Over all arrivals of a prefix instrument, the joint arrival masses of its incoming
substates are summable, for every runtime register `D`. -/
theorem summable_jointArrivalMass {A D : QReg}
    (setup : Setup) (address : X → Bytes) (key : Digest)
    (run : QuantumComp.ArrivalInstrument (spec := referenceSpec X)
      (H := List HashOutput) A D) (initial : SubState (A × D)) :
    Summable (fun a => jointArrivalMass setup address key a (run.post initial a)) := by
  simp only [jointArrivalMass_eq_pointArrivalMass]
  exact summable_pointArrivalMass _ run initial

end SLHDSA.SHAKE128s.CanonicalOverlay
