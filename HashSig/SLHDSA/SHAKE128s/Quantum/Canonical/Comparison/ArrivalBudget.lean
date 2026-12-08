/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.RankPrefix
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.RankPrefix

/-!
# Unopened-match mass over all direct-query arrivals

The diagonal address marginal uses the incoming state of the complete port and its spectators.
A prefix instrument bounds the sum of the traces over all its distinct arrivals, even when
the program can branch over an infinite outcome type or stop before reaching the given rank.
-/

public section

open Quantum
open scoped BigOperators ComplexOrder Topology

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open CanonicalGraph

variable {X : Type} [Fintype X] [DecidableEq X]

private abbrev Arrival (X : Type) [Fintype X] [DecidableEq X] :=
  QueryArrival (referenceSpec X) (List HashOutput)

/-- Address exposed on an incoming basis state of a selected direct call. The runtime
register `D` is not read. -/
def arrivalAddress {D : Type*} (a : QueryArrival (referenceSpec X) (List HashOutput)) :
    a.input × D → Option X :=
  match a with
  | ⟨_, _, .inl _, _, e⟩ => fun j => some ((e j.1).1.1)
  | ⟨_, _, .inr _, _, _⟩ => fun _ => none

/-- Diagonal mass on one query address, summed over all answer and spectator basis states and
over the runtime register `D`, which is not read. -/
noncomputable def arrivalWeight {D : Type*} [Fintype D]
    (a : QueryArrival (referenceSpec X) (List HashOutput)) (ρ : SubState (a.input × D)) (x : X) :
    ℝ :=
  ∑ j, if arrivalAddress a j = some x then (ρ.matrix j j).re else 0

/-- Diagonal mass on one query address is nonnegative. -/
theorem arrivalWeight_nonneg {D : Type*} [Fintype D]
    (a : QueryArrival (referenceSpec X) (List HashOutput)) (ρ : SubState (a.input × D)) (x : X) :
    0 ≤ arrivalWeight a ρ x := by
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact (Complex.nonneg_iff.mp (ρ.posSemidef.diag_nonneg)).1
  · exact le_rfl

/-- The diagonal masses of all query addresses sum to at most the trace of the incoming
substate. -/
theorem sum_arrivalWeight_le {D : Type*} [Fintype D]
    (a : QueryArrival (referenceSpec X) (List HashOutput)) (ρ : SubState (a.input × D)) :
    ∑ x, arrivalWeight a ρ x ≤ ρ.matrix.trace.re := by
  classical
  simp only [arrivalWeight, Matrix.trace, Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  cases h : arrivalAddress a j with
  | none => simpa using (Complex.nonneg_iff.mp (ρ.posSemidef.diag_nonneg (i := j))).1
  | some x => simp

open Classical in
/-- Incoming diagonal weight on guesses of unopened cells at one arrival. -/
noncomputable def arrivalMatchWeight (address : X → Bytes) (setup : Setup)
    (a : QueryArrival (referenceSpec X) (List HashOutput))
    (ρ : SubState (a.input × Unit)) : ℝ :=
  ∑ point, if HiddenRelease.UnopenedMatch (opened setup a.history) setup.table.1
      (locateGuess setup.publicSeed (address point)) then arrivalWeight a ρ point else 0

/-- Unopened-match weight is nonnegative. -/
theorem arrivalMatchWeight_nonneg (address : X → Bytes) (setup : Setup)
    (a : QueryArrival (referenceSpec X) (List HashOutput)) (ρ : SubState (a.input × Unit)) :
    0 ≤ arrivalMatchWeight address setup a ρ := by
  classical
  exact Finset.sum_nonneg fun point _ => ite_nonneg (arrivalWeight_nonneg a ρ point) le_rfl

/-- Unopened-match weight is at most the arrival substate's trace. -/
theorem arrivalMatchWeight_le_trace (address : X → Bytes) (setup : Setup)
    (a : QueryArrival (referenceSpec X) (List HashOutput)) (ρ : SubState (a.input × Unit)) :
    arrivalMatchWeight address setup a ρ ≤ ρ.matrix.trace.re := by
  classical
  unfold arrivalMatchWeight
  refine (Finset.sum_le_sum fun point _ => ?_).trans (sum_arrivalWeight_le a ρ)
  split_ifs
  · exact le_rfl
  · exact arrivalWeight_nonneg a ρ point

open Classical in
/-- At a direct call, each incoming basis state exposes one address to the match test. -/
theorem arrivalMatchWeight_direct (address : X → Bytes) (setup : Setup)
    (served : List HashOutput) (B E : QReg)
    (e : B ≃ (referenceSpec X).In (.inl ()) × E) (ρ : SubState (B × Unit)) :
    let hit (point : X) := HiddenRelease.UnopenedMatch (opened setup served) setup.table.1
      (locateGuess setup.publicSeed (address point))
    arrivalMatchWeight address setup ⟨served, B, .inl (), E, e⟩ ρ =
      ∑ b : B × Unit, if hit (e b.1).1.1 then (ρ.matrix b b).re else 0 := by
  intro hit
  calc
    _ = ∑ point : X, ∑ b : B × Unit,
        if (e b.1).1.1 = point ∧ hit point then (ρ.matrix b b).re else 0 := by
      unfold arrivalMatchWeight
      refine Finset.sum_congr rfl fun point _ => ?_
      change (if hit point then arrivalWeight ⟨served, B, .inl (), E, e⟩ ρ point else 0) = _
      by_cases hp : hit point
      all_goals dsimp only [hit] at hp ⊢
      all_goals simp [hp, arrivalWeight, arrivalAddress]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single (e b.1).1.1]
      · simp
      · intro point _ hp
        exact ite_eq_right (fun h => hp h.1.symm)
      · simp

variable (address : X → Bytes) (base : Bytes → HashOutput) (memo : Bytes → Digest)
  {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
  (x : PublicKey → QuantumComp L (referenceSpec X) Z A)
  (served : List HashOutput) (initial : SubState (A × Unit))

open Classical in
/-- Physical unopened-match mass before the selected direct query. Every arrival is counted
once, including its actual trace. A path that has ended contributes zero. -/
noncomputable def directMatchMass (setup : Setup) (rank : ℕ) : ℝ :=
  ∑' a : QueryArrival (referenceSpec X) (List HashOutput), ∑ point,
    if HiddenRelease.UnopenedMatch (opened setup a.history) setup.table.1
        (locateGuess setup.publicSeed (address point)) then
      arrivalWeight a ((referencePrefix address base memo I setup (x setup.pk) served rank).post
        initial a) point else 0

/-- A direct rank's mass sums the unopened-match weight of each incoming substate. -/
theorem directMatchMass_eq_tsum_arrivalMatchWeight (setup : Setup) (rank : ℕ) :
    directMatchMass address base memo I x served initial setup rank =
      ∑' a : QueryArrival (referenceSpec X) (List HashOutput),
        arrivalMatchWeight address setup a
          ((referencePrefix address base memo I setup (x setup.pk) served rank).post
            initial a) := by
  unfold directMatchMass arrivalMatchWeight
  rfl

/-- The total unopened-match weight of a direct rank is nonnegative. -/
theorem directMatchMass_nonneg (setup : Setup) (rank : ℕ) :
    0 ≤ directMatchMass address base memo I x served initial setup rank := by
  rw [directMatchMass_eq_tsum_arrivalMatchWeight]
  exact tsum_nonneg fun a => arrivalMatchWeight_nonneg address setup a _

/-- Uniform graph cells give at most the input trace times the inverse digest cardinality
at each direct rank, summed over every classical history and incoming register. -/
theorem expect_directMatchMass_le (prf publicSeed : Digest) (padding : Padding) (rank : ℕ) :
    (𝔼 s : Cells, directMatchMass address base memo I x served initial
      ⟨prf, publicSeed, (s, padding)⟩ rank) ≤ initial.matrix.trace.re / 2 ^ 128 := by
  classical
  let setup := fun s : Cells => (⟨prf, publicSeed, (s, padding)⟩ : Setup)
  let runAt := fun s => referencePrefix address base memo I (setup s) (x (setup s).pk) served rank
  let mass := fun s (a : Arrival X) => arrivalWeight a ((runAt s).post initial a)
  let hit := fun s (a : Arrival X) =>
    arrivalMatchWeight address (setup s) a ((runAt s).post initial a)
  have htrace (s : Cells) (F : Finset (Arrival X)) :
      ∑ a ∈ F, ∑ point, mass s a point ≤ initial.matrix.trace.re :=
    (Finset.sum_le_sum fun a _ => sum_arrivalWeight_le a _).trans
      ((runAt s).sum_trace_re_le F initial.posSemidef)
  have summableHit (s : Cells) : Summable (hit s) :=
    Summable.of_nonneg_of_le (fun a => arrivalMatchWeight_nonneg address (setup s) a _)
      (fun a => arrivalMatchWeight_le_trace address (setup s) a _)
      ((runAt s).isCPTNIFamily.summable_trace_re_apply initial.posSemidef)
  have finiteBound (F : Finset (Arrival X)) :
      (𝔼 s : Cells, ∑ a ∈ F, hit s a) ≤ initial.matrix.trace.re / 2 ^ 128 := by
    have h := expect_referencePrefix_unopenedMatch_le address base memo I prf publicSeed padding
      x served rank (fun a : F => a.val) initial (fun a => arrivalWeight a.val)
      (fun a => arrivalWeight_nonneg a.val)
    have hc : Fintype.card Digest = 2 ^ 128 := Fintype.card_bitVec _
    change (𝔼 s, ∑ a : F, hit s a.val) ≤
      (𝔼 s, ∑ a : F, ∑ point, mass s a.val point) / Fintype.card Digest at h
    simp_rw [Finset.sum_coe_sort] at h
    refine h.trans ?_
    rw [hc, Nat.cast_pow, Nat.cast_ofNat]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.expect_le Finset.univ_nonempty
    intro s _
    simpa only [← Finset.sum_subtype F (fun _ => Iff.rfl) (fun a => ∑ point, mass s a point)]
      using htrace s F
  exact HiddenRelease.expect_tsum_le_of_finset hit summableHit finiteBound

/-- A syntactically exhausted direct port has zero unopened-match mass even when signing
calls can intervene at any point. -/
theorem directMatchMass_eq_zero_of_queryBound (setup : Setup) {q rank : ℕ}
    (bound : (x setup.pk).IsQueryBoundAt (.inl ()) q) (past : q ≤ rank) :
    directMatchMass address base memo I x served initial setup rank = 0 := by
  classical
  unfold directMatchMass referencePrefix
  rw [QuantumComp.rankPrefix_eq_fail_of_queryBoundAt (port := Sum.inl ()) (q := q)
    (selects := by rintro (⟨⟩ | msg) <;> simp [referenceDirect]) (bound := bound) (past := past)]
  simp [arrivalWeight, DSubInstrument.matrix_post, DSubInstrument.branch_fail]

/-- Over all natural ranks the expected sum of physical unopened-match weights costs at
most one inverse digest cardinality per allowed direct call. -/
theorem expect_total_directMatchMass_le (prf publicSeed : Digest) (padding : Padding) (q : ℕ)
    (bound : ∀ pk, (x pk).IsQueryBoundAt (.inl ()) q) :
    (𝔼 s : Cells, ∑' rank : ℕ, directMatchMass address base memo I x served initial
      ⟨prf, publicSeed, (s, padding)⟩ rank) ≤ q * (initial.matrix.trace.re / 2 ^ 128) := by
  classical
  let charge := fun (s : Cells) => directMatchMass address base memo I x served initial
    ⟨prf, publicSeed, (s, padding)⟩
  change (𝔼 s, ∑' r, charge s r) ≤ _
  have cutoff (s : Cells) : ∑' r, charge s r = ∑ r ∈ Finset.range q, charge s r := by
    apply tsum_eq_sum
    intro r hr
    exact directMatchMass_eq_zero_of_queryBound address base memo I x served initial _
      (bound _) (by simpa using hr)
  simp_rw [cutoff]
  rw [Finset.expect_sum_comm]
  simpa using Finset.sum_le_sum (s := Finset.range q) (fun r _ =>
    expect_directMatchMass_le address base memo I x served initial prf publicSeed padding r)

end SLHDSA.SHAKE128s.CanonicalOverlay
