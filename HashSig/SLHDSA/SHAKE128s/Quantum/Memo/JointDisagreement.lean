/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Hybrid
public import VCVio.Quantum.Comp.HistoryEventHybrid
public import VCVio.Quantum.Comp.StopBeforeQuery
import HashSig.SLHDSA.SHAKE128s.Quantum.Randomizer.Domain
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Hybrid
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.AverageHybrid
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.ArrivalBudget
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.RankPrefix

/-!
# Joint canonical and memo disagreement

An unavailable graph value can affect only an input beginning with the public seed.
On admissible setups, a change to the memo slice affects only inputs with another
prefix. Both charges use the unstopped open reference, so each part of its query
weight pays one inverse digest cardinality.
-/

public section

open ProbabilityTheory.UniformTable

open scoped BigOperators ComplexOrder ENNReal Kronecker

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open SLHDSA.SHAKE128s.CanonicalGraph RandomizerGate
open Quantum Matrix

private theorem sub_kronecker_one {X : Type*} (U V : Matrix X X ℂ) :
    U ⊗ₖ (1 : Matrix Unit Unit ℂ) - V ⊗ₖ (1 : Matrix Unit Unit ℂ) =
      (U - V) ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
  ext a b
  simp [kroneckerMap_apply]

/-- Every address named by the hidden-cell locator begins with the public seed. -/
private theorem seed_prefix_of_locateGuess {publicSeed : Digest} {input : Bytes}
    {i : Node} {v : Digest}
    (h : locateGuess publicSeed input = some (i, v)) :
    input.take n = bytesBE n publicSeed := by
  classical
  unfold locateGuess at h
  cases hnode : CanonicalAvailability.locate publicSeed input with
  | none => simp [hnode] at h
  | some node =>
    rw [hnode, Option.bind_some] at h
    split at h
    next hexists =>
      rw [← hexists.choose_spec]
      unfold CanonicalAvailability.inputOf Hashing.tweakableInput
      rw [List.append_assoc, List.take_left' (length_bytesBE n publicSeed)]
    next _ => simp at h

/-- A patched slice with a different key begins with a different seed block. -/
private theorem not_seed_prefix_of_randomizerInput {publicSeed key : Digest}
    (hne : key ≠ publicSeed) (suffix : Bytes) :
    (Hashing.randomizerInput key publicSeed suffix).take n ≠ bytesBE n publicSeed := by
  unfold Hashing.randomizerInput
  rw [List.append_assoc, List.take_left' (length_bytesBE n key)]
  exact fun h => hne (bytesBE_injective n h)

/-- Two query supports with complementary public address domains share one inverse-size
allowance. The first incidence estimate is over labels. The second has one possible key
per point and uses the same dominating reference weight. -/
private theorem expect_twoBlock_weight_le {C K X : Type*} [Fintype C] [Fintype K] [Nonempty K]
    [Fintype X] (P : X → Prop) [DecidablePred P] (hit : C → X → Prop)
    [∀ c, DecidablePred (hit c)] (keyOf : X → K) [DecidableEq K]
    (base : C → X → ℝ) (stopped : C → K → X → ℝ)
    (hit_inside : ∀ c x, hit c x → P x)
    (dominated : ∀ c k x, stopped c k x ≤ base c x)
    (hidden : (𝔼 c, ∑ x, if hit c x then base c x else 0) ≤
      (𝔼 c, ∑ x, if P x then base c x else 0) / Fintype.card K) :
    (𝔼 c, 𝔼 k, ∑ x, if hit c x ∨ (¬ P x ∧ keyOf x = k) then stopped c k x else 0) ≤
      (𝔼 c, ∑ x, base c x) / Fintype.card K := by
  classical
  have identity (c : C) (x : X) :
      (𝔼 k, if hit c x ∨ (¬ P x ∧ keyOf x = k) then base c x else 0) =
        (if hit c x then base c x else 0) +
          (if P x then 0 else base c x) / Fintype.card K := by
    by_cases hp : P x
    · by_cases hh : hit c x <;> simp [hp, hh]
    · have hh : ¬ hit c x := fun h => hp (hit_inside c x h)
      simp only [hp, hh, false_or, not_false_eq_true, true_and, ite_false, zero_add,
        Fintype.expect_eq_sum_div_card]
      rw [Finset.sum_eq_single (keyOf x)]
      · simp
      · intro k _ hk
        exact ite_eq_right (Ne.symm hk)
      · simp
  calc
    _ ≤ 𝔼 c, 𝔼 k, ∑ x, if hit c x ∨ (¬ P x ∧ keyOf x = k) then base c x else 0 := by
      gcongr with c _ k _ x _
      split_ifs
      · exact dominated _ _ _
      · exact le_rfl
    _ = (𝔼 c, ∑ x, if hit c x then base c x else 0) +
        (𝔼 c, ∑ x, if P x then 0 else base c x) / Fintype.card K := by
      have hx (c : C) :
          (𝔼 k, ∑ x, if hit c x ∨ (¬ P x ∧ keyOf x = k) then base c x else 0) =
          (∑ x, if hit c x then base c x else 0) +
            (∑ x, if P x then 0 else base c x) / Fintype.card K := by
        simp_rw [Finset.expect_sum_comm, identity, Finset.sum_add_distrib, ← Finset.sum_div]
      simp_rw [hx, Finset.expect_add_distrib, ← Finset.expect_div]
    _ ≤ (𝔼 c, ∑ x, if P x then base c x else 0) / Fintype.card K +
        (𝔼 c, ∑ x, if P x then 0 else base c x) / Fintype.card K :=
      add_le_add hidden le_rfl
    _ = _ := by
      rw [← add_div, ← Finset.expect_add_distrib]
      congr 1
      apply Finset.expect_congr rfl
      intro c _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hp : P x <;> simp [hp]

variable {X : Type} [Fintype X] [DecidableEq X]

private abbrev JointArrival (X : Type) [Fintype X] [DecidableEq X] :=
  QueryArrival (referenceSpec X) (List HashOutput)

private def seedPrefix (seed : Digest) (address : X → Bytes) (p : X) : Prop :=
  (address p).take n = bytesBE n seed

private def hiddenPoint (setup : Setup) (address : X → Bytes)
    (a : JointArrival X) (p : X) : Prop :=
  UnopenedMatch (opened setup a.history) setup.table.1
    (locateGuess setup.publicSeed (address p))

private theorem hiddenPoint_seedPrefix (setup : Setup) (address : X → Bytes)
    (a : JointArrival X) (p : X) (hit : hiddenPoint setup address a p) :
    seedPrefix setup.publicSeed address p := by
  obtain ⟨i, v, hlocate, _, _⟩ := hit
  exact seed_prefix_of_locateGuess hlocate

private def jointPoint (setup : Setup) (address : X → Bytes) (key : Digest)
    (a : JointArrival X) (p : X) : Prop :=
  hiddenPoint setup address a p ∨
    (¬ seedPrefix setup.publicSeed address p ∧ prfGuess (address p) = key)

open Classical in
/-- Diagonal query weight on either a hidden-value guess or the off-prefix PRF key. -/
private noncomputable def jointArrivalMass (setup : Setup) (address : X → Bytes) (key : Digest)
    (a : JointArrival X) (ρ : SubState (a.input × Unit)) : ℝ :=
  ∑ point, if jointPoint setup address key a point then arrivalWeight a ρ point else 0

private theorem jointArrivalMass_nonneg (setup : Setup) (address : X → Bytes)
    (key : Digest) (a : JointArrival X) (ρ : SubState (a.input × Unit)) :
    0 ≤ jointArrivalMass setup address key a ρ := by
  classical
  unfold jointArrivalMass
  exact Finset.sum_nonneg fun point _ => ite_nonneg (arrivalWeight_nonneg a ρ point) le_rfl

private theorem jointArrivalMass_le_trace (setup : Setup) (address : X → Bytes)
    (key : Digest) (a : JointArrival X) (ρ : SubState (a.input × Unit)) :
    jointArrivalMass setup address key a ρ ≤ ρ.matrix.trace.re := by
  classical
  unfold jointArrivalMass
  refine (Finset.sum_le_sum fun point _ => ?_).trans (sum_arrivalWeight_le a ρ)
  split_ifs
  · exact le_rfl
  · exact arrivalWeight_nonneg a ρ point

private theorem summable_jointArrivalMass {A : QReg}
    (setup : Setup) (address : X → Bytes) (key : Digest)
    (run : QuantumComp.ArrivalInstrument (spec := referenceSpec X)
      (H := List HashOutput) A (QReg.of Unit)) (initial : SubState (A × Unit)) :
    Summable (fun a => jointArrivalMass setup address key a (run.post initial a)) :=
  Summable.of_nonneg_of_le
    (fun a => jointArrivalMass_nonneg setup address key a _)
    (fun a => jointArrivalMass_le_trace setup address key a (run.post initial a))
    (run.isCPTNIFamily.summable_trace_re_apply initial.posSemidef)

/-- For the stopped runs, all slice keys average against the same unstopped reference.
Only the public-seed block contributes hidden-value guesses, while the other blocks
can name one PRF key. This gives a single inverse-digest factor per rank. -/
private theorem expect_jointArrivalMass_le
    (address : X → Bytes) (base : Bytes → HashOutput) (memo : Bytes → Digest)
    (seed : Digest) (padding : Padding) {L : LocalSig} (I : L.Interp)
    {Z : QReg → Type} {A : QReg} (x : PublicKey → QuantumComp L (referenceSpec X) Z A)
    (stop : Digest → (referenceSpec X).Port → List HashOutput → Bool)
    (served : List HashOutput) (initial : SubState (A × Unit)) (rank : ℕ) :
    let setup := fun c : Cells => (⟨seed, seed, (c, padding)⟩ : Setup)
    let stopped := fun c k => referencePrefix address base memo I (setup c)
      ((x (setup c).pk).stopBeforeQuery (fun _ _ h => h) (referenceLedger X) (stop k) served)
      served rank
    (𝔼 c : Cells, 𝔼 k : Digest, ∑' a : JointArrival X,
      jointArrivalMass (setup c) address k a ((stopped c k).post initial a)) ≤
      initial.matrix.trace.re / 2 ^ 128 := by
  classical
  intro setup stopped
  let original := fun c =>
    referencePrefix address base memo I (setup c) (x (setup c).pk) served rank
  let p : X → Prop := seedPrefix seed address
  let weight c k (a : JointArrival X) :=
    jointArrivalMass (setup c) address k a ((stopped c k).post initial a)
  have hs (c : Cells) (k : Digest) : Summable (weight c k) :=
    summable_jointArrivalMass (setup c) address k (stopped c k) initial
  have dominated (c : Cells) (k : Digest) (a : JointArrival X) (point : X) :
      arrivalWeight a ((stopped c k).post initial a) point ≤
      arrivalWeight a ((original c).post initial a) point := by
    have hd : ((original c).branch a initial.matrix -
        (stopped c k).branch a initial.matrix).PosSemidef := by
      unfold original stopped referencePrefix
      exact QuantumComp.rankPrefix_sub_stopBeforeQuery_posSemidef _ _ (stop k) _ _ _
        (referenceDirect X) (x (setup c).pk) served rank a initial.posSemidef
    unfold arrivalWeight
    simp only [DSubInstrument.matrix_post]
    apply Finset.sum_le_sum
    intro b _
    split_ifs
    · have h := (Complex.nonneg_iff.mp (hd.diag_nonneg (i := b))).1
      simpa only [Matrix.sub_apply, Complex.sub_re, sub_nonneg] using h
    · exact le_rfl
  have averaged (F : Finset (JointArrival X)) :
      (𝔼 c : Cells, 𝔼 k : Digest, ∑ a ∈ F, weight c k a) ≤
        initial.matrix.trace.re / 2 ^ 128 := by
    let w (c : Cells) (q : F × X) :=
      arrivalWeight q.1.val ((original c).post initial q.1.val) q.2
    let ws (c : Cells) (k : Digest) (q : F × X) :=
      arrivalWeight q.1.val ((stopped c k).post initial q.1.val) q.2
    let h (c : Cells) (q : F × X) := hiddenPoint (setup c) address q.1.val q.2
    have inside (c : Cells) (q : F × X) : h c q → p q.2 :=
      hiddenPoint_seedPrefix (setup c) address q.1.val q.2
    have incidence :
        (𝔼 c : Cells, ∑ q : F × X, if h c q then w c q else 0) ≤
        (𝔼 c : Cells, ∑ q : F × X, if p q.2 then w c q else 0) / Fintype.card Digest := by
      have raw := expect_referencePrefix_unopenedMatch_le address base memo I seed seed padding
        x served rank (fun a : F => a.val) initial
        (fun a state point => if p point then arrivalWeight a.val state point else 0)
        (fun a state point => ite_nonneg (arrivalWeight_nonneg a.val state point) le_rfl)
      have hr (c : Cells) (a : F) (point : X) :
          (if h c (a, point) then (if p point then w c (a, point) else 0) else 0) =
            if h c (a, point) then w c (a, point) else 0 := by
        by_cases hh : h c (a, point)
        · simp [hh, inside c (a, point) hh]
        · simp [hh]
      simp_rw [Fintype.sum_prod_type]
      change (𝔼 c : Cells, ∑ a : F, ∑ point : X, if h c (a, point) then w c (a, point) else 0) ≤ _
      change (𝔼 c : Cells, ∑ a : F, ∑ point : X,
        if h c (a, point) then (if p point then w c (a, point) else 0) else 0) ≤
          (𝔼 c : Cells, ∑ a : F, ∑ point : X, if p point then w c (a, point) else 0) /
            Fintype.card Digest at raw
      simp_rw [hr] at raw
      exact raw
    have joint := expect_twoBlock_weight_le (fun q : F × X => p q.2) h
      (fun q => prfGuess (address q.2)) w ws inside
      (fun c k q => dominated c k q.1.val q.2) incidence
    have hin :
        (𝔼 c : Cells, 𝔼 k : Digest, ∑ a ∈ F, weight c k a) =
          𝔼 c : Cells, 𝔼 k : Digest, ∑ q : F × X,
            if h c q ∨ (¬ p q.2 ∧ prfGuess (address q.2) = k) then ws c k q else 0 := by
      apply Finset.expect_congr rfl
      intro c _
      apply Finset.expect_congr rfl
      intro k _
      rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort]
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold weight jointArrivalMass
      refine Finset.sum_congr rfl fun point _ => ?_
      have hh : jointPoint (setup c) address k a.val point ↔
          h c (a, point) ∨ ¬ p (a, point).2 ∧ prfGuess (address (a, point).2) = k := Iff.rfl
      simp only [hh, ws]
    rw [hin]
    refine joint.trans ?_
    rw [show Fintype.card Digest = 2 ^ 128 from Fintype.card_bitVec _,
      Nat.cast_pow, Nat.cast_ofNat]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.expect_le Finset.univ_nonempty
    intro c _
    rw [Fintype.sum_prod_type]
    change (∑ a : F, ∑ point : X,
      arrivalWeight a.val ((original c).post initial a.val) point) ≤ _
    rw [F.sum_coe_sort (f := fun a => ∑ point : X,
      arrivalWeight a ((original c).post initial a) point)]
    refine (Finset.sum_le_sum fun a _ =>
      sum_arrivalWeight_le a ((original c).post initial a)).trans ?_
    simp only [DSubInstrument.matrix_post]
    exact (original c).sum_trace_re_le F initial.posSemidef
  have hprod :
      (𝔼 ck : Cells × Digest, ∑' a : JointArrival X, weight ck.1 ck.2 a) ≤
        initial.matrix.trace.re / 2 ^ 128 := by
    apply HiddenRelease.expect_tsum_le_of_finset (fun ck : Cells × Digest => weight ck.1 ck.2)
      (fun ck => hs ck.1 ck.2)
    intro F
    rw [← Finset.univ_product_univ, Finset.expect_product]
    exact averaged F
  rw [← Finset.univ_product_univ, Finset.expect_product] at hprod
  exact hprod

/-- The full patched table can differ from the unpatched open table only on the
two supports counted by the joint arrival observation. -/
private theorem reference_eq_full_patch_of_not_jointPoint
    (address : X → Bytes) (setup : Setup) (key : Digest) (hne : key ≠ setup.publicSeed)
    (base patched : Bytes → HashOutput)
    (agree : ∀ input, (¬ ∃ suffix, input = Hashing.randomizerInput key setup.publicSeed suffix) →
        patched input = base input)
    (a : JointArrival X) (point : X) (outside : ¬ jointPoint setup address key a point) :
    reference setup a.history base (address point) = full setup patched (address point) := by
  calc
    _ = full setup base (address point) := by
      by_contra h
      exact outside (Or.inl (unopenedMatch_of_reference_ne_full _ _ _ _ h))
    _ = _ := by
      have hb : patched (address point) = base (address point) := by
        apply agree
        intro format
        obtain ⟨suffix, hp⟩ := format
        have hPrefix : ¬ seedPrefix setup.publicSeed address point := by
          unfold seedPrefix
          rw [hp]
          exact not_seed_prefix_of_randomizerInput hne suffix
        exact outside (Or.inr ⟨hPrefix, hp ▸ prfGuess_randomizerInput key setup.publicSeed suffix⟩)
      simp only [full, hb]

open Classical in
private theorem jointArrivalMass_direct (setup : Setup) (address : X → Bytes) (key : Digest)
    (h : List HashOutput) (B E : QReg)
    (e : B ≃ (referenceSpec X).In (.inl ()) × E) (ρ : SubState (B × Unit)) :
    let a : JointArrival X := ⟨h, B, .inl (), E, e⟩
    jointArrivalMass setup address key a ρ =
      ∑ b : B × Unit,
        if jointPoint setup address key a (e b.1).1.1 then (ρ.matrix b b).re else 0 := by
  intro a
  let hit := jointPoint setup address key a
  calc
    _ = ∑ point : X, ∑ b : B × Unit,
        if (e b.1).1.1 = point ∧ hit point then (ρ.matrix b b).re else 0 := by
      unfold jointArrivalMass
      refine Finset.sum_congr rfl fun point _ => ?_
      change (if hit point then arrivalWeight a ρ point else 0) = _
      by_cases hp : hit point <;> simp [hp, arrivalWeight, arrivalAddress, a]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single (e b.1).1.1]
      · simp [hit]
      · intro point _ hp
        exact ite_eq_right (fun h => hp h.1.symm)
      · simp

open Classical in
/-- A common signing response lets the coupled direct Kraus difference charge only
the diagonal weight on the union of its two raw address supports. -/
private theorem arrival_jointKrausWeight_le (setup : Setup) (address : X → Bytes) (key : Digest)
    (hne : key ≠ setup.publicSeed) (base patched : Bytes → HashOutput)
    (agree : ∀ input, (¬ ∃ suffix, input = Hashing.randomizerInput key setup.publicSeed suffix) →
      patched input = base input)
    (sign : List HashOutput → Message → SigningResult)
    (a : JointArrival X) (ρ : SubState (a.input × Unit)) :
    QuantumRuntime.arrivalKrausWeight (D := QReg.of Unit)
      (fun h i r => tableKraus address (reference setup h base) (sign h) i r -
        tableKraus address (full setup patched) (sign h) i r) a ρ.matrix ≤
      4 * ENNReal.ofReal (jointArrivalMass setup address key a ρ) := by
  classical
  rcases a with ⟨h, B, i, E, e⟩
  cases i with
  | inl u =>
    cases u
    let f := fun p => ForsCoverage.bitsEquiv (reference setup h base (address p))
    let g := fun p => ForsCoverage.bitsEquiv (full setup patched (address p))
    let a : JointArrival X := ⟨h, B, .inl (), E, e⟩
    let S : Set X := {p | jointPoint setup address key a p}
    have hs : ∀ p ∉ S, f p = g p := by
      intro p hp
      exact congrArg ForsCoverage.bitsEquiv
        (reference_eq_full_patch_of_not_jointPoint address setup key hne base patched agree a p hp)
    simp only [QuantumRuntime.arrivalKrausWeight_eq]
    change (∑' _ : Unit, ENNReal.ofReal (MatrixMap.conj
      ((oracleUnitary f ⊗ₖ (1 : Matrix Unit Unit ℂ)) - (oracleUnitary g ⊗ₖ
        (1 : Matrix Unit Unit ℂ))) (QuantumRuntime.callInput e Unit ρ.matrix)).trace.re) ≤ _
    simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    rw [sub_kronecker_one, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    apply ENNReal.ofReal_le_ofReal
    refine (re_trace_oracle_disagreement_le f g S hs
      (QuantumRuntime.posSemidef_callInput e ρ.posSemidef)).trans_eq ?_
    have hsum := QuantumRuntime.sum_diag_callInput_indicator e
      {b : (X × ForsCoverage.DigestBits) × Unit | b.1.1 ∈ S} ρ.matrix
    exact congrArg ((4 : ℝ) * ·) (hsum.trans
      (jointArrivalMass_direct setup address key h B E e ρ).symm)
  | inr request =>
    have hop (r : SigningResult) :
        tableKraus address (reference setup h base) (sign h) (.inr request) r =
          tableKraus address (full setup patched) (sign h) (.inr request) r :=
      tableKraus_signing_eq address _ _ _ _ _
    have hzero : (∑' r : SigningResult,
        ENNReal.ofReal (MatrixMap.conj
          (tableKraus address (reference setup h base) (sign h) (.inr request) r -
            tableKraus address (full setup patched) (sign h) (.inr request) r)
          (QuantumRuntime.callInput e Unit ρ.matrix)).trace.re) = 0 := by
      simp only [hop, sub_self, MatrixMap.conj_zero, LinearMap.zero_apply, Matrix.trace_zero,
        Complex.zero_re, ENNReal.ofReal_zero, tsum_zero]
    simp only [QuantumRuntime.arrivalKrausWeight_eq]
    change (∑' r : SigningResult, ENNReal.ofReal (MatrixMap.conj
      (tableKraus address (reference setup h base) (sign h) (.inr request) r -
        tableKraus address (full setup patched) (sign h) (.inr request) r)
      (QuantumRuntime.callInput e Unit ρ.matrix)).trace.re) ≤ _
    rw [hzero]
    exact zero_le

open Classical in
/-- At each direct rank the joint hidden-value and memo hybrid has mean Kraus charge
at most four times the incoming trace divided by the digest cardinality. The masked
average only includes setup draws whose memo slice key differs from the public seed. -/
theorem joint_rankKrausWeight_average_le
    (address : X → Bytes) (base : Bytes → HashOutput) (patched : Digest → Bytes → HashOutput)
    (memo : Bytes → Digest) (seed : Digest) (padding : Padding)
    (agree : ∀ key input, (¬ ∃ suffix, input = Hashing.randomizerInput key seed suffix) →
      patched key input = base input)
    {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (x : PublicKey → QuantumComp L (referenceSpec X) Z A)
    (stop : Digest → (referenceSpec X).Port → List HashOutput → Bool)
    (served : List HashOutput) (initial : SubState (A × Unit)) (rank : ℕ)
    (eligible : Cells → Digest → Prop) (separated : ∀ c k, eligible c k → k ≠ seed) :
    let setup := fun c : Cells => (⟨seed, seed, (c, padding)⟩ : Setup)
    let cut := fun c k => (x (setup c).pk).stopBeforeQuery (fun _ _ h => h)
      (referenceLedger X) (stop k) served
    let steps := fun c h => (referenceRuntime address base memo (setup c) h).step
    let operators := fun c f h => tableKraus address f
      (signingResult memo (setup c) (reference (setup c) h base))
    let cost c k :=
      QuantumRuntime.rankKrausWeight I (referenceDirect X) (fun _ _ h => h)
        (referenceLedger X) (SubState.basis ()) (s₀ := steps c)
        (fun h i r => operators c (reference (setup c) h base) h i r -
          operators c (full (setup c) (patched k)) h i r) (cut c k) served initial.matrix rank
    (∑ c : Cells, (Fintype.card Cells : ℝ≥0∞)⁻¹ *
      ∑ k : Digest, (Fintype.card Digest : ℝ≥0∞)⁻¹ * (if eligible c k then cost c k else 0)) ≤
      4 * ENNReal.ofReal (initial.matrix.trace.re / 2 ^ 128) := by
  classical
  intro setup cut steps operators cost
  let stopped := fun c k => referencePrefix address base memo I (setup c) (cut c k) served rank
  let mass c k (a : JointArrival X) :=
    jointArrivalMass (setup c) address k a ((stopped c k).post initial a)
  let total c k := ∑' a, mass c k a
  have hm (c : Cells) (k : Digest) (a : JointArrival X) : 0 ≤ mass c k a :=
    jointArrivalMass_nonneg (setup c) address k a ((stopped c k).post initial a)
  have hs (c : Cells) (k : Digest) : Summable (mass c k) :=
    summable_jointArrivalMass (setup c) address k (stopped c k) initial
  have hcost (c : Cells) (k : Digest) :
      (if eligible c k then cost c k else 0) ≤ 4 * ENNReal.ofReal (total c k) := by
    by_cases h : eligible c k
    · rw [ite_eq_left h]
      unfold cost total
      rw [QuantumRuntime.rankKrausWeight_eq, DSubInstrument.branchWeight_eq_tsum]
      rw [ENNReal.ofReal_tsum_of_nonneg (hm c k) (hs c k), ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun a => ?_
      have hne : k ≠ (setup c).publicSeed := separated c k h
      exact arrival_jointKrausWeight_le (setup c) address k hne base (patched k) (agree k)
        (fun h => signingResult memo (setup c) (reference (setup c) h base))
        a ((stopped c k).post initial a)
    · rw [ite_eq_right h]
      exact bot_le
  have htotal (c : Cells) (k : Digest) : 0 ≤ total c k := tsum_nonneg (hm c k)
  have hmean :
      ENNReal.ofReal (𝔼 c : Cells, 𝔼 k : Digest, total c k) =
        ∑ c : Cells, (Fintype.card Cells : ℝ≥0∞)⁻¹ *
          ∑ k : Digest, (Fintype.card Digest : ℝ≥0∞)⁻¹ * ENNReal.ofReal (total c k) := by
    rw [ofReal_expect_eq_sum_mul _ (fun c => Finset.expect_nonneg (fun k _ => htotal c k))]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ofReal_expect_eq_sum_mul _ (htotal c)]
  calc
    _ ≤ ∑ c : Cells, (Fintype.card Cells : ℝ≥0∞)⁻¹ *
        ∑ k : Digest, (Fintype.card Digest : ℝ≥0∞)⁻¹ *
          (4 * ENNReal.ofReal (total c k)) := by
      gcongr with c _ k _
      exact hcost c k
    _ = 4 * ENNReal.ofReal (𝔼 c : Cells, 𝔼 k : Digest, total c k) := by
      rw [hmean]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      ac_rfl
    _ ≤ _ := by
      gcongr
      exact expect_jointArrivalMass_le address base memo seed padding I x stop served initial rank

/-! ## Stopped terminal events -/

open Classical in
/-- The square root of the full-table terminal event mass is bounded by the
open-table root mass plus `2q / 2^64`. The average ranges over graph labels and
memo slice keys selected by `eligible`. Both stopped runs use the same signing
responses and terminal event. -/
theorem rpow_inv_two_meanStoppedJointEvent_le {X : Type} [Fintype X] [DecidableEq X]
    (address : X → Bytes) (base : Bytes → HashOutput) (patched : Digest → Bytes → HashOutput)
    (memo : Bytes → Digest) (seed : Digest) (padding : Padding)
    (agree : ∀ key input, (¬ ∃ suffix, input = Hashing.randomizerInput key seed suffix) →
      patched key input = base input)
    {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (x : PublicKey → QuantumComp L (referenceSpec X) Z A)
    (stop : Digest → (referenceSpec X).Port → List HashOutput → Bool)
    (accept : Cells × Digest → List HashOutput × (Σ B, Z B ⊕ Unit) → Bool)
    (served : List HashOutput) (initial : SubState (A × Unit)) (q : ℕ)
    (cap : ∀ pk, (x pk).IsQueryBoundAt (.inl ()) q)
    (eligible : Cells → Digest → Prop) (separated : ∀ c k, eligible c k → k ≠ seed) :
    let setup := fun c : Cells => (⟨seed, seed, (c, padding)⟩ : Setup)
    let keyWeight := fun ck : Cells × Digest =>
      if eligible ck.1 ck.2 then
        (Fintype.card Cells : ℝ≥0∞)⁻¹ * (Fintype.card Digest : ℝ≥0∞)⁻¹
      else 0
    let openTable := fun (ck : Cells × Digest) h => reference (setup ck.1) h base
    let fullTable := fun (ck : Cells × Digest) (_ : List HashOutput) =>
      full (setup ck.1) (patched ck.2)
    let steps := fun f (ck : Cells × Digest) h =>
      (tableRuntime address (f ck h) (signingResult memo (setup ck.1) (openTable ck h))).step
    let cut := fun ck : Cells × Digest => (x (setup ck.1).pk).stopBeforeQuery (fun _ _ h => h)
      (referenceLedger X) (stop ck.2) served
    let mass := fun f (ck : Cells × Digest) =>
      QuantumComp.historyEventMass (fun _ _ h => h) (referenceLedger X) (QReg.of Unit)
        (fun o _ => (I o).frame Unit)
        (fun i E e h =>
          (QuantumRuntime.mk (QReg.of Unit) (SubState.basis ()) (steps f ck h)).queryStep i E e)
        (accept ck) (cut ck) served initial.matrix
    (∑' ck, keyWeight ck * mass fullTable ck) ^ (2⁻¹ : ℝ) ≤
      (∑' ck, keyWeight ck * mass openTable ck) ^ (2⁻¹ : ℝ) + 2 * (q : ℝ≥0∞) / 2 ^ 64 := by
  classical
  intro setup keyWeight openTable fullTable steps cut mass
  let operators (f : Cells × Digest → List HashOutput → Bytes → HashOutput)
      (ck : Cells × Digest) h :=
    tableKraus address (f ck h) (signingResult memo (setup ck.1) (openTable ck h))
  have kraus (f : Cells × Digest → List HashOutput → Bytes → HashOutput)
      (ck : Cells × Digest) h i r :
      (steps f ck h i).branch r = MatrixMap.conj (operators f ck h i r) :=
    tableRuntime_step_eq_kraus address _ _ i r
  have common (ck : Cells × Digest) h (i : (referenceSpec X).Port) r
      (hi : referenceDirect X i = false) :
      operators openTable ck h i r = operators fullTable ck h i r := by
    cases i with
    | inl u => simp [referenceDirect] at hi
    | inr request => exact tableKraus_signing_eq address _ _ _ request r
  have selects (i : (referenceSpec X).Port) : referenceDirect X i = true ↔ i = .inl () := by
    cases i with
    | inl u =>
      cases u
      simp [referenceDirect]
    | inr request => simp [referenceDirect]
  have rank (n : ℕ) :
      (∑' ck : Cells × Digest, keyWeight ck *
        QuantumRuntime.rankKrausWeight I (referenceDirect X) (fun _ _ h => h) (referenceLedger X)
          (SubState.basis ()) (s₀ := steps openTable ck)
          (fun h i r => operators openTable ck h i r - operators fullTable ck h i r)
          (cut ck) served initial.matrix n) ≤ (4 / 2 ^ 128 : ℝ≥0∞) := by
    have hkey (c : Cells) (k : Digest) (cost : ℝ≥0∞) :
        keyWeight (c, k) * cost =
          (Fintype.card Cells : ℝ≥0∞)⁻¹ * ((Fintype.card Digest : ℝ≥0∞)⁻¹ *
            (if eligible c k then cost else 0)) := by
      by_cases h : eligible c k <;> simp [keyWeight, h, mul_assoc]
    rw [tsum_fintype, Fintype.sum_prod_type]
    simp_rw [hkey]
    have bound := joint_rankKrausWeight_average_le address base patched memo seed padding agree I
      x stop served initial n eligible separated
    simp only [Finset.mul_sum] at bound
    refine bound.trans ?_
    calc
      _ ≤ 4 * ENNReal.ofReal (1 / 2 ^ 128) := by
        gcongr
        exact initial.trace_re_le_one
      _ = _ := by
        rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
          ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, div_eq_mul_inv, one_mul]
        exact (div_eq_mul_inv _ _).symm
  have root := QuantumRuntime.rpow_inv_two_meanHistoryEventMass_le I (referenceDirect X)
    (fun _ _ h => h) (referenceLedger X) (SubState.basis ()) keyWeight
    (kraus openTable) (kraus fullTable) common accept cut served initial.posSemidef
    (.inl ()) selects q (fun ck => (cap _).stopBeforeQuery _ _ (stop ck.2) served) _ rank
  have charge : (4 / 2 ^ 128 : ℝ≥0∞) = (2 / 2 ^ 64 : ℝ≥0∞) ^ (2 : ℕ) := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num
  have chargeRoot : (4 / 2 ^ 128 : ℝ≥0∞) ^ (2⁻¹ : ℝ) = 2 / 2 ^ 64 := by
    rw [charge, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [chargeRoot] at root
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm] using root


end SLHDSA.SHAKE128s.CanonicalOverlay
