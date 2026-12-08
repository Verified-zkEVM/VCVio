/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointProjectedAverage
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.ArrivalBudget
import all HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointPoint

/-!
# Framed incidence and row masses of the projected reference

The framed joint points (`framedJointPoint`) keep the key part of a joint point only on inputs
with a zero frame byte. Over uniformly sampled graph cells and memo slice keys, their arrival
masses in a stopped projected reference cost one inverse digest cardinality per unit of weight of
the unstopped reference on their support (`framedChargeRow`):

* `pointArrivalMass_stopBeforeQuery_le`: a stopped projected prefix is dominated, point by point,
  by the unstopped one.
* `expect_projectedFramedArrivalMass_le`: the hidden half is charged on the rows named by the
  hidden-cell locator, the key half on the framed rows outside the public-seed block, and the two
  supports are disjoint (`expect_twoBlock_rows_le`).

`projectedRowMass` is the weight that the direct arrivals of the projected reference put on a
class of rows, summed over all direct ranks. For a program making at most `q` direct calls, the
structural, key and message rows of a public key carry at most `q` in total
(`projectedRowMass_add_add_le`).

Exactly `2 ^ 120` digests have a zero leading byte (`card_filter_head?_bytesBE_eq_some_zero`), so
over uniformly sampled graph cells a charge paid only when the public root has a zero leading byte
(`rootFrame`) averages to a `2⁻⁸` fraction of itself (`sum_inv_card_mul_ite_rootFrame_mul_le`).
-/

public section

open Quantum Matrix SLHDSA.SHAKE128s.CanonicalGraph SLHDSA.SHAKE128s.ForsCoverage
open scoped ENNReal Kronecker ComplexOrder BigOperators

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumRuntime RandomizerGate

variable (D : Finset Bytes) {X : Type} [Fintype X] [DecidableEq X] (address : X → D)

/-! ## Stopped runs and the framed incidence -/

/-- At every arrival, the point arrival mass of a stopped projected prefix is at most that of the
unstopped one. -/
theorem pointArrivalMass_stopBeforeQuery_le (setup : Setup) (memo : Bytes → Digest)
    {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (x : QuantumComp L (referenceSpec X) Z A)
    (stop : (referenceSpec X).Port → List HashOutput → Bool) (served : List HashOutput)
    (initial : SubState (A × Database D DigestBits)) (rank : ℕ)
    (point : List HashOutput → X → Prop) (a : QueryArrival (referenceSpec X) (List HashOutput)) :
    pointArrivalMass point a ((projectedPrefix D address I (referenceDirect X) setup memo
        (x.stopBeforeQuery (fun _ _ h => h) (referenceLedger X) stop served) served rank).post
        initial a) ≤
      pointArrivalMass point a
        ((projectedPrefix D address I (referenceDirect X) setup memo x served rank).post initial a)
    := by
  classical
  have hd : ((projectedPrefix D address I (referenceDirect X) setup memo x served rank).branch a
      initial.matrix - (projectedPrefix D address I (referenceDirect X) setup memo
        (x.stopBeforeQuery (fun _ _ h => h) (referenceLedger X) stop served) served rank).branch a
          initial.matrix).PosSemidef := by
    unfold projectedPrefix
    exact QuantumComp.rankPrefix_sub_stopBeforeQuery_posSemidef _ _ stop _ _ _
      (referenceDirect X) x served rank a initial.posSemidef
  unfold pointArrivalMass arrivalWeight
  simp only [DSubInstrument.matrix_post]
  refine Finset.sum_le_sum fun p _ => ?_
  split_ifs
  · refine Finset.sum_le_sum fun b _ => ?_
    split_ifs
    · have h := (Complex.nonneg_iff.mp (hd.diag_nonneg (i := b))).1
      simpa only [Matrix.sub_apply, Complex.sub_re, sub_nonneg] using h
    · exact le_rfl
  · exact le_rfl

open Classical in
/-- **The framed incidence at one direct rank.** Over uniformly sampled graph cells and memo slice
keys, the framed joint arrival masses of the stopped projected reference at a direct rank are at
most the point arrival masses of the unstopped reference on the support of the framed joint
points (`framedChargeRow`), divided by the digest cardinality. The hidden half is charged on the
rows named by the locator (`expect_projectedPrefix_unopenedMatch_le`) and the key half on the
framed rows outside the public-seed block; the two are disjoint (`expect_twoBlock_rows_le`). -/
theorem expect_projectedFramedArrivalMass_le (memo : Bytes → Digest) (seed : Digest)
    (padding : Padding) {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (x : PublicKey → QuantumComp L (referenceSpec X) Z A)
    (stop : Digest → (referenceSpec X).Port → List HashOutput → Bool)
    (served : List HashOutput) (initial : SubState (A × Database D DigestBits)) (rank : ℕ) :
    let setup := fun c : Cells => (⟨seed, seed, (c, padding)⟩ : Setup)
    let address' : X → Bytes := fun p => (address p).1
    let original := fun c =>
      projectedPrefix D address I (referenceDirect X) (setup c) memo (x (setup c).pk) served rank
    let stopped := fun c k => projectedPrefix D address I (referenceDirect X) (setup c) memo
      ((x (setup c).pk).stopBeforeQuery (fun _ _ h => h) (referenceLedger X) (stop k) served)
      served rank
    (𝔼 c : Cells, 𝔼 k : Digest, ∑' a : QueryArrival (referenceSpec X) (List HashOutput),
      pointArrivalMass (framedJointPoint (setup c) address' k) a ((stopped c k).post initial a)) ≤
      (𝔼 c : Cells, ∑' a : QueryArrival (referenceSpec X) (List HashOutput),
        pointArrivalMass (fun _ => framedChargeRow (setup c).pk address') a
          ((original c).post initial a)) / 2 ^ 128 := by
  classical
  intro setup address' original stopped
  let mask : X → Prop := fun p => (locateGuess seed (address' p)).isSome
  let region : X → Prop := fun p => ¬ seedPrefix seed address' p ∧ frameByte address' p
  let weight c k (a : QueryArrival (referenceSpec X) (List HashOutput)) :=
    pointArrivalMass (framedJointPoint (setup c) address' k) a ((stopped c k).post initial a)
  let charge c (a : QueryArrival (referenceSpec X) (List HashOutput)) :=
    pointArrivalMass (fun _ => framedChargeRow (setup c).pk address') a
      ((original c).post initial a)
  have hs (c : Cells) (k : Digest) : Summable (weight c k) :=
    summable_pointArrivalMass _ (stopped c k) initial
  have hcs (c : Cells) : Summable (charge c) := summable_pointArrivalMass _ (original c) initial
  have averaged (F : Finset (QueryArrival (referenceSpec X) (List HashOutput))) :
      (𝔼 c : Cells, 𝔼 k : Digest, ∑ a ∈ F, weight c k a) ≤
        (𝔼 c : Cells, ∑' a, charge c a) / 2 ^ 128 := by
    let w (c : Cells) (q : F × X) :=
      arrivalWeight q.1.val ((original c).post initial q.1.val) q.2
    let ws (c : Cells) (k : Digest) (q : F × X) :=
      arrivalWeight q.1.val ((stopped c k).post initial q.1.val) q.2
    let h (c : Cells) (q : F × X) := hiddenPoint (setup c) address' q.1.val.history q.2
    have inside (c : Cells) (q : F × X) : h c q → mask q.2 := by
      rintro ⟨i, v, hlocate, -, -⟩
      exact Option.isSome_iff_exists.2 ⟨_, hlocate⟩
    have disjoint (q : F × X) : mask q.2 → ¬ region q.2 :=
      not_frame_region_of_locateGuess (pk := (setup default).pk)
    have dominated (c : Cells) (k : Digest) (q : F × X) : ws c k q ≤ w c q := by
      have hpm := pointArrivalMass_stopBeforeQuery_le D address (setup c) memo I (x (setup c).pk)
        (stop k) served initial rank (fun _ p => p = q.2) q.1.val
      simpa [pointArrivalMass, Finset.sum_ite_eq'] using hpm
    have incidence :
        (𝔼 c : Cells, ∑ q : F × X, if h c q then w c q else 0) ≤
        (𝔼 c : Cells, ∑ q : F × X, if mask q.2 then w c q else 0) / Fintype.card Digest := by
      have raw := expect_projectedPrefix_unopenedMatch_le D address I (referenceDirect X) memo
        seed seed padding x served rank (fun a : F => a.val) initial
        (fun a state point => if mask point then arrivalWeight a.val state point else 0)
        (fun a state point => ite_nonneg (arrivalWeight_nonneg a.val state point) le_rfl)
      have hr (c : Cells) (a : F) (point : X) :
          (if h c (a, point) then (if mask point then w c (a, point) else 0) else 0) =
            if h c (a, point) then w c (a, point) else 0 := by
        by_cases hh : h c (a, point)
        · simp [hh, inside c (a, point) hh]
        · simp [hh]
      simp_rw [Fintype.sum_prod_type]
      change (𝔼 c : Cells, ∑ a : F, ∑ point : X, if h c (a, point) then w c (a, point) else 0) ≤ _
      change (𝔼 c : Cells, ∑ a : F, ∑ point : X,
        if h c (a, point) then (if mask point then w c (a, point) else 0) else 0) ≤
          (𝔼 c : Cells, ∑ a : F, ∑ point : X, if mask point then w c (a, point) else 0) /
            Fintype.card Digest at raw
      simp_rw [hr] at raw
      exact raw
    have joint := expect_twoBlock_rows_le (fun q : F × X => mask q.2)
      (fun q : F × X => region q.2) h (fun q => prfGuess (address' q.2)) w ws inside disjoint
      dominated incidence
    have hin :
        (𝔼 c : Cells, 𝔼 k : Digest, ∑ a ∈ F, weight c k a) =
          𝔼 c : Cells, 𝔼 k : Digest, ∑ q : F × X,
            if h c q ∨ (region q.2 ∧ prfGuess (address' q.2) = k) then ws c k q else 0 := by
      refine Finset.expect_congr rfl fun c _ => Finset.expect_congr rfl fun k _ => ?_
      rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort]
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold weight pointArrivalMass
      refine Finset.sum_congr rfl fun point _ => ?_
      have hh : framedJointPoint (setup c) address' k a.val.history point ↔
          h c (a, point) ∨ region (a, point).2 ∧ prfGuess (address' (a, point).2) = k := by
        simp only [framedJointPoint, region, and_assoc]
        rfl
      simp only [hh, ws]
    rw [hin]
    refine joint.trans ?_
    rw [show Fintype.card Digest = 2 ^ 128 from Fintype.card_bitVec _,
      Nat.cast_pow, Nat.cast_ofNat]
    refine div_le_div_of_nonneg_right (Finset.expect_le_expect fun c _ => ?_) (by positivity)
    rw [Fintype.sum_prod_type]
    calc (∑ a : F, ∑ point : X, if mask point ∨ region point then w c (a, point) else 0) =
          ∑ a ∈ F, charge c a := by
          rw [← Finset.sum_coe_sort F]
          refine Finset.sum_congr rfl fun a _ => ?_
          unfold charge pointArrivalMass
          exact Finset.sum_congr rfl fun _ _ => by congr
      _ ≤ ∑' a, charge c a :=
          Summable.sum_le_tsum F (fun a _ => pointArrivalMass_nonneg _ a _) (hcs c)
  have hprod :
      (𝔼 ck : Cells × Digest, ∑' a, weight ck.1 ck.2 a) ≤
        (𝔼 c : Cells, ∑' a, charge c a) / 2 ^ 128 := by
    apply HiddenRelease.expect_tsum_le_of_finset (fun ck : Cells × Digest => weight ck.1 ck.2)
      (fun ck => hs ck.1 ck.2)
    intro F
    rw [← Finset.univ_product_univ, Finset.expect_product]
    exact averaged F
  rw [← Finset.univ_product_univ, Finset.expect_product] at hprod
  exact hprod

/-! ## Row masses of the projected reference -/

/-- The weight that the direct arrivals of the projected reference, run from the empty database and
summed over all direct ranks, put on a class of rows. -/
@[expose] noncomputable def projectedRowMass (setup : Setup) (memo : Bytes → Digest)
    {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (x : QuantumComp L (referenceSpec X) Z A)
    (served : List HashOutput) (initial : SubState A) (row : X → Prop) : ℝ≥0∞ :=
  ∑' n, ∑' a, ENNReal.ofReal (pointArrivalMass (fun _ => row) a
    ((projectedPrefix D address I (referenceDirect X) setup memo x served n).post
      (initial.prod (SubState.basis (Database.empty : Database D DigestBits))) a))

/-- For a program making at most `q` direct calls, the row masses of the structural, key and
message rows of a public key add up to at most `q`. -/
theorem projectedRowMass_add_add_le (setup : Setup) (memo : Bytes → Digest) (pk : PublicKey)
    {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (x : QuantumComp L (referenceSpec X) Z A) (served : List HashOutput) (initial : SubState A)
    {q : ℕ} (bound : x.IsQueryBoundAt (.inl ()) q) :
    let address' : X → Bytes := fun p => (address p).1
    projectedRowMass D address setup memo I x served initial (structuralRow pk address') +
        projectedRowMass D address setup memo I x served initial (keyRow pk address') +
        projectedRowMass D address setup memo I x served initial (messageRow pk address') ≤ q := by
  classical
  intro address'
  let start := initial.prod (SubState.basis (Database.empty : Database D DigestBits))
  let run := fun n => projectedPrefix D address I (referenceDirect X) setup memo x served n
  calc _ = ∑' n, ∑' a, ENNReal.ofReal (∑ p, arrivalWeight a ((run n).post start a) p) := by
        unfold projectedRowMass
        rw [← tsum_add, ← tsum_add]
        refine tsum_congr fun n => ?_
        rw [← tsum_add, ← tsum_add]
        refine tsum_congr fun a => ?_
        rw [← ENNReal.ofReal_add (pointArrivalMass_nonneg _ a _) (pointArrivalMass_nonneg _ a _),
          ← ENNReal.ofReal_add (add_nonneg (pointArrivalMass_nonneg _ a _)
            (pointArrivalMass_nonneg _ a _)) (pointArrivalMass_nonneg _ a _)]
        unfold pointArrivalMass
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact congrArg ENNReal.ofReal (Finset.sum_congr rfl fun p _ =>
          ite_structuralRow_add_ite_keyRow_add_ite_messageRow pk address' p _)
    _ ≤ ∑' n, ∑' a, ENNReal.ofReal ((run n).post start a).matrix.trace.re :=
        tsum_le_tsum fun n => tsum_le_tsum fun a =>
          ENNReal.ofReal_le_ofReal (sum_arrivalWeight_le a _)
    _ ≤ q := tsum_tsum_ofReal_trace_projectedPrefix_post_le D address setup memo I x served start
        bound

/-! ## Public roots with a zero leading byte -/

private theorem head?_bytesBE (d : Digest) :
    (bytesBE n d).head? = some (UInt8.ofBitVec (d.extractLsb' 120 8)) := by
  rw [bytesBE, List.head?_reverse, List.getLast?_eq_getElem?]
  simp only [List.length_ofFn, List.getElem?_ofFn]
  rfl

private theorem ofBitVec_extractLsb'_eq_zero_iff (d : BitVec 128) :
    UInt8.ofBitVec (d.extractLsb' 120 8) = 0 ↔ d.toNat < 2 ^ 120 := by
  rw [← UInt8.toBitVec_inj]
  simp only [UInt8.toBitVec_zero]
  rw [← BitVec.toNat_inj, BitVec.extractLsb'_toNat, BitVec.toNat_zero]
  have := d.isLt
  have h8 : d.toNat >>> 120 < 2 ^ 8 := by rw [Nat.shiftRight_eq_div_pow]; omega
  rw [Nat.mod_eq_of_lt h8, Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff]
  simp

private theorem card_filter_toNat_lt :
    (Finset.univ.filter fun d : BitVec 128 => d.toNat < 2 ^ 120).card = 2 ^ 120 := by
  have : (Finset.univ.filter fun d : BitVec 128 => d.toNat < 2 ^ 120).map
      ⟨BitVec.toNat, BitVec.toNat_injective⟩ = Finset.range (2 ^ 120) := by
    ext m
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact hd
    · intro hm
      have hm' : m < 2 ^ 128 := by omega
      refine ⟨BitVec.ofNat _ m, ?_, ?_⟩ <;> rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm']
      exact hm
  rw [← Finset.card_map, this, Finset.card_range]

/-- Exactly `2 ^ 120` digests have a zero leading byte. -/
theorem card_filter_head?_bytesBE_eq_some_zero :
    (Finset.univ.filter fun d : Digest => (bytesBE n d).head? = some 0).card = 2 ^ 120 := by
  refine (congrArg Finset.card (Finset.filter_congr
    (p := fun d : Digest => (bytesBE n d).head? = some 0)
    (q := fun d : Digest => d.toNat < 2 ^ 120) (s := Finset.univ) fun d _ => ?_)).trans
    card_filter_toNat_lt
  rw [head?_bytesBE, Option.some.injEq]
  exact ofBitVec_extractLsb'_eq_zero_iff d

open Classical in
/-- Over uniformly sampled graph cells, a charge `a` paid only when the public root has a zero
leading byte, against a weight at most `b`, averages to at most `a b / 2 ^ 8`, however the weight
depends on the cells. -/
theorem sum_inv_card_mul_ite_rootFrame_mul_le (seed : Digest) (padding : Padding)
    (a b : ℝ≥0∞) (f : Cells → ℝ≥0∞) (hf : ∀ c, f c ≤ b) :
    ∑ c, (Fintype.card Cells : ℝ≥0∞)⁻¹ *
        ((if rootFrame (⟨seed, seed, (c, padding)⟩ : Setup).pk then a else 0) * f c) ≤
      a * b / 2 ^ 8 := by
  let i : Node := .structural topRoot
  let S := Finset.univ.filter fun d : Digest => (bytesBE n d).head? = some 0
  let t : Node → Finset Digest := fun j => if j = i then S else Finset.univ
  have hfilter : (Finset.univ.filter fun c : Cells => c i ∈ S) = Fintype.piFinset t := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, t]
    constructor
    · intro h j
      split_ifs with hj
      · exact hj ▸ h
      · exact Finset.mem_univ _
    · intro h
      simpa using h i
  have hcount : ((Finset.univ.filter fun c : Cells => c i ∈ S).card : ℝ≥0∞) *
      Fintype.card Digest = S.card * Fintype.card Cells := by
    rw [hfilter, Fintype.card_piFinset, Fintype.card_pi,
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i),
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i)
        (fun _ => Fintype.card Digest)]
    have hrest : ∏ j ∈ Finset.univ \ {i}, (t j).card =
        ∏ j ∈ Finset.univ \ {i}, Fintype.card Digest :=
      Finset.prod_congr rfl fun j hj => by
        simp [t, (Finset.mem_sdiff.1 hj).2 |> fun h => (by simpa using h : j ≠ i)]
    simp only [t, ite_true, hrest]
    push_cast
    ring
  have hroot (c : Cells) : rootFrame (⟨seed, seed, (c, padding)⟩ : Setup).pk ↔ c i ∈ S := by
    simp [rootFrame, S, i, Setup.pk]
  have hk : ((Finset.univ.filter fun c : Cells => c i ∈ S).card : ℝ≥0∞) *
      (Fintype.card Cells : ℝ≥0∞)⁻¹ = (2 ^ 8)⁻¹ := by
    have h1 : (Fintype.card Digest : ℝ≥0∞) *
        (((Finset.univ.filter fun c : Cells => c i ∈ S).card : ℝ≥0∞) *
          (Fintype.card Cells : ℝ≥0∞)⁻¹) = S.card := by
      rw [← mul_assoc, mul_comm (Fintype.card Digest : ℝ≥0∞), hcount, mul_assoc,
        ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
    rw [← ENNReal.eq_div_iff (by simp) (by simp)] at h1
    rw [h1, card_filter_head?_bytesBE_eq_some_zero, Fintype.card_bitVec, div_eq_mul_inv,
      show 8 * n = 120 + 8 from rfl, pow_add, Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat, ENNReal.mul_inv_cancel (by simp) (by simp),
      one_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc _ ≤ ∑ c, (Fintype.card Cells : ℝ≥0∞)⁻¹ * (if c i ∈ S then a * b else 0) :=
        Finset.sum_le_sum fun c _ => by
          gcongr
          rw [hroot]
          split_ifs
          · exact mul_le_mul_right (hf c) a
          · simp
    _ = a * b * ((Finset.univ.filter fun c : Cells => c i ∈ S).card *
          (Fintype.card Cells : ℝ≥0∞)⁻¹) := by
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        split_ifs <;> simp [mul_comm]
    _ = a * b / 2 ^ 8 := by rw [hk, div_eq_mul_inv]

end SLHDSA.SHAKE128s.CanonicalOverlay
