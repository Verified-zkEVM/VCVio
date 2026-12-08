/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointRelease
public import VCVio.Quantum.Comp.HistoryEventHybrid
public import VCVio.Quantum.Comp.StopBeforeQuery
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.ArrivalBudget
import all HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointPoint

/-!
# Averaged Kraus charge of the projected reference

Over uniformly sampled graph cells and memo slice keys, the Kraus weights of the difference between
the projected reference (`projectedKraus`) and a stock reference (`stockKraus`) at the first `q`
direct ranks of a program making at most `q` direct calls are at most
`(4 + (√2 + 2 √ε)² / (1 - ε)) q ε` with `ε = 2⁻¹ ^ 128`
(`sum_projected_rankKrausWeight_average_le`). The coefficient is at most `6 + 2⁻¹ ^ 60`
(`averagedChargeCoefficient_le`).

The bound adds three charges. The joint arrival masses at one direct rank cost `ε` on average
(`expect_projectedJointArrivalMass_le`). The transition charges cost `transitionConstant` per unit
of trace at direct ranks, of which there are at most `q` in total
(`tsum_tsum_ofReal_trace_projectedPrefix_post_le`). The release charges of the signing calls are
cancelled on average by the release weights (`sum_releaseCharge_le_sum_releaseWeight`), which are
finite (`historyArrivalWeight_releaseWeight_le`).

The stock runtime has steps `stockSteps` with Kraus operators `stockKraus`. Through the event
hybrid, the averaged charge bounds the change in the square root of the averaged acceptance mass of
a stopped run when the projected reference is replaced by the stock runtime
(`rpow_inv_two_meanStoppedProjectedEvent_le`).
-/

public section

open Quantum Matrix SLHDSA.SHAKE128s.CanonicalGraph SLHDSA.SHAKE128s.ForsCoverage
open scoped ENNReal Kronecker ComplexOrder BigOperators

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumRuntime RandomizerGate

variable (D : Finset Bytes) {X : Type} [Fintype X] [DecidableEq X] (address : X → D)

/-! ## The joint charge -/

open Classical in
/-- **The joint charge of one direct rank.** Over uniformly sampled graph cells and memo slice
keys, the joint arrival masses of the stopped projected reference at a direct rank are at most the
incoming trace divided by the digest cardinality. Each stopped run is dominated by the unstopped
one, which does not depend on the key: the hidden half is charged by
`expect_projectedPrefix_unopenedMatch_le`, the key half by the uniform key, and both share one
inverse digest cardinality (`expect_twoBlock_weight_le`). -/
theorem expect_projectedJointArrivalMass_le (memo : Bytes → Digest) (seed : Digest)
    (padding : Padding) {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (x : PublicKey → QuantumComp L (referenceSpec X) Z A)
    (stop : Digest → (referenceSpec X).Port → List HashOutput → Bool)
    (served : List HashOutput) (initial : SubState (A × Database D DigestBits)) (rank : ℕ) :
    let setup := fun c : Cells => (⟨seed, seed, (c, padding)⟩ : Setup)
    let stopped := fun c k => projectedPrefix D address I (referenceDirect X) (setup c) memo
      ((x (setup c).pk).stopBeforeQuery (fun _ _ h => h) (referenceLedger X) (stop k) served)
      served rank
    (𝔼 c : Cells, 𝔼 k : Digest, ∑' a : QueryArrival (referenceSpec X) (List HashOutput),
      jointArrivalMass (setup c) (fun p => (address p).1) k a ((stopped c k).post initial a)) ≤
      initial.matrix.trace.re / 2 ^ 128 := by
  classical
  intro setup stopped
  let address' : X → Bytes := fun p => (address p).1
  let original := fun c =>
    projectedPrefix D address I (referenceDirect X) (setup c) memo (x (setup c).pk) served rank
  let p : X → Prop := seedPrefix seed address'
  let weight c k (a : QueryArrival (referenceSpec X) (List HashOutput)) :=
    jointArrivalMass (setup c) address' k a ((stopped c k).post initial a)
  have hs (c : Cells) (k : Digest) : Summable (weight c k) :=
    summable_jointArrivalMass (setup c) address' k (stopped c k) initial
  have dominated (c : Cells) (k : Digest) (a : QueryArrival (referenceSpec X) (List HashOutput))
      (point : X) :
      arrivalWeight a ((stopped c k).post initial a) point ≤
      arrivalWeight a ((original c).post initial a) point := by
    have hd : ((original c).branch a initial.matrix -
        (stopped c k).branch a initial.matrix).PosSemidef := by
      unfold original stopped projectedPrefix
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
  have averaged (F : Finset (QueryArrival (referenceSpec X) (List HashOutput))) :
      (𝔼 c : Cells, 𝔼 k : Digest, ∑ a ∈ F, weight c k a) ≤
        initial.matrix.trace.re / 2 ^ 128 := by
    let w (c : Cells) (q : F × X) :=
      arrivalWeight q.1.val ((original c).post initial q.1.val) q.2
    let ws (c : Cells) (k : Digest) (q : F × X) :=
      arrivalWeight q.1.val ((stopped c k).post initial q.1.val) q.2
    let h (c : Cells) (q : F × X) := hiddenPoint (setup c) address' q.1.val.history q.2
    have inside (c : Cells) (q : F × X) : h c q → p q.2 :=
      seedPrefix_of_hiddenPoint (setup c) address' q.1.val.history q.2
    have incidence :
        (𝔼 c : Cells, ∑ q : F × X, if h c q then w c q else 0) ≤
        (𝔼 c : Cells, ∑ q : F × X, if p q.2 then w c q else 0) / Fintype.card Digest := by
      have raw := expect_projectedPrefix_unopenedMatch_le D address I (referenceDirect X) memo
        seed seed padding x served rank (fun a : F => a.val) initial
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
      (fun q => prfGuess (address' q.2)) w ws inside
      (fun c k q => dominated c k q.1.val q.2) incidence
    have hin :
        (𝔼 c : Cells, 𝔼 k : Digest, ∑ a ∈ F, weight c k a) =
          𝔼 c : Cells, 𝔼 k : Digest, ∑ q : F × X,
            if h c q ∨ (¬ p q.2 ∧ prfGuess (address' q.2) = k) then ws c k q else 0 := by
      apply Finset.expect_congr rfl
      intro c _
      apply Finset.expect_congr rfl
      intro k _
      rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort]
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold weight jointArrivalMass
      refine Finset.sum_congr rfl fun point _ => ?_
      have hh : jointPoint (setup c) address' k a.val.history point ↔
          h c (a, point) ∨ ¬ p (a, point).2 ∧ prfGuess (address' (a, point).2) = k := Iff.rfl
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
      (𝔼 ck : Cells × Digest, ∑' a, weight ck.1 ck.2 a) ≤ initial.matrix.trace.re / 2 ^ 128 := by
    apply HiddenRelease.expect_tsum_le_of_finset (fun ck : Cells × Digest => weight ck.1 ck.2)
      (fun ck => hs ck.1 ck.2)
    intro F
    rw [← Finset.univ_product_univ, Finset.expect_product]
    exact averaged F
  rw [← Finset.univ_product_univ, Finset.expect_product] at hprod
  exact hprod

/-! ## Traces at direct ranks -/

/-- A program making at most `q` direct calls has no arrival at a direct rank `n ≥ q`. -/
theorem tsum_ofReal_trace_projectedPrefix_post_eq_zero (setup : Setup) (memo : Bytes → Digest)
    {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (x : QuantumComp L (referenceSpec X) Z A) (served : List HashOutput)
    (start : SubState (A × Database D DigestBits)) {q n : ℕ}
    (bound : x.IsQueryBoundAt (.inl ()) q) (past : q ≤ n) :
    ∑' a, ENNReal.ofReal
      ((projectedPrefix D address I (referenceDirect X) setup memo x served n).post start
        a).matrix.trace.re = 0 := by
  have hfail : projectedPrefix D address I (referenceDirect X) setup memo x served n =
      DSubInstrument.fail := by
    unfold projectedPrefix
    exact QuantumComp.rankPrefix_eq_fail_of_queryBoundAt _ _ _ _ _ _ (Sum.inl ())
      (referenceDirect_eq_true_iff X) x served bound past
  simp [hfail, DSubInstrument.matrix_post, DSubInstrument.branch_fail]

/-- The arrivals of a program making at most `q` direct calls, summed over all direct ranks, carry
at most `q` in trace. -/
theorem tsum_tsum_ofReal_trace_projectedPrefix_post_le (setup : Setup) (memo : Bytes → Digest)
    {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (x : QuantumComp L (referenceSpec X) Z A) (served : List HashOutput)
    (start : SubState (A × Database D DigestBits)) {q : ℕ}
    (bound : x.IsQueryBoundAt (.inl ()) q) :
    ∑' n, ∑' a, ENNReal.ofReal
      ((projectedPrefix D address I (referenceDirect X) setup memo x served n).post start
        a).matrix.trace.re ≤ q := by
  rw [tsum_eq_sum (s := Finset.range q) fun n hn => tsum_ofReal_trace_projectedPrefix_post_eq_zero
    D address setup memo I x served start bound (by simpa using hn)]
  refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ≥0∞)) fun n _ => ?_).trans (by simp)
  simp only [DSubInstrument.matrix_post]
  exact ((projectedPrefix D address I (referenceDirect X) setup memo x served
    n).isCPTNIFamily.tsum_ofReal_trace_re_le start.posSemidef).trans
    (ENNReal.ofReal_le_one.2 start.trace_re_le_one)

/-! ## The averaged charge -/

private theorem sum_sum_mul_add {α β : Type*} [Fintype α] [Fintype β] (a : ℝ≥0∞)
    (j : α → β → ℕ → ℝ≥0∞) (b : ℝ≥0∞) (q : ℕ) :
    ∑ c, ∑ k, a * (4 * ∑ n ∈ Finset.range q, j c k n + b) =
      4 * ∑ n ∈ Finset.range q, ∑ c, ∑ k, a * j c k n + b * ∑ _c : α, ∑ _k : β, a * 1 := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_one]
  congr 1
  · rw [Finset.sum_comm (s := Finset.range q)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm (s := Finset.range q)]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => by ring
  · exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => by ring

/-- The coefficient of the averaged Kraus charge at the target density `2⁻¹ ^ 128` is at most
`6 + 2⁻¹ ^ 60`. -/
theorem averagedChargeCoefficient_le :
    4 + (√2 + 2 * √((2 : ℝ)⁻¹ ^ 128)) ^ 2 / (1 - (2 : ℝ)⁻¹ ^ 128) ≤ 6 + (2 : ℝ)⁻¹ ^ 60 := by
  have key (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
      4 + (√2 + 2 * t) ^ 2 / (1 - t ^ 2) ≤ 6 + 16 * t := by
    have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs1 : √2 ≤ 3 / 2 := by nlinarith [Real.sqrt_nonneg 2]
    have hpos : 0 < 1 - t ^ 2 := by nlinarith
    have : (√2 + 2 * t) ^ 2 / (1 - t ^ 2) ≤ 2 + 16 * t := by
      rw [div_le_iff₀ hpos]
      nlinarith [mul_le_mul_of_nonneg_right hs1 ht0, mul_nonneg ht0 ht0,
        mul_nonneg (mul_nonneg ht0 ht0) ht0]
    linarith
  have hsq : (2 : ℝ)⁻¹ ^ 128 = ((2 : ℝ)⁻¹ ^ 64) ^ 2 := by rw [← pow_mul]
  have h60 : (2 : ℝ)⁻¹ ^ 60 = 16 * (2 : ℝ)⁻¹ ^ 64 := by norm_num
  rw [hsq, h60, Real.sqrt_sq (by positivity)]
  exact key _ (by positivity)
    ((pow_le_of_le_one (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num))

open Classical in
/-- **Averaged Kraus charge of the projected reference.** Average over uniformly sampled graph
cells and memo slice keys, restricted to the eligible pairs, whose key differs from the public
seed and whose setup is publicly separated (`Setup.Good` with the key as the PRF seed). Let the
stock tables agree with the open tables off the joint points of the key, and stop each run by a
key-dependent rule. Then, for a program making at most `q` direct calls, the Kraus weights of
the difference between the projected and the stock reference, summed over the first `q` direct
ranks, are at most `(4 + (√2 + 2 √ε)² / (1 - ε)) q ε` with `ε = 2⁻¹ ^ 128`.

Per key, `tsum_rankKrausWeight_add_releaseWeight_le` bounds the Kraus weights plus the release
weights by the joint arrival masses, the transition charges and the release charges. On average
over the cells the release charges are at most the release weights
(`sum_releaseCharge_le_sum_releaseWeight`), which are finite
(`historyArrivalWeight_releaseWeight_le`); the joint arrival masses cost `4 q ε`
(`expect_projectedJointArrivalMass_le`) and the transition charges `transitionConstant * q`. -/
theorem sum_projected_rankKrausWeight_average_le (memo : Bytes → Digest) (seed : Digest)
    (padding : Padding) (stockOverlay : Digest → Setup → List HashOutput → X → Option DigestBits)
    (agree : ∀ key c h x, key ≠ seed →
      ¬ jointPoint (⟨seed, seed, (c, padding)⟩ : Setup) (fun x => (address x).1) key h x →
        stockOverlay key ⟨seed, seed, (c, padding)⟩ h x =
          openOverlay D address ⟨seed, seed, (c, padding)⟩ h x)
    {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (x : PublicKey → QuantumComp L (referenceSpec X) Z A)
    (stop : Digest → (referenceSpec X).Port → List HashOutput → Bool)
    (served : List HashOutput) (initial : SubState A) (q : ℕ)
    (cap : ∀ pk, (x pk).IsQueryBoundAt (.inl ()) q) (eligible : Cells → Digest → Prop)
    (good : ∀ c k, eligible c k → (⟨k, seed, (c, padding)⟩ : Setup).Good) :
    let setup := fun c : Cells => (⟨seed, seed, (c, padding)⟩ : Setup)
    let keyWeight := fun ck : Cells × Digest =>
      if eligible ck.1 ck.2 then
        (Fintype.card Cells : ℝ≥0∞)⁻¹ * (Fintype.card Digest : ℝ≥0∞)⁻¹
      else 0
    let start := initial.prod (SubState.basis (Database.empty : Database D DigestBits))
    let cut := fun ck : Cells × Digest => (x (setup ck.1).pk).stopBeforeQuery (fun _ _ h => h)
      (referenceLedger X) (stop ck.2) served
    (∑ n ∈ Finset.range q, ∑' ck, keyWeight ck *
      rankKrausWeight (D := QReg.of (Database D DigestBits)) I (referenceDirect X)
        (fun _ _ h => h) (referenceLedger X) (SubState.basis Database.empty)
        (s₀ := projectedSteps D address (setup ck.1) memo)
        (fun h i r => projectedKraus D address (setup ck.1) memo h i r -
          stockKraus D address (setup ck.1) memo (stockOverlay ck.2 (setup ck.1) h) i r)
        (cut ck) served start.matrix n) ≤
      ENNReal.ofReal ((4 + (√2 + 2 * √((2 : ℝ)⁻¹ ^ 128)) ^ 2 / (1 - (2 : ℝ)⁻¹ ^ 128)) * q /
        2 ^ 128) := by
  classical
  intro setup keyWeight start cut
  let address' : X → Bytes := fun p => (address p).1
  let run := fun (ck : Cells × Digest) n =>
    projectedPrefix D address I (referenceDirect X) (setup ck.1) memo (cut ck) served n
  let cost := fun (ck : Cells × Digest) n =>
    rankKrausWeight (D := QReg.of (Database D DigestBits)) I (referenceDirect X)
      (fun _ _ h => h) (referenceLedger X) (SubState.basis Database.empty)
      (s₀ := projectedSteps D address (setup ck.1) memo)
      (fun h i r => projectedKraus D address (setup ck.1) memo h i r -
        stockKraus D address (setup ck.1) memo (stockOverlay ck.2 (setup ck.1) h) i r)
      (cut ck) served start.matrix n
  let W := fun ck : Cells × Digest => historyArrivalWeight (D := QReg.of (Database D DigestBits))
    I (fun _ _ h => h) (referenceLedger X) (SubState.basis Database.empty)
    (projectedSteps D address (setup ck.1) memo) (releaseWeight D X (setup ck.1) memo) (cut ck)
    served start.matrix
  let C := fun ck : Cells × Digest => historyArrivalWeight (D := QReg.of (Database D DigestBits))
    I (fun _ _ h => h) (referenceLedger X) (SubState.basis Database.empty)
    (projectedSteps D address (setup ck.1) memo) (releaseCharge D X (setup ck.1) memo) (cut ck)
    served start.matrix
  let J := fun (ck : Cells × Digest) n =>
    ∑' a, jointArrivalMass (setup ck.1) address' ck.2 a ((run ck n).post start a)
  let T := fun ck : Cells × Digest =>
    ∑' n, ∑' a, ENNReal.ofReal ((run ck n).post start a).matrix.trace.re
  let B := fun ck : Cells × Digest =>
    4 * ∑' n, ENNReal.ofReal (J ck n) + ENNReal.ofReal transitionConstant * T ck
  let sep := fun c : Cells => ¬ HashSeparation.Possible (seed, (setup c).pk.root)
  have hbound (ck : Cells × Digest) : (cut ck).IsQueryBoundAt (.inl ()) q :=
    (cap _).stopBeforeQuery _ _ (stop ck.2) served
  have hT (ck : Cells × Digest) : T ck ≤ q :=
    tsum_tsum_ofReal_trace_projectedPrefix_post_le D address (setup ck.1) memo I (cut ck) served
      start (hbound ck)
  have hJ (ck : Cells × Digest) (n : ℕ) :
      ENNReal.ofReal (J ck n) = ∑' a, ENNReal.ofReal
        (jointArrivalMass (setup ck.1) address' ck.2 a ((run ck n).post start a)) :=
    ENNReal.ofReal_tsum_of_nonneg (fun a => jointArrivalMass_nonneg _ _ _ a _)
      (summable_jointArrivalMass _ _ _ (run ck n) start)
  have hJ0 (ck : Cells × Digest) (n : ℕ) (hn : q ≤ n) : ENNReal.ofReal (J ck n) = 0 := by
    refine le_antisymm ?_ bot_le
    rw [hJ, ← tsum_ofReal_trace_projectedPrefix_post_eq_zero D address (setup ck.1) memo I
      (cut ck) served start (hbound ck) hn]
    exact tsum_le_tsum fun a => ENNReal.ofReal_le_ofReal (jointArrivalMass_le_trace _ _ _ _ _)
  -- the per-key charge on a publicly separated setup
  have hstep (c : Cells) (k : Digest) (hs : sep c) (hk : k ≠ seed) :
      (∑' n, cost (c, k) n) + W (c, k) ≤ B (c, k) + C (c, k) := by
    refine (tsum_rankKrausWeight_add_releaseWeight_le D address (setup c) hs memo k
      (stockOverlay k (setup c)) (fun h p hp => agree k c h p hk hp) I (cut (c, k)) served
      initial).trans (add_le_add (le_of_eq ?_) le_rfl)
    simp only [B, T, hJ]
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_congr fun n => ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
  -- the release weights are finite
  have hfin (c : Cells) (k : Digest) (hs : sep c) : W (c, k) ≠ ⊤ := by
    have h := historyArrivalWeight_releaseWeight_le D address (setup c) hs memo I (cut (c, k))
      served initial
    have hr := tsum_rankPrefix_branchWeight_eq (spec := referenceSpec X) (H := List HashOutput)
      (D := QReg.of (Database D DigestBits)) I (fun _ _ h => h) (referenceLedger X)
      (SubState.basis Database.empty) (projectedSteps D address (setup c) memo)
      (fun _ _ σ => ENNReal.ofReal releaseConstant *
        potential (1 : Matrix (Database D DigestBits) (Database D DigestBits) ℂ) σ)
      (referenceDirect X) (fun h i _ g hg hpos => by
        rw [potential_tsum _ hg hpos, ENNReal.tsum_mul_left]) (cut (c, k)) served
      start.posSemidef
    simp only [potential_one, trace_callInput, DSubInstrument.branchWeight_eq_tsum] at hr
    refine ne_top_of_le_ne_top ?_ (h.trans_eq hr.symm)
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal releaseConstant * q)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top q)) ?_
    calc _ = ENNReal.ofReal releaseConstant * T (c, k) := by
          simp only [T, run, projectedPrefix, DSubInstrument.matrix_post, ENNReal.tsum_mul_left]
      _ ≤ _ := mul_le_mul_right (hT _) _
  -- on average over the cells, the release charges are at most the release weights
  have hcanc (k : Digest) : ∑ c, (if sep c then C (c, k) else 0) ≤
      ∑ c, (if sep c then W (c, k) else 0) :=
    sum_releaseCharge_le_sum_releaseWeight D address seed seed padding memo I
      (fun pk => (x pk).stopBeforeQuery (fun _ _ h => h) (referenceLedger X) (stop k) served)
      served initial sep fun c h i v hi => not_congr (possible_redraw_iff (setup c) h i v hi)
  -- per key, the eligible charges are at most the separated ones, which cancel the releases
  have hkey (k : Digest) :
      ∑ c, (if eligible c k then ∑' n, cost (c, k) n else 0) ≤ ∑ c, B (c, k) := by
    by_cases hk : k = seed
    · rw [Finset.sum_eq_zero fun c _ => ite_eq_right fun h => (good c k h).1 hk]
      exact zero_le
    have h1 : ∑ c, (if eligible c k then ∑' n, cost (c, k) n else 0) ≤
        ∑ c, (if sep c then ∑' n, cost (c, k) n else 0) :=
      Finset.sum_le_sum fun c _ => by
        by_cases he : eligible c k
        · rw [ite_eq_left he, ite_eq_left (show sep c from (good c k he).2)]
        · rw [ite_eq_right he]
          exact zero_le
    have hite (c : Cells) (a b : ℝ≥0∞) :
        (if sep c then a + b else 0) = (if sep c then a else 0) + (if sep c then b else 0) := by
      split_ifs <;> simp
    have h2 : (∑ c, (if sep c then ∑' n, cost (c, k) n else 0)) +
        ∑ c, (if sep c then W (c, k) else 0) ≤
        (∑ c, (if sep c then B (c, k) else 0)) + ∑ c, (if sep c then W (c, k) else 0) := by
      calc _ = ∑ c, (if sep c then (∑' n, cost (c, k) n) + W (c, k) else 0) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun c _ => (hite c _ _).symm
        _ ≤ ∑ c, (if sep c then B (c, k) + C (c, k) else 0) :=
            Finset.sum_le_sum fun c _ => by
              split_ifs with hs
              · exact hstep c k hs hk
              · exact le_rfl
        _ = (∑ c, (if sep c then B (c, k) else 0)) + ∑ c, (if sep c then C (c, k) else 0) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun c _ => hite c _ _
        _ ≤ _ := add_le_add le_rfl (hcanc k)
    have hW : ∑ c, (if sep c then W (c, k) else 0) ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun c _ => by
        split_ifs with hs
        · exact hfin c k hs
        · exact ENNReal.zero_ne_top
    refine h1.trans ((ENNReal.le_of_add_le_add_right hW h2).trans
      (Finset.sum_le_sum fun c _ => ?_))
    split_ifs
    · exact le_rfl
    · exact zero_le
  -- the average of the per-key bounds
  let Nc := (Fintype.card Cells : ℝ≥0∞)⁻¹
  let Nd := (Fintype.card Digest : ℝ≥0∞)⁻¹
  have avg (f : Cells → Digest → ℝ≥0∞) :
      ∑ c, Nc * ∑ k, Nd * f c k = Nc * Nd * ∑ k, ∑ c, f c k := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => by ring
  have hone : ∑ c : Cells, Nc * ∑ k : Digest, Nd * (1 : ℝ≥0∞) = 1 := by
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nc, Nd]
    rw [ENNReal.mul_inv_cancel (by simp) (by simp), mul_one,
      ENNReal.mul_inv_cancel (by simp) (by simp)]
  set ε : ℝ := (2 : ℝ)⁻¹ ^ 128 with hε
  have hjoint (n : ℕ) : ∑ c, Nc * ∑ k, Nd * ENNReal.ofReal (J (c, k) n) ≤ ENNReal.ofReal ε := by
    have hJn (c : Cells) (k : Digest) : 0 ≤ J (c, k) n :=
      tsum_nonneg fun a => jointArrivalMass_nonneg _ _ _ a _
    have h :=
      expect_projectedJointArrivalMass_le D address memo seed padding I x stop served start n
    have e1 : ENNReal.ofReal (𝔼 c : Cells, 𝔼 k : Digest, J (c, k) n) =
        ∑ c, Nc * ∑ k, Nd * ENNReal.ofReal (J (c, k) n) := by
      rw [ofReal_expect_eq_sum_mul _ fun c => Finset.expect_nonneg fun k _ => hJn c k]
      exact Finset.sum_congr rfl fun c _ => by rw [ofReal_expect_eq_sum_mul _ (hJn c)]
    rw [← e1]
    refine ENNReal.ofReal_le_ofReal (h.trans ?_)
    rw [hε, inv_pow, ← one_div]
    exact div_le_div_of_nonneg_right start.trace_re_le_one (by positivity)
  have hBle (c : Cells) (k : Digest) : B (c, k) ≤
      4 * ∑ n ∈ Finset.range q, ENNReal.ofReal (J (c, k) n) +
        ENNReal.ofReal transitionConstant * q := by
    have e : ∑' n, ENNReal.ofReal (J (c, k) n) =
        ∑ n ∈ Finset.range q, ENNReal.ofReal (J (c, k) n) :=
      tsum_eq_sum fun n hn => hJ0 (c, k) n (by simpa using hn)
    change 4 * ∑' n, ENNReal.ofReal (J (c, k) n) + ENNReal.ofReal transitionConstant * T (c, k) ≤ _
    rw [e]
    exact add_le_add le_rfl (mul_le_mul_right (hT (c, k)) _)
  have hform (f : Cells → Digest → ℝ≥0∞) :
      ∑ c, ∑ k, Nc * Nd * f c k = ∑ c, Nc * ∑ k, Nd * f c k := by
    simp_rw [Finset.mul_sum, mul_assoc]
  have hreal : 4 * ((q : ℝ) * ε) + transitionConstant * q =
      (4 + (√2 + 2 * √ε) ^ 2 / (1 - ε)) * q / 2 ^ 128 := by
    rw [div_eq_mul_inv _ ((2 : ℝ) ^ 128), ← inv_pow, ← hε, transitionConstant, ← hε]
    ring
  calc _ = ∑' ck, ∑ n ∈ Finset.range q, keyWeight ck * cost ck n :=
        (Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable).symm
    _ ≤ ∑' ck, keyWeight ck * ∑' n, cost ck n := tsum_le_tsum fun ck => by
        rw [← Finset.mul_sum]
        exact mul_le_mul_right (sum_le_tsum _) _
    _ = Nc * Nd * ∑ k, ∑ c, (if eligible c k then ∑' n, cost (c, k) n else 0) := by
        rw [tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [keyWeight]
        split_ifs
        · rfl
        · simp only [zero_mul, mul_zero]
    _ ≤ Nc * Nd * ∑ k, ∑ c, B (c, k) := mul_le_mul_right (Finset.sum_le_sum fun k _ => hkey k) _
    _ = ∑ c, ∑ k, Nc * Nd * B (c, k) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => Finset.mul_sum _ _ _
    _ ≤ ∑ c, ∑ k, Nc * Nd * (4 * ∑ n ∈ Finset.range q, ENNReal.ofReal (J (c, k) n) +
          ENNReal.ofReal transitionConstant * q) :=
        Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun k _ => mul_le_mul_right (hBle c k) _
    _ = 4 * ∑ n ∈ Finset.range q, (∑ c, Nc * ∑ k, Nd * ENNReal.ofReal (J (c, k) n)) +
          ENNReal.ofReal transitionConstant * q * ∑ c : Cells, Nc * ∑ k : Digest, Nd * 1 := by
        rw [sum_sum_mul_add]
        exact congrArg₂ (· + ·) (congrArg (4 * ·) (Finset.sum_congr rfl fun n _ => hform _))
          (congrArg (_ * ·) (hform fun _ _ => 1))
    _ ≤ 4 * ∑ n ∈ Finset.range q, ENNReal.ofReal ε + ENNReal.ofReal transitionConstant * q := by
        rw [hone, mul_one]
        exact add_le_add (mul_le_mul_right (Finset.sum_le_sum fun n _ => hjoint n) _) le_rfl
    _ = _ := by
        have hε0 : 0 ≤ ε := by positivity
        rw [← hreal, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.ofReal_add (by positivity) (mul_nonneg transitionConstant_nonneg (by positivity)),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul transitionConstant_nonneg, ENNReal.ofReal_natCast,
          ENNReal.ofReal_ofNat]

/-! ## The stock runtime and the event hybrid -/

private theorem posSemidef_one_sub_overlay (stock : X → Option DigestBits) :
    (1 - (AdditiveOracle.overlayCompressedKraus address stock)ᴴ *
      AdditiveOracle.overlayCompressedKraus address stock :
        Matrix ((X × DigestBits) × Database D DigestBits)
          ((X × DigestBits) × Database D DigestBits) ℂ).PosSemidef := by
  rw [AdditiveOracle.conjTranspose_overlayCompressedKraus_mul_self, sub_self]
  exact PosSemidef.zero

/-- The steps of a stock runtime over the compressed oracle: the overlaid call with the table
`stock` at a direct call, and the signing read at a signing call. Its Kraus operators are
`stockKraus` (`stockSteps_branch`). -/
noncomputable def stockSteps (setup : Setup) (memo : Bytes → Digest)
    (stock : X → Option DigestBits) : (i : (referenceSpec X).Port) →
      SubInstrument ((referenceSpec X).In i × Database D DigestBits)
        ((referenceSpec X).Out i × Database D DigestBits) ((referenceSpec X).Result i)
  | .inl _ => SubInstrument.ofMap
      (MatrixMap.conj (AdditiveOracle.overlayCompressedKraus address stock))
      (MatrixMap.isCP_conj _) (MatrixMap.isTNI_conj (posSemidef_one_sub_overlay D address stock))
  | .inr request => signStep D setup memo request

/-- Each branch of the stock steps conjugates by the stock Kraus operator. -/
theorem stockSteps_branch (setup : Setup) (memo : Bytes → Digest)
    (stock : X → Option DigestBits) (i : (referenceSpec X).Port) (r : (referenceSpec X).Result i) :
    (stockSteps D address setup memo stock i).branch r =
      MatrixMap.conj (stockKraus D address setup memo stock i r) := by
  cases i with
  | inl u => rfl
  | inr request => exact branch_signStep D setup memo request r

/-- The signing step of a stock runtime is the signing read of the projected reference. -/
theorem stockSteps_inr (setup : Setup) (memo : Bytes → Digest) (stock : X → Option DigestBits)
    (request : Message) :
    stockSteps D address setup memo stock (.inr request) = signStep D setup memo request := by
  rw [stockSteps]

open Classical in
/-- **Stopped events of the stock against the projected reference.** Under the hypotheses of
`sum_projected_rankKrausWeight_average_le`, and for any acceptance rule depending on the cells,
the key and the final history, the square root of the averaged acceptance mass of the stopped run
against the stock runtime (`stockSteps`) is at most that against the projected reference
(`projectedSteps`) plus `√(q · (4 + (√2 + 2 √ε)² / (1 - ε)) q ε)` with `ε = 2⁻¹ ^ 128`. -/
theorem rpow_inv_two_meanStoppedProjectedEvent_le (memo : Bytes → Digest) (seed : Digest)
    (padding : Padding) (stockOverlay : Digest → Setup → List HashOutput → X → Option DigestBits)
    (agree : ∀ key c h x, key ≠ seed →
      ¬ jointPoint (⟨seed, seed, (c, padding)⟩ : Setup) (fun x => (address x).1) key h x →
        stockOverlay key ⟨seed, seed, (c, padding)⟩ h x =
          openOverlay D address ⟨seed, seed, (c, padding)⟩ h x)
    {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (x : PublicKey → QuantumComp L (referenceSpec X) Z A)
    (stop : Digest → (referenceSpec X).Port → List HashOutput → Bool)
    (accept : Cells × Digest → List HashOutput × (Σ B, Z B ⊕ Unit) → Bool)
    (served : List HashOutput) (initial : SubState A) (q : ℕ)
    (cap : ∀ pk, (x pk).IsQueryBoundAt (.inl ()) q) (eligible : Cells → Digest → Prop)
    (good : ∀ c k, eligible c k → (⟨k, seed, (c, padding)⟩ : Setup).Good) :
    let setup := fun c : Cells => (⟨seed, seed, (c, padding)⟩ : Setup)
    let keyWeight := fun ck : Cells × Digest =>
      if eligible ck.1 ck.2 then
        (Fintype.card Cells : ℝ≥0∞)⁻¹ * (Fintype.card Digest : ℝ≥0∞)⁻¹
      else 0
    let start := initial.prod (SubState.basis (Database.empty : Database D DigestBits))
    let cut := fun ck : Cells × Digest => (x (setup ck.1).pk).stopBeforeQuery (fun _ _ h => h)
      (referenceLedger X) (stop ck.2) served
    let s₀ := fun ck : Cells × Digest => projectedSteps D address (setup ck.1) memo
    let s₁ := fun (ck : Cells × Digest) h =>
      stockSteps D address (setup ck.1) memo (stockOverlay ck.2 (setup ck.1) h)
    let mass := fun (s : Cells × Digest → ∀ (_ : List HashOutput) i, SubInstrument
        ((referenceSpec X).In i × Database D DigestBits)
        ((referenceSpec X).Out i × Database D DigestBits) ((referenceSpec X).Result i))
        (ck : Cells × Digest) =>
      QuantumComp.historyEventMass (fun _ _ h => h) (referenceLedger X)
        (QReg.of (Database D DigestBits)) (fun o _ => (I o).frame _)
        (fun i E e h =>
          (QuantumRuntime.mk (QReg.of (Database D DigestBits)) (SubState.basis Database.empty)
            (s ck h)).queryStep i E e)
        (accept ck) (cut ck) served start.matrix
    (∑' ck, keyWeight ck * mass s₁ ck) ^ (2⁻¹ : ℝ) ≤
      (∑' ck, keyWeight ck * mass s₀ ck) ^ (2⁻¹ : ℝ) +
        ((q : ℝ≥0∞) * ENNReal.ofReal ((4 + (√2 + 2 * √((2 : ℝ)⁻¹ ^ 128)) ^ 2 /
          (1 - (2 : ℝ)⁻¹ ^ 128)) * q / 2 ^ 128)) ^ (2⁻¹ : ℝ) := by
  intro setup keyWeight start cut s₀ s₁ mass
  exact QuantumRuntime.rpow_inv_two_meanHistoryEventMass_le_of_sum_le (spec := referenceSpec X)
    (H := List HashOutput) (D := QReg.of (Database D DigestBits)) I (referenceDirect X)
    (fun _ _ h => h) (referenceLedger X) (SubState.basis Database.empty) keyWeight
    (s₀ := s₀) (s₁ := s₁)
    (U := fun ck h i r => projectedKraus D address (setup ck.1) memo h i r)
    (W := fun ck h i r => stockKraus D address (setup ck.1) memo
      (stockOverlay ck.2 (setup ck.1) h) i r)
    (fun ck h i r => projectedSteps_kraus D address (setup ck.1) memo h i r)
    (fun ck h i r => stockSteps_branch D address (setup ck.1) memo _ i r)
    (fun ck h i r hi => by
      cases i with
      | inl u => simp at hi
      | inr request => rfl)
    accept cut served start.posSemidef (.inl ()) (referenceDirect_eq_true_iff X) q
    (fun ck => (cap _).stopBeforeQuery _ _ (stop ck.2) served) _
    (sum_projected_rankKrausWeight_average_le D address memo seed padding stockOverlay agree I x
      stop served initial q cap eligible good)

end SLHDSA.SHAKE128s.CanonicalOverlay
