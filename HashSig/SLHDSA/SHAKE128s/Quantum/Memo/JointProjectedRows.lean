/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointFramedIncidence
import all HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointFramedIncidence
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.ArrivalBudget
import all HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointPoint

/-!
# Row-weighted averaged Kraus charge of the projected reference

The averaged Kraus charge of the projected reference against a stock reference
(`sum_projected_rankKrausWeight_average_le`) is resolved by the rows of the direct calls. The stock
tables here agree with the open tables off the framed joint points (`framedJointPoint`), whose
key part sits only on inputs with a zero frame byte. The direct rows of each public key fall into
three classes (`structuralRow`, `keyRow`, `messageRow`), and the projected reference carries the
weights `projectedRowMass` on them, which add up to at most `q` for a program making at most `q`
direct calls (`projectedRowMass_add_add_le`).

* **Structural rows** pay `(4 + (√2 + 2 √ε)² / (1 - ε)) ε` per unit of weight: the transition
  constant at parents with a target, the release constant at unreleased parents, and four times
  the hidden-cell incidence on rows named by the locator.
* **Key rows** pay `4 ε`: four times the incidence of a uniform memo slice key on framed inputs.
* **Message rows** pay `4 ε` only when the public root has a zero leading byte (`rootFrame`), and
  nothing otherwise: an `H_msg` input carries the root where a framed input carries its frame byte.

Here `ε = 2⁻¹ ^ 128`. The per-key bound is `tsum_rankKrausWeight_add_releaseWeight_le_directCharge`;
the incidences average over graph cells and memo keys (`expect_projectedFramedArrivalMass_le`),
each stopped run being dominated row by row by the unstopped one
(`pointArrivalMass_stopBeforeQuery_le`). The averaged statement is
`sum_projected_rankKrausWeight_average_le_rows`; averaging the message charge over the cells
(`sum_inv_card_mul_ite_rootFrame_mul_le`) leaves `4 ε q / 2 ^ 8` for the message rows
(`sum_projected_rankKrausWeight_average_le_rows_add`).
-/

public section

open Quantum Matrix SLHDSA.SHAKE128s.CanonicalGraph SLHDSA.SHAKE128s.ForsCoverage
open scoped ENNReal Kronecker ComplexOrder BigOperators

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumRuntime RandomizerGate

variable (D : Finset Bytes) {X : Type} (address : X → D)

/-! ## Rows with a target or at an unreleased parent -/

/-- A row at a parent with a target is a structural row. -/
theorem structuralRow_of_targetPoint {setup : Setup} {served : List HashOutput} {x : X}
    (h : targetPoint D address setup served x) :
    structuralRow setup.pk (fun x => (address x).1) x := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨p, hp, -⟩ := Option.map_eq_some_iff.1 ht
  obtain ⟨parsed, hparse, -⟩ := (availableParentTarget_eq_some_iff setup served _ p).1 hp
  exact Option.isSome_iff_exists.2 ⟨parsed, hparse⟩

/-- A row at an unreleased parent is a structural row. -/
theorem structuralRow_of_unreleasedPoint {setup : Setup} {served : List HashOutput} {x : X}
    (h : unreleasedPoint D address setup served x) :
    structuralRow setup.pk (fun x => (address x).1) x := by
  classical
  simp only [unreleasedPoint, unreleasedRows, Finset.mem_filter, Finset.mem_univ, true_and] at h
  obtain ⟨parsed, hparse, -⟩ := h
  exact Option.isSome_iff_exists.2 ⟨parsed, hparse⟩

/-! ## Charges by row class -/

variable [Fintype X] [DecidableEq X]

open Classical in
private theorem rowCharge_le {F t u S K E rf : Prop} [Decidable rf] {w c T R : ℝ} (hw : 0 ≤ w)
    (hc : 0 ≤ c) (hR : 0 ≤ R) (hRT : R ≤ T) (ht : t → S) (hu : u → S) (htu : t → ¬ u)
    (hrf : F → E → rf) (cover : S ∨ K ∨ E) (hSK : S → ¬ K) (hSE : S → ¬ E) (hKE : K → ¬ E) :
    c * (if F then w else 0) + T * (if t then w else 0) + R * (if u then w else 0) ≤
      (c + T) * (if S then w else 0) + c * (if K then w else 0) +
        (if rf then c else 0) * (if E then w else 0) := by
  have hT : 0 ≤ T := hR.trans hRT
  have hF : (if F then w else 0) ≤ w := by split_ifs <;> linarith
  have hF0 : 0 ≤ (if F then w else 0) := by split_ifs <;> linarith
  rcases cover with hS | hK | hE
  · have htu' : T * (if t then w else 0) + R * (if u then w else 0) ≤ T * w := by
      by_cases htt : t
      · simp only [htt, htu htt, ite_true, ite_false, mul_zero, add_zero, le_refl]
      · by_cases huu : u
        · simp only [htt, huu, ite_true, ite_false, mul_zero, zero_add]
          exact mul_le_mul_of_nonneg_right hRT hw
        · simp only [htt, huu, ite_false, mul_zero, add_zero]
          positivity
    simp only [hS, hSK hS, hSE hS, ite_true, ite_false, mul_zero, add_zero]
    nlinarith [mul_le_mul_of_nonneg_left hF hc]
  · have hS : ¬ S := fun h => hSK h hK
    have htf : ¬ t := fun h => hS (ht h)
    have huf : ¬ u := fun h => hS (hu h)
    simp only [hS, hK, hKE hK, htf, huf, ite_true, ite_false, mul_zero, add_zero, zero_add]
    exact mul_le_mul_of_nonneg_left hF hc
  · have hS : ¬ S := fun h => hSE h hE
    have hK : ¬ K := fun h => hKE h hE
    have htf : ¬ t := fun h => hS (ht h)
    have huf : ¬ u := fun h => hS (hu h)
    simp only [hS, hK, hE, htf, huf, ite_true, ite_false, mul_zero, add_zero, zero_add]
    by_cases hFF : F
    · simp only [hFF, hrf hFF hE, ite_true, le_refl]
    · simp only [hFF, ite_false, mul_zero]
      split_ifs <;> nlinarith

open Classical in
/-- **Charges by row class.** At an arrival of the projected reference of a setup, the framed
joint incidence `4 ε` on the support of the framed joint points, the transition charge at
parents with a target and the release charge at unreleased parents add up to at most
`(4 + (√2 + 2 √ε)² / (1 - ε)) ε` on the structural rows, `4 ε` on the key rows, and `4 ε` on the
message rows when the public root has a zero leading byte, with `ε = 2⁻¹ ^ 128`. -/
theorem framedCharge_add_directCharge_le (setup : Setup)
    (a : QueryArrival (referenceSpec X) (List HashOutput))
    (ρ : SubState (a.input × Database D DigestBits)) :
    let address' := fun x => (address x).1
    ENNReal.ofReal (4 / 2 ^ 128) * ENNReal.ofReal
        (pointArrivalMass (fun _ => framedChargeRow setup.pk address') a ρ) +
      directCharge D address setup a.history a.port
        (callInput a.expose (Database D DigestBits) ρ.matrix) ≤
    ENNReal.ofReal ((4 + (√2 + 2 * √((2 : ℝ)⁻¹ ^ 128)) ^ 2 / (1 - (2 : ℝ)⁻¹ ^ 128)) / 2 ^ 128) *
        ENNReal.ofReal (pointArrivalMass (fun _ => structuralRow setup.pk address') a ρ) +
      ENNReal.ofReal (4 / 2 ^ 128) *
        ENNReal.ofReal (pointArrivalMass (fun _ => keyRow setup.pk address') a ρ) +
      (if rootFrame setup.pk then ENNReal.ofReal (4 / 2 ^ 128) else 0) *
        ENNReal.ofReal (pointArrivalMass (fun _ => messageRow setup.pk address') a ρ) := by
  intro address'
  rw [directCharge_callInput_eq]
  set c : ℝ := 4 / 2 ^ 128
  set T := transitionConstant
  set R := releaseConstant
  have hc : 0 ≤ c := by positivity
  have hcs : (4 + (√2 + 2 * √((2 : ℝ)⁻¹ ^ 128)) ^ 2 / (1 - (2 : ℝ)⁻¹ ^ 128)) / 2 ^ 128 =
      c + T := by
    simp only [c, T, transitionConstant]
    rw [inv_pow]
    field_simp
  have hT : 0 ≤ T := transitionConstant_nonneg
  have hR : 0 ≤ R := releaseConstant_nonneg
  have hpm (P : List HashOutput → X → Prop) : 0 ≤ pointArrivalMass P a ρ :=
    pointArrivalMass_nonneg P a ρ
  have hrf : (if rootFrame setup.pk then ENNReal.ofReal c else 0) =
      ENNReal.ofReal (if rootFrame setup.pk then c else 0) := by
    split_ifs <;> simp
  rw [hcs, hrf, ← add_assoc]
  simp only [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul hT, ← ENNReal.ofReal_mul hR,
    ← ENNReal.ofReal_mul (add_nonneg hc hT),
    ← ENNReal.ofReal_mul (show 0 ≤ (if rootFrame setup.pk then c else 0) by
      split_ifs <;> simp [hc])]
  rw [← ENNReal.ofReal_add (mul_nonneg hc (hpm _)) (mul_nonneg hT (hpm _)),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hc (hpm _)) (mul_nonneg hT (hpm _)))
      (mul_nonneg hR (hpm _)),
    ← ENNReal.ofReal_add (mul_nonneg (add_nonneg hc hT) (hpm _)) (mul_nonneg hc (hpm _)),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (add_nonneg hc hT) (hpm _))
      (mul_nonneg hc (hpm _))) (mul_nonneg (by split_ifs <;> simp [hc]) (hpm _))]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [pointArrivalMass, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => rowCharge_le (arrivalWeight_nonneg a ρ x) hc hR
    releaseConstant_le_transitionConstant (structuralRow_of_targetPoint D address)
    (structuralRow_of_unreleasedPoint D address) (fun ht hu => ?_)
    (fun hf hm => rootFrame_of_messageRow_of_framedChargeRow hm hf)
    (structuralRow_or_keyRow_or_messageRow _ _ x)
    not_keyRow_of_structuralRow not_messageRow_of_structuralRow
    (fun hk hm => not_keyRow_of_messageRow hm hk)
  · obtain ⟨t, htt⟩ := Option.isSome_iff_exists.1 ht
    rw [projectedTargets_eq_none_of_mem_unreleasedRows D setup a.history hu] at htt
    cases htt

/-! ## The averaged charge by row class -/

private theorem sum_mul_tsum_comm {α : Type*} [Fintype α] (w : α → ℝ≥0∞) (f : α → ℕ → ℝ≥0∞) :
    ∑ c, w c * ∑' n, f c n = ∑' n, ∑ c, w c * f c n := by
  simp_rw [← ENNReal.tsum_mul_left]
  exact (Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable).symm

private theorem sum_mul_four_mul_tsum_add {α : Type*} [Fintype α] (w : α → ℝ≥0∞)
    (f : α → ℕ → ℝ≥0∞) (g : α → ℝ≥0∞) :
    ∑ c, w c * (4 * ∑' n, f c n + g c) = 4 * ∑' n, ∑ c, w c * f c n + ∑ c, w c * g c := by
  simp only [mul_add, Finset.sum_add_distrib]
  rw [← sum_mul_tsum_comm, Finset.mul_sum]
  exact congrArg (· + _) (Finset.sum_congr rfl fun c _ => mul_left_comm _ _ _)

open Classical in
/-- **Row-weighted averaged Kraus charge of the projected reference.** Average over uniformly
sampled graph cells and memo slice keys, restricted to the eligible pairs, whose key differs from
the public seed and whose setup is publicly separated (`Setup.Good` with the key as the PRF
seed). Let the stock tables agree with the open tables off the framed joint points of the key
(`framedJointPoint`), and stop each run by a key-dependent rule. Then, for a program making at most
`q` direct calls, the Kraus weights of the difference between the projected and the stock
reference, summed over the first `q` direct ranks, are at most the average over the cells of

* `(4 + (√2 + 2 √ε)² / (1 - ε)) ε` times the row mass of the structural rows,
* `4 ε` times the row mass of the key rows, and
* `4 ε` times the row mass of the message rows, only when the public root has a zero leading
  byte (`rootFrame`),

with `ε = 2⁻¹ ^ 128`. The row masses (`projectedRowMass`) are those of the unstopped projected
reference, and add up to at most `q` (`projectedRowMass_add_add_le`). -/
theorem sum_projected_rankKrausWeight_average_le_rows (memo : Bytes → Digest) (seed : Digest)
    (padding : Padding) (stockOverlay : Digest → Setup → List HashOutput → X → Option DigestBits)
    (agree : ∀ key c h x, key ≠ seed →
      ¬ framedJointPoint (⟨seed, seed, (c, padding)⟩ : Setup) (fun x => (address x).1) key h x →
        stockOverlay key ⟨seed, seed, (c, padding)⟩ h x =
          openOverlay D address ⟨seed, seed, (c, padding)⟩ h x)
    {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (x : PublicKey → QuantumComp L (referenceSpec X) Z A)
    (stop : Digest → (referenceSpec X).Port → List HashOutput → Bool)
    (served : List HashOutput) (initial : SubState A) (q : ℕ)
    (cap : ∀ pk, (x pk).IsQueryBoundAt (.inl ()) q) (eligible : Cells → Digest → Prop)
    (good : ∀ c k, eligible c k → (⟨k, seed, (c, padding)⟩ : Setup).Good) :
    let setup := fun c : Cells => (⟨seed, seed, (c, padding)⟩ : Setup)
    let address' : X → Bytes := fun p => (address p).1
    let keyWeight := fun ck : Cells × Digest =>
      if eligible ck.1 ck.2 then
        (Fintype.card Cells : ℝ≥0∞)⁻¹ * (Fintype.card Digest : ℝ≥0∞)⁻¹
      else 0
    let start := initial.prod (SubState.basis (Database.empty : Database D DigestBits))
    let cut := fun ck : Cells × Digest => (x (setup ck.1).pk).stopBeforeQuery (fun _ _ h => h)
      (referenceLedger X) (stop ck.2) served
    let rows := fun (c : Cells) (row : X → Prop) =>
      projectedRowMass D address (setup c) memo I (x (setup c).pk) served initial row
    (∑ n ∈ Finset.range q, ∑' ck, keyWeight ck *
      rankKrausWeight (D := QReg.of (Database D DigestBits)) I (referenceDirect X)
        (fun _ _ h => h) (referenceLedger X) (SubState.basis Database.empty)
        (s₀ := projectedSteps D address (setup ck.1) memo)
        (fun h i r => projectedKraus D address (setup ck.1) memo h i r -
          stockKraus D address (setup ck.1) memo (stockOverlay ck.2 (setup ck.1) h) i r)
        (cut ck) served start.matrix n) ≤
      ∑ c, (Fintype.card Cells : ℝ≥0∞)⁻¹ *
        (ENNReal.ofReal ((4 + (√2 + 2 * √((2 : ℝ)⁻¹ ^ 128)) ^ 2 / (1 - (2 : ℝ)⁻¹ ^ 128)) /
            2 ^ 128) * rows c (structuralRow (setup c).pk address') +
          ENNReal.ofReal (4 / 2 ^ 128) * rows c (keyRow (setup c).pk address') +
          (if rootFrame (setup c).pk then ENNReal.ofReal (4 / 2 ^ 128) else 0) *
            rows c (messageRow (setup c).pk address')) := by
  classical
  intro setup address' keyWeight start cut rows
  let run := fun (ck : Cells × Digest) n =>
    projectedPrefix D address I (referenceDirect X) (setup ck.1) memo (cut ck) served n
  let orig := fun (c : Cells) n =>
    projectedPrefix D address I (referenceDirect X) (setup c) memo (x (setup c).pk) served n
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
    ∑' a, pointArrivalMass (framedJointPoint (setup ck.1) address' ck.2) a ((run ck n).post start a)
  let Jo := fun (c : Cells) n =>
    ∑' a, pointArrivalMass (fun _ => framedChargeRow (setup c).pk address') a
      ((orig c n).post start a)
  let dc := fun (c : Cells)
      (s : QuantumComp.ArrivalInstrument A (QReg.of (Database D DigestBits))) =>
    ∑' a, directCharge D address (setup c) a.history a.port
      (callInput a.expose (Database D DigestBits) (s.post start a).matrix)
  let B := fun ck : Cells × Digest =>
    4 * ∑' n, ENNReal.ofReal (J ck n) + ∑' n, dc ck.1 (run ck n)
  let T := fun ck : Cells × Digest =>
    ∑' n, ∑' a, ENNReal.ofReal ((run ck n).post start a).matrix.trace.re
  let sep := fun c : Cells => ¬ HashSeparation.Possible (seed, (setup c).pk.root)
  have hbound (ck : Cells × Digest) : (cut ck).IsQueryBoundAt (.inl ()) q :=
    (cap _).stopBeforeQuery _ _ (stop ck.2) served
  have hT (ck : Cells × Digest) : T ck ≤ q :=
    tsum_tsum_ofReal_trace_projectedPrefix_post_le D address (setup ck.1) memo I (cut ck) served
      start (hbound ck)
  have hJ (ck : Cells × Digest) (n : ℕ) :
      ENNReal.ofReal (J ck n) = ∑' a, ENNReal.ofReal
        (pointArrivalMass (framedJointPoint (setup ck.1) address' ck.2) a
          ((run ck n).post start a)) :=
    ENNReal.ofReal_tsum_of_nonneg (fun a => pointArrivalMass_nonneg _ a _)
      (summable_pointArrivalMass _ (run ck n) start)
  have hJo (c : Cells) (n : ℕ) :
      ENNReal.ofReal (Jo c n) = ∑' a, ENNReal.ofReal
        (pointArrivalMass (fun _ => framedChargeRow (setup c).pk address') a
          ((orig c n).post start a)) :=
    ENNReal.ofReal_tsum_of_nonneg (fun a => pointArrivalMass_nonneg _ a _)
      (summable_pointArrivalMass _ (orig c n) start)
  -- the per-key charge on a publicly separated setup
  have hstep (c : Cells) (k : Digest) (hs : sep c) (hk : k ≠ seed) :
      (∑' n, cost (c, k) n) + W (c, k) ≤ B (c, k) + C (c, k) := by
    refine (tsum_rankKrausWeight_add_releaseWeight_le_directCharge D address (setup c) hs memo
      (framedJointPoint (setup c) address' k) (stockOverlay k (setup c))
      (fun h p hp => agree k c h p hk hp) I (cut (c, k)) served initial).trans
      (add_le_add (le_of_eq ?_) le_rfl)
    simp only [B, hJ]
    rw [← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_congr fun n => ?_
    rw [← ENNReal.tsum_mul_left, ← tsum_add]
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
  -- the direct charges of the stopped runs are dominated by those of the unstopped runs
  have hdc (c : Cells) (k : Digest) : ∑' n, dc c (run (c, k) n) ≤ ∑' n, dc c (orig c n) := by
    refine tsum_le_tsum fun n => tsum_le_tsum fun a => ?_
    rw [directCharge_callInput_eq, directCharge_callInput_eq]
    gcongr <;>
      exact pointArrivalMass_stopBeforeQuery_le D address (setup c) memo I (x (setup c).pk)
        (stop k) served start n _ a
  -- the average over the cells and keys
  let Nc := (Fintype.card Cells : ℝ≥0∞)⁻¹
  let Nd := (Fintype.card Digest : ℝ≥0∞)⁻¹
  have hNd : ∑ _k : Digest, Nd = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp) (by simp)
  have hjoint (n : ℕ) : ∑ c, Nc * ∑ k, Nd * ENNReal.ofReal (J (c, k) n) ≤
      ∑ c, Nc * ENNReal.ofReal (Jo c n / 2 ^ 128) := by
    have hJn (c : Cells) (k : Digest) : 0 ≤ J (c, k) n :=
      tsum_nonneg fun a => pointArrivalMass_nonneg _ a _
    have hJon (c : Cells) : 0 ≤ Jo c n / 2 ^ 128 :=
      div_nonneg (tsum_nonneg fun a => pointArrivalMass_nonneg _ a _) (by positivity)
    have h := expect_projectedFramedArrivalMass_le D address memo seed padding I x stop served
      start n
    have e1 : ENNReal.ofReal (𝔼 c : Cells, 𝔼 k : Digest, J (c, k) n) =
        ∑ c, Nc * ∑ k, Nd * ENNReal.ofReal (J (c, k) n) := by
      rw [ofReal_expect_eq_sum_mul _ fun c => Finset.expect_nonneg fun k _ => hJn c k]
      exact Finset.sum_congr rfl fun c _ => by rw [ofReal_expect_eq_sum_mul _ (hJn c)]
    have e2 : ENNReal.ofReal (𝔼 c : Cells, Jo c n / 2 ^ 128) =
        ∑ c, Nc * ENNReal.ofReal (Jo c n / 2 ^ 128) :=
      ofReal_expect_eq_sum_mul _ hJon
    rw [← e1, ← e2, ← Finset.expect_div]
    exact ENNReal.ofReal_le_ofReal h
  have hB (c : Cells) : ∑ k, Nd * B (c, k) ≤
      4 * ∑' n, ∑ k, Nd * ENNReal.ofReal (J (c, k) n) + ∑' n, dc c (orig c n) := by
    calc _ ≤ ∑ k, Nd * (4 * ∑' n, ENNReal.ofReal (J (c, k) n) + ∑' n, dc c (orig c n)) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_right (add_le_add le_rfl (hdc c k)) _
      _ = _ := by
          rw [sum_mul_four_mul_tsum_add (fun _ => Nd) (fun k n => ENNReal.ofReal (J (c, k) n))
            (fun _ => ∑' n, dc c (orig c n)), ← Finset.sum_mul, hNd, one_mul]
  have h4 (y : ℝ) (hy : 0 ≤ y) :
      4 * ENNReal.ofReal (y / 2 ^ 128) = ENNReal.ofReal (4 / 2 ^ 128) * ENNReal.ofReal y := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by norm_num)]
    ring_nf
  have hpoint (c : Cells) : ∑' n, (4 * ENNReal.ofReal (Jo c n / 2 ^ 128) + dc c (orig c n)) ≤
      ENNReal.ofReal ((4 + (√2 + 2 * √((2 : ℝ)⁻¹ ^ 128)) ^ 2 / (1 - (2 : ℝ)⁻¹ ^ 128)) /
          2 ^ 128) * rows c (structuralRow (setup c).pk address') +
        ENNReal.ofReal (4 / 2 ^ 128) * rows c (keyRow (setup c).pk address') +
        (if rootFrame (setup c).pk then ENNReal.ofReal (4 / 2 ^ 128) else 0) *
          rows c (messageRow (setup c).pk address') := by
    simp only [rows, projectedRowMass, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_le_tsum fun n => ?_
    rw [h4 _ (tsum_nonneg fun a => pointArrivalMass_nonneg _ a _), hJo, ← ENNReal.tsum_mul_left,
      ← tsum_add]
    exact tsum_le_tsum fun a => framedCharge_add_directCharge_le D address (setup c) a _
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
    _ = ∑ c, Nc * ∑ k, Nd * B (c, k) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ ∑ c, Nc * (4 * ∑' n, ∑ k, Nd * ENNReal.ofReal (J (c, k) n) + ∑' n, dc c (orig c n)) :=
        Finset.sum_le_sum fun c _ => mul_le_mul_right (hB c) _
    _ = 4 * ∑' n, ∑ c, Nc * ∑ k, Nd * ENNReal.ofReal (J (c, k) n) +
        ∑ c, Nc * ∑' n, dc c (orig c n) :=
        sum_mul_four_mul_tsum_add (fun _ => Nc) _ _
    _ ≤ 4 * ∑' n, ∑ c, Nc * ENNReal.ofReal (Jo c n / 2 ^ 128) +
        ∑ c, Nc * ∑' n, dc c (orig c n) :=
        add_le_add (mul_le_mul_right (tsum_le_tsum hjoint) _) le_rfl
    _ = ∑ c, Nc * (4 * ∑' n, ENNReal.ofReal (Jo c n / 2 ^ 128) + ∑' n, dc c (orig c n)) :=
        (sum_mul_four_mul_tsum_add (fun _ => Nc) _ _).symm
    _ = ∑ c, Nc * ∑' n, (4 * ENNReal.ofReal (Jo c n / 2 ^ 128) + dc c (orig c n)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [tsum_add, ENNReal.tsum_mul_left]
    _ ≤ _ := Finset.sum_le_sum fun c _ => mul_le_mul_right (hpoint c) _

open Classical in
/-- **Row-weighted averaged Kraus charge, message rows averaged out.** Under the hypotheses of
`sum_projected_rankKrausWeight_average_le_rows`, the Kraus weights summed over the first `q`
direct ranks are at most the average over the cells of
`(4 + (√2 + 2 √ε)² / (1 - ε)) ε` times the row mass of the structural rows plus `4 ε` times the
row mass of the key rows, plus `4 ε q / 2 ^ 8`: the public root has a zero leading byte on a
`2⁻⁸` fraction of the cells, and the message rows carry at most `q`. The message term spends the
whole budget `q` on the message rows by this sup bound; a caller sharing `q` between the row
classes uses `sum_projected_rankKrausWeight_average_le_rows` together with
`projectedRowMass_add_add_le`. -/
theorem sum_projected_rankKrausWeight_average_le_rows_add (memo : Bytes → Digest)
    (seed : Digest) (padding : Padding)
    (stockOverlay : Digest → Setup → List HashOutput → X → Option DigestBits)
    (agree : ∀ key c h x, key ≠ seed →
      ¬ framedJointPoint (⟨seed, seed, (c, padding)⟩ : Setup) (fun x => (address x).1) key h x →
        stockOverlay key ⟨seed, seed, (c, padding)⟩ h x =
          openOverlay D address ⟨seed, seed, (c, padding)⟩ h x)
    {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (x : PublicKey → QuantumComp L (referenceSpec X) Z A)
    (stop : Digest → (referenceSpec X).Port → List HashOutput → Bool)
    (served : List HashOutput) (initial : SubState A) (q : ℕ)
    (cap : ∀ pk, (x pk).IsQueryBoundAt (.inl ()) q) (eligible : Cells → Digest → Prop)
    (good : ∀ c k, eligible c k → (⟨k, seed, (c, padding)⟩ : Setup).Good) :
    let setup := fun c : Cells => (⟨seed, seed, (c, padding)⟩ : Setup)
    let address' : X → Bytes := fun p => (address p).1
    let keyWeight := fun ck : Cells × Digest =>
      if eligible ck.1 ck.2 then
        (Fintype.card Cells : ℝ≥0∞)⁻¹ * (Fintype.card Digest : ℝ≥0∞)⁻¹
      else 0
    let start := initial.prod (SubState.basis (Database.empty : Database D DigestBits))
    let cut := fun ck : Cells × Digest => (x (setup ck.1).pk).stopBeforeQuery (fun _ _ h => h)
      (referenceLedger X) (stop ck.2) served
    let rows := fun (c : Cells) (row : X → Prop) =>
      projectedRowMass D address (setup c) memo I (x (setup c).pk) served initial row
    (∑ n ∈ Finset.range q, ∑' ck, keyWeight ck *
      rankKrausWeight (D := QReg.of (Database D DigestBits)) I (referenceDirect X)
        (fun _ _ h => h) (referenceLedger X) (SubState.basis Database.empty)
        (s₀ := projectedSteps D address (setup ck.1) memo)
        (fun h i r => projectedKraus D address (setup ck.1) memo h i r -
          stockKraus D address (setup ck.1) memo (stockOverlay ck.2 (setup ck.1) h) i r)
        (cut ck) served start.matrix n) ≤
      (∑ c, (Fintype.card Cells : ℝ≥0∞)⁻¹ *
        (ENNReal.ofReal ((4 + (√2 + 2 * √((2 : ℝ)⁻¹ ^ 128)) ^ 2 / (1 - (2 : ℝ)⁻¹ ^ 128)) /
            2 ^ 128) * rows c (structuralRow (setup c).pk address') +
          ENNReal.ofReal (4 / 2 ^ 128) * rows c (keyRow (setup c).pk address'))) +
        ENNReal.ofReal (4 / 2 ^ 128) * q / 2 ^ 8 := by
  intro setup address' keyWeight start cut rows
  refine (sum_projected_rankKrausWeight_average_le_rows D address memo seed padding stockOverlay
    agree I x stop served initial q cap eligible good).trans ?_
  simp only [mul_add, Finset.sum_add_distrib]
  refine add_le_add le_rfl (sum_inv_card_mul_ite_rootFrame_mul_le seed padding _ _ _ fun c => ?_)
  exact le_add_self.trans (projectedRowMass_add_add_le D address (setup c) memo (setup c).pk I
    (x (setup c).pk) served initial (cap _))

end SLHDSA.SHAKE128s.CanonicalOverlay
